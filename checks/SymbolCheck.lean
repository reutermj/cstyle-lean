module

public import Lean.Data.Json

/-!
The test of `cstyle_symbol_test` (see `checks/defs.bzl`): the functions an object compiled from
printed C needs, its undefined symbols, are the platform functions the printer says it calls
(`c_source_info%`) and those its target allows, and never Lean's.

The symbols are read from the object's ELF symbol table, as `nm -u` lists them: the registered C
toolchain has no `nm`.

The test reads its inputs from the environment, paths relative to its runfiles:
  CSTYLE_OBJECT  the object
  CSTYLE_INFO    `c_source_info%` of the printed file
  CSTYLE_TARGET  hosted or freestanding
  CSTYLE_EXPECT  the symbols the check must report, separated by commas: empty, except in the
                 tests of the check itself

For a file that must not compile, in the tests of the check itself, the build runs the compiler
through `compile LOG CC ARGS...`, which writes its exit code and what it printed to LOG and always
succeeds, and the test reads instead:
  CSTYLE_COMPILE_LOG    that log
  CSTYLE_COMPILE_ERROR  what the compiler must print, failing
-/

open Lean

/-- The functions GCC and Clang require of a freestanding environment: they call them, for a struct
copy among others. -/
def freestandingAllowed : List String := ["memcpy", "memmove", "memset", "memcmp"]

/-- The functions of ISO C's library, and what a hosted C compiler calls in it. Not the compiler's
runtime library (`__udivti3`): printed C has no integer wider than 64 bits, so needing it is a fault
on every target. -/
def libc : List String := freestandingAllowed ++ [
  -- <assert.h>, <ctype.h>, <errno.h>, <locale.h>, <setjmp.h>, <signal.h>
  "__assert_fail", "isalnum", "isalpha", "isblank", "iscntrl", "isdigit", "isgraph", "islower",
  "isprint", "ispunct", "isspace", "isupper", "isxdigit", "tolower", "toupper", "__errno_location",
  "setlocale", "localeconv", "setjmp", "longjmp", "_setjmp", "signal", "raise",
  -- <stdio.h>
  "remove", "rename", "tmpfile", "tmpnam", "fclose", "fflush", "fopen", "freopen", "setbuf",
  "setvbuf", "fprintf", "fscanf", "printf", "scanf", "snprintf", "sprintf", "sscanf", "vfprintf",
  "vfscanf", "vprintf", "vscanf", "vsnprintf", "vsprintf", "vsscanf", "fgetc", "fgets", "fputc",
  "fputs", "getc", "getchar", "putc", "putchar", "puts", "ungetc", "fread", "fwrite", "fgetpos",
  "fseek", "fsetpos", "ftell", "rewind", "clearerr", "feof", "ferror", "perror",
  -- <stdlib.h>
  "atof", "atoi", "atol", "atoll", "strtod", "strtof", "strtold", "strtol", "strtoll", "strtoul",
  "strtoull", "rand", "srand", "aligned_alloc", "calloc", "free", "malloc", "realloc", "abort",
  "atexit", "at_quick_exit", "exit", "_Exit", "getenv", "quick_exit", "system", "bsearch", "qsort",
  "abs", "labs", "llabs", "div", "ldiv", "lldiv",
  -- <string.h>
  "strcpy", "strncpy", "strcat", "strncat", "strcmp", "strcoll", "strncmp", "strxfrm", "memchr",
  "strchr", "strcspn", "strpbrk", "strrchr", "strspn", "strstr", "strtok", "strerror", "strlen",
  "strnlen",
  -- <time.h>
  "clock", "difftime", "mktime", "time", "asctime", "ctime", "gmtime", "localtime", "strftime",
  -- What compilers call: the stack protector's failure, a fortified copy's, and `bcmp`, which
  -- Clang makes of `memcmp` compared with 0 and of comparisons of adjacent members.
  "__stack_chk_fail", "__memcpy_chk", "__memmove_chk", "__memset_chk", "bcmp"]

def allowed (target : String) : Except String (List String) :=
  match target with
  | "hosted" => pure libc
  | "freestanding" => pure freestandingAllowed
  | t => throw s!"unknown target `{t}`: the targets are hosted and freestanding"

/-! ### ELF -/

def le (b : ByteArray) (off n : Nat) : Except String Nat := do
  if off + n > b.size then throw "the object is truncated"
  return (List.range n).foldr (fun i acc => acc * 256 + b[off + i]!.toNat) 0

def cString (b : ByteArray) (off : Nat) : String :=
  let rec go (i : Nat) (fuel : Nat) (acc : ByteArray) : ByteArray :=
    match fuel with
    | 0 => acc
    | fuel + 1 => if i < b.size && b[i]! != 0 then go (i + 1) fuel (acc.push b[i]!) else acc
  String.fromUTF8! (go off (b.size - off) .empty)

/-- The undefined symbols of the 64-bit little-endian ELF object `b`, as `nm -u` lists them. -/
def undefinedSymbols (b : ByteArray) : Except String (Array String) := do
  unless b.size ≥ 64 && b[0]! == 0x7f && b[1]! == 0x45 && b[2]! == 0x4c && b[3]! == 0x46 do
    throw "the object is not ELF"
  unless b[4]! == 2 && b[5]! == 1 do throw "the object is not 64-bit little-endian ELF"
  let shoff ← le b 0x28 8
  let shentsize ← le b 0x3a 2
  let shnum ← le b 0x3c 2
  let mut out := #[]
  for i in [0:shnum] do
    let sh := shoff + i * shentsize
    -- SHT_SYMTAB
    unless (← le b (sh + 4) 4) == 2 do continue
    let off ← le b (sh + 0x18) 8
    let size ← le b (sh + 0x20) 8
    let entsize ← le b (sh + 0x38) 8
    let strtab := shoff + (← le b (sh + 0x28) 4) * shentsize
    let stroff ← le b (strtab + 0x18) 8
    if entsize == 0 then throw "the object's symbol table has entries of size 0"
    -- Symbol 0 is the null symbol.
    for j in [1:size / entsize] do
      let sym := off + j * entsize
      let name ← le b sym 4
      let shndx ← le b (sym + 6) 2
      -- SHN_UNDEF
      if shndx == 0 && name != 0 then out := out.push (cString b (stroff + name))
  return out.qsort (· < ·)

/-! ### The check -/

/-- The symbols of `undefined` the object may not need, each with why. -/
def violations (target : String) (externs : List String) (undefined : Array String) :
    Except String (Array (String × String)) := do
  let ok ← allowed target
  return undefined.filterMap fun s =>
    if s.startsWith "lean_" then some (s, "a function of Lean's runtime")
    else if externs.contains s then none
    else if ok.contains s then none
    else some (s, s!"neither a platform function the printed file calls nor one a {target} target \
      provides")

def env (v : String) : IO String := do
  let some s ← IO.getEnv v | throw (IO.userError s!"{v} is not set")
  return s

def check : IO UInt32 := do
  let object ← env "CSTYLE_OBJECT"
  let target ← env "CSTYLE_TARGET"
  let info ← IO.ofExcept <| Json.parse (← IO.FS.readFile (← env "CSTYLE_INFO"))
  let expect := ((← env "CSTYLE_EXPECT").splitOn ",").filter (!·.isEmpty) |>.toArray.qsort (· < ·)
  unless (info.getObjValAs? Bool "printed" |>.toOption) == some true do
    throw (IO.userError "the printer refused the file: its `c_source_info%` has no externs")
  let externs ← IO.ofExcept <| info.getObjValAs? (List String) "externs"
  let undefined ← IO.ofExcept <| undefinedSymbols (← IO.FS.readBinFile object)
  let found ← IO.ofExcept <| violations target externs undefined
  for (s, why) in found do IO.eprintln s!"{object} ({target}) needs `{s}`: {why}"
  let reported := found.map (·.1) |>.qsort (· < ·)
  if reported == expect then return 0
  if !expect.isEmpty then
    IO.eprintln s!"expected the check to report exactly {expect}, and it reported {reported}"
  return 1

/-- Runs the compiler `cc` with `args`, and writes its exit code and its output to `log`. -/
def compile (log cc : String) (args : List String) : IO UInt32 := do
  let out ← IO.Process.output { cmd := cc, args := args.toArray }
  IO.FS.writeFile log s!"{out.exitCode}\n{out.stderr}{out.stdout}"
  return 0

/-- The test that the compile `compile` logged failed, printing `error`. -/
def checkCompileError (log error : String) : IO UInt32 := do
  let text ← IO.FS.readFile log
  let (code, output) := match text.splitOn "\n" with
    | code :: rest => (code, "\n".intercalate rest)
    | [] => ("", "")
  if code == "0" then
    IO.eprintln s!"the file compiled, and it must fail with `{error}`"
    return 1
  unless (output.splitOn error).length > 1 do
    IO.eprintln s!"the compiler failed without printing `{error}`:\n{output}"
    return 1
  return 0

public def main (args : List String) : IO UInt32 := do
  try
    match args with
    | "compile" :: log :: cc :: rest => compile log cc rest
    | _ =>
      if let some error ← IO.getEnv "CSTYLE_COMPILE_ERROR" then
        checkCompileError (← env "CSTYLE_COMPILE_LOG") error
      else check
  catch e => do IO.eprintln s!"error: {e}"; return 2
