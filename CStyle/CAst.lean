module

/-!
# The C programs CStyle prints

A function to be printed as C (`c_source%`, see `CStyle.Print`) is first a program of this small
language, with everything C leaves implicit spelled out: each operator has the type it computes in,
each conversion is a cast, and a check the core makes where C has undefined behaviour (an index out
of bounds, a division by zero) is an ordinary expression or statement around the operation.

`Fn.print` writes such a program as C. It is trusted: what it writes for a construct must mean in C
what the construct's documentation says. It knows nothing of CStyle or Lean's translation.
-/

@[expose] public section

namespace CStyle.CAst

/-- A C type on the supported targets (LP64). `ptr c` is a pointer to the incomplete type `c`,
which is only copied, compared and converted. -/
inductive Ty where
  | bool | u8 | u16 | u32 | u64 | i8 | i16 | i32 | i64 | size | ssize
  | ptr (c : String)
  /-- A struct or union spelled `c`, which is only copied, and read and written through its members.
  `unions` if it is or holds a union. -/
  | agg (c : String) (unions : Bool)
  deriving DecidableEq, Inhabited, Repr

def Ty.c : Ty → String
  | .bool => "bool"
  | .u8 => "uint8_t" | .u16 => "uint16_t" | .u32 => "uint32_t" | .u64 => "uint64_t"
  | .i8 => "int8_t" | .i16 => "int16_t" | .i32 => "int32_t" | .i64 => "int64_t"
  | .size => "size_t" | .ssize => "ssize_t"
  | .ptr c => c ++ " *"
  | .agg c _ => c

def Ty.bits : Ty → Nat
  | .bool => 1
  | .u8 | .i8 => 8
  | .u16 | .i16 => 16
  | .u32 | .i32 => 32
  | _ => 64

def Ty.signed : Ty → Bool
  | .i8 | .i16 | .i32 | .i64 | .ssize => true
  | _ => false

def Ty.isPtr : Ty → Bool
  | .ptr _ => true
  | _ => false

def Ty.isAgg : Ty → Bool
  | .agg .. => true
  | _ => false

/-- The initializer that makes a struct or union all zero. `{0}` sets the first member, and C makes
the others zero; a union's bytes outside its first member are zero only with `{}` (C23, and GCC's C). -/
def Ty.zeroInit (t : Ty) : String :=
  match t with
  | .agg _ true => "{}"
  | _ => "{0}"

/-- The least and greatest values of a type. -/
def Ty.min (t : Ty) : Int := if t.signed then -(2 ^ (t.bits - 1) : Int) else 0
def Ty.max (t : Ty) : Int := if t.signed then 2 ^ (t.bits - 1) - 1 else 2 ^ t.bits - 1

/-- Whether every value of `s` is a value of `t`. -/
def Ty.holds (t s : Ty) : Bool :=
  !t.isPtr && !s.isPtr && !t.isAgg && !s.isAgg && t.min ≤ s.min && s.max ≤ t.max

/-- `v` converted to `t`: modulo 2^N, and to `bool`, whether it is nonzero. -/
def Ty.wrap (t : Ty) (v : Int) : Int :=
  if t == .bool then (if v == 0 then 0 else 1)
  else
    let m := v % (2 ^ t.bits : Int)
    if t.signed && m > t.max then m - 2 ^ t.bits else m

/-- Arithmetic operators. Signed ones wrap in `Op.eval`, which C compilers do with `-fwrapv`; under
ISO C, `CStyle.CSem` makes a signed result outside its type undefined. -/
inductive Op where
  | add | sub | mul
  /-- Undefined for a zero divisor, and for the least value of a signed type divided by -1. -/
  | div | mod
  /-- Undefined for a count outside `[0, N)`. -/
  | shl | shr
  | and | xor | or
  deriving DecidableEq, Inhabited, Repr

inductive Cmp where
  | lt | le | gt | ge | eq | ne
  deriving DecidableEq, Inhabited, Repr

/-- The number of elements of an array: a constant, or the value of the `size_t` variable `x`, which
holds an array parameter's. -/
inductive Len where
  | const (n : Nat)
  | var (x : String)
  deriving BEq, Inhabited, Repr

mutual

/-- An object a variable holds, or a part of one. -/
inductive Place where
  | var (x : String)
  /-- `*p`, for a pointer parameter `p`. -/
  | deref (p : String)
  /-- The member `m` of a struct or union. -/
  | member (p : Place) (m : String)
  /-- `p[i]`, for an array of `n` elements. Undefined unless `0 ≤ i < n`. -/
  | index (p : Place) (n : Len) (i : E)

/-- Expressions. None has an effect. -/
inductive E where
  /-- The constant `v` of type `t`, written in hex if `hex`. -/
  | lit (t : Ty) (v : Int) (hex : Bool := false)
  /-- A name for the constant `v` of type `t`: a macro or an enumerator. -/
  | named (x : String) (t : Ty) (v : Int)
  /-- A variable of type `t`. `*p`, for a pointer parameter `p`, is the variable `"*p"`. -/
  | var (t : Ty) (x : String)
  /-- `a[i]`, for an array of `n` elements of type `t`. Undefined unless `0 ≤ i < n`. -/
  | index (t : Ty) (a : String) (n : Len) (i : E)
  | neg (t : Ty) (a : E)
  | compl (t : Ty) (a : E)
  /-- `!a`, for a `bool`. -/
  | not (a : E)
  /-- `a op b`, both operands and the result of type `t`, which is at least as wide as `int`. A
  shift's count has a type of its own. -/
  | bin (op : Op) (t : Ty) (a b : E)
  /-- `a op b`, both operands of type `t`; a `bool`. -/
  | cmp (op : Cmp) (t : Ty) (a b : E)
  | land (a b : E)
  | lor (a b : E)
  /-- `c ? a : b`, both arms of type `t`. -/
  | cond (t : Ty) (c a b : E)
  /-- `a`, of type `s`, converted to `t`. -/
  | cast (t s : Ty) (a : E)
  /-- A call of a function without effects. -/
  | call (t : Ty) (f : String) (args : List E)
  /-- The value of type `t` at `p`. -/
  | load (t : Ty) (p : Place)
  /-- The value of the bit field at `p`, `w` bits wide and `signed` or not, converted to `t`, which
  holds every value of the field. C gives a bit field a type of its own: `int` for one narrower than
  `int`, and under GCC a type of the field's width for a wider one, in which `+` and `<<` wrap at
  that width. So it is read cast to `t`, but for a `bool`, which reads as 0 or 1 anyway. -/
  | field (t : Ty) (p : Place) (w : Nat) (signed : Bool)
  /-- The struct or union `t` with every byte zero. -/
  | zero (t : Ty)
  /-- The struct `t` with the members `ms` given, in that order, and every other one zero. -/
  | init (t : Ty) (ms : List (String × E))
  /-- The number of elements before the first zero among the first `n` of the array at `p`, of
  elements of type `t`, or `n` if none is zero: a `size_t`. Undefined unless the array has at least
  `n` elements. A call of `strnlenFn t`, which the file defines: a freestanding target has no
  `strnlen`. -/
  | strnlen (t : Ty) (p : Place) (n : E)

end

deriving instance BEq, Repr for Place, E
instance : Inhabited E := ⟨.lit .bool 0⟩
instance : Inhabited Place := ⟨.var ""⟩

/-- What a call statement passes: a value, or a pointer to a variable the function may write. -/
inductive Arg where
  | val (e : E)
  | ref (x : String)
  /-- `&p`. -/
  | addr (p : Place)
  /-- The array at `p`, which has `n` elements, as two arguments: a pointer to its first element,
  and `n` as a `size_t`. -/
  | arr (p : Place) (n : Len)
  deriving BEq, Inhabited, Repr

/-- Where a call statement's result goes: a variable, one declared there, or the function's own
result. -/
inductive Dest where
  | var (x : String)
  | place (p : Place)
  | decl (t : Ty) (c x : String)
  | ret
  deriving BEq, Inhabited, Repr

/-- Statements. A type's `c` is its C spelling, such as a typedef's name, and `t` the type it
is. A value stored to a variable or element is converted to its type, as C converts it. -/
inductive S where
  | skip
  | seq (a b : S)
  /-- `c x = e;`, the variable's scope the statements after it in its block. -/
  | decl (t : Ty) (c x : String) (e : E)
  /-- `c x[n] = {es};`, for elements of type `t`, the elements after `es` zero. -/
  | declArr (t : Ty) (c x : String) (n : Nat) (es : List E)
  /-- `c x[n] = "...";`, for an array of `int8_t` or `uint8_t`: its first elements the bytes `bs`,
  fewer than `n`, and the others zero. -/
  | declStr (c x : String) (n : Nat) (bs : List UInt8)
  | assign (x : String) (e : E)
  /-- `a[i] = e;`, for an array of `n` elements of type `t`. Undefined unless `0 ≤ i < n`. -/
  | store (t : Ty) (a : String) (n : Len) (i e : E)
  /-- `p = e;`, for a value of type `t`. A bit field keeps the low bits of `e`, as GCC and Clang
  convert to it, signed or not; so does one an initializer (`init`) gives. -/
  | set (t : Ty) (p : Place) (e : E)
  | call (dest : Option Dest) (f : String) (args : List Arg)
  | ite (c : E) (a b : S)
  | while (c : E) (body : S)
  | doWhile (body : S) (c : E)
  /-- `for (init; c; steps) body`. `steps` are assignments. -/
  | for (init : S) (c : E) (steps : List S) (body : S)
  /-- `switch (e)`: each case's constants and body. No case falls through to the next; `break`
  is implied at the end of each. -/
  | switch (e : E) (cases : List (List E × S)) (default : Option S)
  | brk
  | cont
  | ret (e : Option E)
  deriving Inhabited, Repr

/-- A function. `sig` is its C declaration, without the semicolon. -/
structure Fn where
  name : String
  sig : String
  /-- The parameters, as variables of their types: `x` for a value, `*p` for a pointer written
  through. -/
  params : List (String × Ty)
  /-- The parameters `*p`, in order. -/
  outs : List String
  /-- The result's type; `none` for `void`. -/
  ret : Option Ty
  static : Bool
  body : S
  /-- Conditions on its parameters that every call meets, shown in a comment. -/
  pre : List E := []
  /-- Conditions on the static variables that hold where it begins, for the invariant its module's
  refinements prove, shown in a comment. -/
  holds : List E := []
  deriving Inhabited, Repr

/-! ## Evaluation of constants -/

def Op.eval (op : Op) (t : Ty) (a b : Int) : Option Int :=
  let nat (f : Nat → Nat → Nat) := some (t.wrap (f (a % 2 ^ t.bits).toNat (b % 2 ^ t.bits).toNat))
  match op with
  | .add => some (t.wrap (a + b))
  | .sub => some (t.wrap (a - b))
  | .mul => some (t.wrap (a * b))
  -- The least value divided by -1 overflows, which traps even with `-fwrapv`.
  | .div => if b == 0 || (t.signed && a == t.min && b == -1) then none else some (t.wrap (a.tdiv b))
  | .mod => if b == 0 || (t.signed && a == t.min && b == -1) then none else some (t.wrap (a.tmod b))
  | .shl => if b < 0 || b ≥ t.bits then none else some (t.wrap (a * 2 ^ b.toNat))
  | .shr => if b < 0 || b ≥ t.bits then none else some (t.wrap (a >>> b.toNat))
  | .and => nat (· &&& ·)
  | .xor => nat (· ^^^ ·)
  | .or => nat (· ||| ·)

def Cmp.eval (op : Cmp) (a b : Int) : Bool :=
  match op with
  | .lt => a < b | .le => a ≤ b | .gt => a > b | .ge => a ≥ b | .eq => a == b | .ne => a != b

/-- The value of an expression without variables or calls, unless it is undefined. -/
def E.const? : E → Option Int
  | .lit _ v _ | .named _ _ v => some v
  | .var .. | .index .. | .call .. | .load .. | .field .. | .zero _ | .init .. | .strnlen .. => none
  | .neg t a => do return t.wrap (-(← a.const?))
  | .compl t a => do return t.wrap (-(← a.const?) - 1)
  | .not a => do return if (← a.const?) == 0 then 1 else 0
  | .bin op t a b => do op.eval t (← a.const?) (← b.const?)
  | .cmp op _ a b => do return if op.eval (← a.const?) (← b.const?) then 1 else 0
  | .land a b => do if (← a.const?) == 0 then return 0 else b.const?
  | .lor a b => do if (← a.const?) != 0 then return 1 else b.const?
  | .cond _ c a b => do if (← c.const?) != 0 then a.const? else b.const?
  | .cast t _ a => do return t.wrap (← a.const?)

/-! ## Printing -/

/-- `c x`, with a pointer's star at the name. -/
def declText (c x : String) : String := if c.endsWith "*" then c ++ x else c ++ " " ++ x

/-- C's precedence of the operators, as `CStyle.Syntax` has them. -/
def Op.prec : Op → Nat
  | .mul | .div | .mod => 70 | .add | .sub => 65 | .shl | .shr => 60
  | .and => 45 | .xor => 40 | .or => 35

def Op.c : Op → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%" | .shl => "<<"
  | .shr => ">>" | .and => "&" | .xor => "^" | .or => "|"

def Cmp.prec : Cmp → Nat
  | .eq | .ne => 50 | _ => 55

def Cmp.c : Cmp → String
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "==" | .ne => "!="

def hexText (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- The constant `v` of type `t`, and its precedence. A type narrower than `int` has no constants:
one is a cast. -/
def litText (t : Ty) (v : Int) (hex : Bool) : String × Nat :=
  let digits (n : Nat) := if hex then hexText n else toString n
  let signed (suffix : String) : String × Nat :=
    -- `-2147483648` negates a constant too big for `int`.
    if v == t.min then (s!"(-{t.max}{suffix} - 1)", 1000)
    else if v < 0 then (s!"-{digits v.natAbs}{suffix}", 100)
    -- A hex constant that fits `int` or `long` has that type, as a decimal one does.
    else (digits v.natAbs ++ suffix, 1000)
  match t with
  | .bool => (if v == 0 then "false" else "true", 1000)
  | .i32 => signed ""
  | .i64 => signed "ll"
  | .ssize => signed "l"
  | .u32 => (digits v.toNat ++ "u", 1000)
  | .u64 => (digits v.toNat ++ "ull", 1000)
  | .size => (digits v.toNat ++ "ul", 1000)
  | .ptr c => if v == 0 then ("NULL", 1000) else (s!"({c} *)(uintptr_t){digits v.toNat}ull", 100)
  | .agg c _ => (s!"({c}){t.zeroInit}", 1000)
  | .u8 | .u16 | .i8 | .i16 => (s!"({t.c}){v}", 100)

/-- The name of the function `strnlenFn t` defines. -/
def strnlenName (t : Ty) : String := "cstyle_strnlen_" ++ (t.c.dropEnd 2).toString

mutual

/-- An expression's text and its precedence. -/
def E.text : E → String × Nat
  | .lit t v hex => litText t v hex
  | .named x _ _ => (x, 1000)
  | .var _ x => (x, if x.startsWith "*" then 100 else 1000)
  | .index _ a _ i => (s!"{a}[{i.text.1}]", 1000)
  | .neg _ a =>
    -- `- -x` is not `--x`.
    let (s, p) := a.text
    (if p < 100 || s.startsWith "-" then s!"-({s})" else "-" ++ s, 100)
  | .compl _ a => ("~" ++ E.atPrec a 100, 100)
  | .not a => ("!" ++ E.atPrec a 100, 100)
  | .bin op _ a b =>
    (s!"{E.operand op.prec true a} {op.c} {E.operand op.prec false b}", op.prec)
  | .cmp op _ a b => (s!"{E.operand op.prec true a} {op.c} {E.operand op.prec false b}", op.prec)
  | .land a b => (s!"{E.atPrec a 30} && {E.atPrec b 31}", 30)
  | .lor a b =>
    -- `a || (b && c)`: compilers warn without the parentheses.
    (s!"{E.atPrec a (if a matches .land .. then 31 else 25)} || {E.atPrec b 31}", 25)
  | .cond _ c a b => (s!"{E.atPrec c 26} ? {E.arm a} : {E.arm b}", 20)
  | .cast t s a =>
    match t, s with
    | .ptr _, _ => (s!"({t.c})(uintptr_t){E.atPrec a 100}", 100)
    | _, .ptr _ =>
      let p := s!"(uintptr_t){E.atPrec a 100}"
      (if t == .u64 then p else s!"({t.c}){p}", 100)
    | _, _ => (s!"({t.c}){E.atPrec a 100}", 100)
  | .call _ f args => (s!"{f}({E.argTexts args})", 1000)
  | .load _ p => (Place.text p, if p matches .deref _ then 100 else 1000)
  | .field t p .. => if t == .bool then (Place.text p, 1000) else (s!"({t.c}){Place.text p}", 100)
  | .zero t => litText t 0 false
  | .init t ms => (s!"({t.c})\{ {E.memberInits ms} }", 1000)
  | .strnlen t p n => (s!"{strnlenName t}({Place.text p}, {E.stored n})", 1000)

/-- The text of a place. -/
def Place.text : Place → String
  | .var x => x
  | .deref p => "*" ++ p
  | .member (.deref p) m => s!"{p}->{m}"
  | .member p m => s!"{Place.text p}.{m}"
  | .index p _ i => s!"{Place.text p}[{i.text.1}]"

/-- `e` as an initializer: a struct's members in braces. -/
def E.initText : E → String
  | .zero t => t.zeroInit
  | .init _ ms => s!"\{ {E.memberInits ms} }"
  | e => E.stored e

def E.memberInits : List (String × E) → String
  | [] => ""
  | [(m, e)] => s!".{m} = {E.initText e}"
  | (m, e) :: ms => s!".{m} = {E.initText e}, {E.memberInits ms}"

/-- `e` in parentheses if it binds looser than `p`. -/
def E.atPrec (e : E) (p : Nat) : String :=
  let (s, q) := e.text
  if q < p then s!"({s})" else s

/-- An arm of `?:`, where a constant needs no type narrower than `int`. -/
def E.arm : E → String
  | .lit t v hex => if t.bits < 32 && t != .bool then (litText .i32 v hex).1 else (litText t v hex).1
  | e => E.atPrec e 26

/-- An operand of an operator of precedence `p`. Where C engineers and compilers want parentheses
although C does not need them, under the bit operators and shifts, it has them. C promotes an
operand narrower than `int` itself, so a cast that only does that is left out. -/
def E.operand (p : Nat) (left : Bool) : E → String
  | .cast .i32 s a =>
    if s.bits < 32 && s != .bool then E.atPrec a (if left then p else p + 1)
    else E.atPrec (.cast .i32 s a) p
  | e =>
    let (s, q) := e.text
    let arith (r : Nat) := r == 70 || r == 65
    let cmp := p == 50 || p == 55
    let needed := q < (if left then p else p + 1)
    let wanted := q < 100 && (if q == p then cmp else !(arith q && (arith p || cmp)))
    if needed || wanted then s!"({s})" else s

/-- `e` where C converts it to the type it has anyway: an initializer, an assigned or returned
value, an argument. A cast to a type holding every value is left to C, and a small constant needs
no type. -/
def E.stored : E → String
  | .cast t s a => if t.holds s then E.stored a else (E.text (.cast t s a)).1
  | .field _ p .. => Place.text p
  | .lit t v hex =>
    if t.bits < 32 && t != .bool then (litText .i32 v hex).1 else (litText t v hex).1
  | e => e.text.1

def E.argTexts : List E → String
  | [] => ""
  | [e] => E.stored e
  | e :: es => E.stored e ++ ", " ++ E.argTexts es

end

def tabs (n : Nat) : String := String.ofList (List.replicate n '\t')

/-- `lhs = e`, or `lhs op= e` where `e` is `lhs op e'` computed in the type of `lhs`. -/
def assignText (lhs : String) (isLhs : E → Bool) (e : E) : String :=
  match e with
  | .bin op _ a b =>
    if isLhs a then s!"{lhs} {op.c}= {b.text.1}" else s!"{lhs} = {E.stored e}"
  | _ => s!"{lhs} = {E.stored e}"

def Arg.text : Arg → String
  | .val e => E.stored e
  -- `&*p` is `p`.
  | .ref x => if x.startsWith "*" then (x.drop 1).toString else "&" ++ x
  | .addr (.deref p) => p
  | .addr p => "&" ++ p.text
  | .arr p (.const n) => s!"{p.text}, {(litText .size n false).1}"
  | .arr p (.var x) => s!"{p.text}, {x}"

def callText (dest : Option Dest) (f : String) (args : List Arg) : String :=
  let call := s!"{f}({", ".intercalate (args.map Arg.text)})"
  match dest with
  | none => call
  | some (.var x) => s!"{x} = {call}"
  | some (.place p) => s!"{p.text} = {call}"
  | some (.decl _ c x) => s!"{declText c x} = {call}"
  | some .ret => s!"return {call}"

def declArrText (t : Ty) (c x : String) (n : Nat) (es : List E) : String :=
  let init := if es.isEmpty then t.zeroInit else s!"\{{", ".intercalate (es.map E.initText)}}"
  s!"{declText c x}[{n}] = {init}"

/-- The string literal of the bytes `bs`. A byte outside printable ASCII, but a newline or a tab,
is a three-digit octal escape, which, unlike `\x`, does not take in a digit after it; `?` is
escaped, so that no `??` reads as a trigraph under `-std=c11`. -/
def strLitText (bs : List UInt8) : String :=
  let byte (b : UInt8) : String :=
    if b == 0x22 then "\\\"" else if b == 0x5c then "\\\\" else if b == 0x3f then "\\?"
    else if b == 0x0a then "\\n" else if b == 0x09 then "\\t"
    else if 0x20 ≤ b && b < 0x7f then (Char.ofNat b.toNat).toString
    else
      let d (k : Nat) := (Char.ofNat ('0'.toNat + b.toNat / 8 ^ k % 8)).toString
      "\\" ++ d 2 ++ d 1 ++ d 0
  "\"" ++ String.join (bs.map byte) ++ "\""

/-- A statement that fits on a `for`'s line, without its semicolon. -/
def S.simple : S → String
  | .decl _ c x e => s!"{declText c x} = {E.initText e}"
  | .assign x e => assignText x (fun | .var _ y => y == x | _ => false) e
  | .store t a n i e => assignText s!"{a}[{i.text.1}]" (· == .index t a n i) e
  | .set t p e => assignText p.text (· == .load t p) e
  | _ => ""

/-- A body's lines after its `head`, always in braces. -/
def block (n : Nat) (head : String) (body : List String) : List String :=
  s!"{tabs n}{head} \{" :: body ++ [tabs n ++ "}"]

/-- Whether a statement never reaches what follows it. -/
def S.exits : S → Bool
  | .brk | .cont | .ret _ | .call (some .ret) .. => true
  | .seq a b => a.exits || b.exits
  | .ite _ a b => a.exits && b.exits
  | _ => false

mutual

/-- The lines of a statement, indented by `n` tabs. -/
def S.lines (n : Nat) : S → List String
  | .skip => []
  | .seq a b => S.lines n a ++ S.lines n b
  | .decl t c x e => [s!"{tabs n}{S.simple (.decl t c x e)};"]
  | .assign x e => [s!"{tabs n}{S.simple (.assign x e)};"]
  | .store t a k i e => [s!"{tabs n}{S.simple (.store t a k i e)};"]
  | .set t p e => [s!"{tabs n}{S.simple (.set t p e)};"]
  | .declArr t c x k es => [s!"{tabs n}{declArrText t c x k es};"]
  | .declStr c x k bs => [s!"{tabs n}{declText c x}[{k}] = {strLitText bs};"]
  | .call d f args => [s!"{tabs n}{callText d f args};"]
  | .ite c a .skip => block n s!"if ({c.text.1})" (S.lines (n + 1) a)
  | .ite c a b =>
    let els := match b with
      | .ite .. =>
        -- `else if`.
        match S.lines n b with
        | l :: ls => (tabs n ++ "} else " ++ (l.drop n).toString) :: ls
        | [] => []
      | _ => (tabs n ++ "} else {") :: S.lines (n + 1) b ++ [tabs n ++ "}"]
    (s!"{tabs n}if ({c.text.1}) \{" :: S.lines (n + 1) a) ++ els
  | .while c body => block n s!"while ({c.text.1})" (S.lines (n + 1) body)
  | .doWhile body c =>
    (tabs n ++ "do {") :: S.lines (n + 1) body ++ [s!"{tabs n}} while ({c.text.1});"]
  | .for init c steps body =>
    let step := ", ".intercalate (steps.map S.simple)
    block n s!"for ({S.simple init}; {c.text.1}; {step})" (S.lines (n + 1) body)
  | .switch e cases d =>
    (s!"{tabs n}switch ({e.text.1}) \{" :: S.caseLines n cases) ++
      (match d with
      | some b => (tabs n ++ "default: {") :: S.lines (n + 1) b ++
          (if b.exits then [] else [tabs (n + 1) ++ "break;"]) ++ [tabs n ++ "}"]
      | none => [tabs n ++ "default:", tabs (n + 1) ++ "break;"]) ++ [tabs n ++ "}"]
  | .brk => [tabs n ++ "break;"]
  | .cont => [tabs n ++ "continue;"]
  | .ret none => [tabs n ++ "return;"]
  | .ret (some e) => [s!"{tabs n}return {E.stored e};"]

def S.caseLines (n : Nat) : List (List E × S) → List String
  | [] => []
  | (ls, b) :: rest =>
    let labels := ls.map fun l => s!"{tabs n}case {l.text.1}:"
    (labels.dropLast ++ [(labels.getLast?.getD "") ++ " {"]) ++ S.lines (n + 1) b ++
      (if b.exits then [] else [tabs (n + 1) ++ "break;"]) ++ [tabs n ++ "}"] ++
      S.caseLines n rest

end

/-- `E.strnlen t`'s function: the number of elements before the first zero among the first `n` of
`s`, which reads no more of them. -/
def strnlenFn (t : Ty) : Fn :=
  let i := E.var .size "i"
  -- An element narrower than `int` is compared as one, as C promotes it.
  let (w, elem) := if t.bits < 32 then (Ty.i32, E.cast .i32 t (.index t "s" (.var "n") i))
    else (t, .index t "s" (.var "n") i)
  -- The array parameter `s` is not a variable of the semantics' (`CStyle.CSem`), which runs a
  -- read of it to `.outside`.
  { name := strnlenName t, sig := s!"size_t {strnlenName t}(const {t.c} *s, size_t n)", static := true
    params := [("n", .size)], outs := [], ret := some .size
    body := .seq (.decl .size "size_t" "i" (.lit .size 0)) <|
      .seq (.while (.land (.cmp .lt .size i (.var .size "n")) (.cmp .ne w elem (.lit w 0)))
        (.assign "i" (.bin .add .size i (.lit .size 1))))
      (.ret (some i)) }

def Fn.print (f : Fn) : String :=
  let sig := (if f.static then "static " else "") ++ f.sig
  let pre := f.pre.map fun c => s!"\t// Every call ensures {c.text.1}."
  let holds := f.holds.map fun c => s!"\t// Every export keeps {c.text.1}, as its refinement proves."
  "\n".intercalate (sig :: "{" :: pre ++ holds ++ S.lines 1 f.body ++ ["}"]) ++ "\n"

end CStyle.CAst

end
