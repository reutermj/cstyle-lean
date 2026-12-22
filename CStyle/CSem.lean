module

public import CStyle.CAst

/-!
# What the printed C programs do

An executable semantics of `CStyle.CAst`: what C does with a program of it, in one of two
dialects (`Dialect`): ISO C's, where a signed result outside its type is undefined, or that of C
compiled with `-fwrapv`, where it wraps. Values are integers, each within its type. An operation C
leaves undefined (an index out of bounds, a zero divisor, the least `int` divided by -1, a shift
count outside `[0, N)`, and under ISO a signed overflow) is `.ub`, as is anything a C compiler would
reject (an unknown variable, arithmetic narrower than `int`), so a theorem that a run is never `.ub`
says the C is defined. A constant outside its type is `.ub` too: C would give it another type.
Conversions to a signed type are modulo 2^N in both dialects: ISO C leaves them
implementation-defined, and GCC and Clang define them so.

Each variable, parameter, array and result has the type the program declares, and a value stored
to it, passed to it or returned is converted to that type, as C converts it: a translation that
declared the wrong type would change the result here as in the printed C. Expressions are checked
the same way: an operand whose type is not its operator's, an arm not of its `?:`'s type, or a
variable read as another type than its declaration's is `.ub`, since C would convert there and a
program that leaves the conversion out is not the one C runs. The types are those the
program's printed text spells (`Ty.c`, or the spelling a declaration carries); that the two agree
is part of what the printing is trusted for.

The functions are defined by well-founded recursion: proofs unfold them through their equations,
which the kernel checks one at a time, where structural recursion would have it unfold whole runs.

Calls go through a `Calls`, which says what each function does: `Prog.calls` runs the program's
own functions, and something else, such as a model of the platform, answers for the rest. A
proof about one function can take any `Calls` whose functions do what their own theorems say.
A platform whose model keeps state keeps it among the static variables, under names no C
identifier spells (`host.claimed` for the member `claimed` of the model `host`): the program
cannot read or write them, and the `Calls` that answers for the platform reads and writes its
model there. `CStyleTest/RefinesSem.lean` does so for a driver.

The semantics covers integers, `bool`, handles and fixed arrays of them. A program that uses a
struct, a union, a bit field, a string or an array parameter runs to `.outside`: what it does there
is not modeled. That includes a struct or union passed, returned, declared, copied or read whole,
which is checked by its type before any value of it is looked up.

Loops and calls take fuel, one unit an iteration or a call: a run that is `.fuel` did not end
within it. The semantics is about calls made one at a time, with each pointer argument its own
object, as `docs/printing-c.md` asks of C callers: a pointer argument is the variable it points
to, copied in, and copied back when the call returns.
-/

@[expose] public section

namespace CStyle.CAst

/-- A run's outcome: its result, undefined behaviour, the fuel ran out first, or the program does
something the semantics does not cover (a struct, a union, a bit field, a string, an array
parameter): a fact about the semantics, not about C. -/
inductive Res (α : Type) where
  | ok (a : α)
  | ub
  | fuel
  | outside
  deriving DecidableEq, Repr, Inhabited

instance : Monad Res where
  pure := .ok
  bind r f := match r with
    | .ok a => f a
    | .ub => .ub
    | .fuel => .fuel
    | .outside => .outside

instance : LawfulMonad Res := LawfulMonad.mk'
  (id_map := fun x => by cases x <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x _ _ => by cases x <;> rfl)

@[simp] theorem Res.pure_eq (a : α) : (pure a : Res α) = .ok a := rfl
@[simp] theorem Res.ok_bind (a : α) (f : α → Res β) : (Res.ok a >>= f) = f a := rfl
@[simp] theorem Res.ub_bind (f : α → Res β) : (Res.ub >>= f) = .ub := rfl
@[simp] theorem Res.fuel_bind (f : α → Res β) : (Res.fuel >>= f) = .fuel := rfl
@[simp] theorem Res.outside_bind (f : α → Res β) : (Res.outside >>= f) = .outside := rfl

def Res.ofOption : Option α → Res α
  | some a => .ok a
  | none => .ub

@[simp] theorem Res.ofOption_some (a : α) : Res.ofOption (some a) = .ok a := rfl
@[simp] theorem Res.ofOption_none : Res.ofOption (none : Option α) = .ub := rfl

/-- The value of the first variable `x` in `l`. -/
def valOf (x : String) : List (String × Ty × Int) → Option (Ty × Int)
  | [] => none
  | (y, t, v) :: r => if y = x then some (t, v) else valOf x r

/-- `l` with the first variable `x` holding `v`, converted to its type, unless it has none. -/
def setVal (x : String) (v : Int) : List (String × Ty × Int) → Option (List (String × Ty × Int))
  | [] => none
  | (y, t, w) :: r =>
    if y = x then some ((y, t, t.wrap v) :: r) else ((y, t, w) :: ·) <$> setVal x v r

/-- The element type and elements of the first array `a` in `l`. -/
def arrOf (a : String) : List (String × Ty × List Int) → Option (Ty × List Int)
  | [] => none
  | (y, t, xs) :: r => if y = a then some (t, xs) else arrOf a r

/-- `l` with the first array `a` holding `xs`, unless it has none. -/
def setArrOf (a : String) (xs : List Int) :
    List (String × Ty × List Int) → Option (List (String × Ty × List Int))
  | [] => none
  | (y, t, ys) :: r =>
    if y = a then some ((y, t, xs) :: r) else ((y, t, ys) :: ·) <$> setArrOf a xs r

/-- The static variables, by C name, each with its type: scalars, and arrays of elements of the
type. -/
structure Globals where
  vars : List (String × Ty × Int) := []
  arrs : List (String × Ty × List Int) := []
  deriving DecidableEq, Repr, Inhabited

/-- What a function's variables hold: the static ones, and the local ones (parameters, and for a
pointer parameter `p` the variable `*p`), the innermost first. Each has the type it is declared
with, and a value stored to it is converted to that type, as C converts it. -/
structure Store where
  g : Globals
  vars : List (String × Ty × Int) := []
  arrs : List (String × Ty × List Int) := []
  deriving DecidableEq, Repr, Inhabited

namespace Store

/-- A variable's declared type and value. -/
def getTyped (σ : Store) (x : String) : Option (Ty × Int) := (valOf x σ.vars).or (valOf x σ.g.vars)

def get (σ : Store) (x : String) : Option Int := (σ.getTyped x).map (·.2)

/-- An array's element type and elements. -/
def getArr (σ : Store) (a : String) : Option (Ty × List Int) :=
  (arrOf a σ.arrs).or (arrOf a σ.g.arrs)

/-- Stores `v` to `x`, converted to `x`'s type. -/
def set (σ : Store) (x : String) (v : Int) : Option Store :=
  match setVal x v σ.vars with
  | some vars => some { σ with vars }
  | none => (setVal x v σ.g.vars).map fun vars => { σ with g := { σ.g with vars } }

def setArr (σ : Store) (a : String) (xs : List Int) : Option Store :=
  match setArrOf a xs σ.arrs with
  | some arrs => some { σ with arrs }
  | none => (setArrOf a xs σ.g.arrs).map fun arrs => { σ with g := { σ.g with arrs } }

/-- Declares `x` of type `t` holding `v`, converted to `t`; it shadows any other `x` until its
scope ends. -/
def push (σ : Store) (x : String) (t : Ty) (v : Int) : Store :=
  { σ with vars := (x, t, t.wrap v) :: σ.vars }

def pushArr (σ : Store) (a : String) (t : Ty) (xs : List Int) : Store :=
  { σ with arrs := (a, t, xs.map t.wrap) :: σ.arrs }

/-- `σ` where the scope that started at `σ₀` ends: without what it declared. Declarations only
add to the front, so they are the first so many. -/
def close (σ σ₀ : Store) : Store :=
  { σ with vars := σ.vars.drop (σ.vars.length - σ₀.vars.length),
           arrs := σ.arrs.drop (σ.arrs.length - σ₀.arrs.length) }

end Store

/-- What each function does, by its C name: from its arguments and the static variables before
the call, its result (`none` for `void`), the values left in the variables its pointer arguments
point to, in order, and the static variables after it. -/
abbrev Calls := String → List Int → Globals → Res (Option Int × List Int × Globals)

/-- Whether `i` indexes an array of `n` elements held in `xs`. -/
def inBounds (i : Int) (n : Nat) (xs : List Int) : Bool := 0 ≤ i && i < n && i < xs.length

/-- An arithmetic operator, of the type it computes in. C computes narrower than `int` only after
promoting, so a program that asks it to is not C's. -/
def arithOk (t : Ty) : Bool := 32 ≤ t.bits && t != .bool

/-- What a signed result outside its type is. -/
inductive Dialect where
  /-- Undefined, as ISO C says: for `+`, `-`, `*` and unary `-` (C11 6.5p5), and for `<<` of a
  negative value or one whose result is outside the type (6.5.7p4). -/
  | iso
  /-- The result modulo 2^N, as C compilers make it with `-fwrapv`. -/
  | wrapv
  deriving DecidableEq, Repr, Inhabited

/-- Whether ISO C leaves `x op y`, computed in `t`, undefined where `-fwrapv` wraps it: the exact
result is outside the signed type `t`. A shift count outside `[0, N)` is undefined in both, and
`Op.eval` checks it. -/
def Op.overflows (op : Op) (t : Ty) (x y : Int) : Bool :=
  let outside (v : Int) := v < t.min || t.max < v
  t.signed && match op with
    | .add => outside (x + y)
    | .sub => outside (x - y)
    | .mul => outside (x * y)
    | .shl => x < 0 || 0 ≤ y && y < t.bits && outside (x * 2 ^ y.toNat)
    | _ => false

/-- `x op y` computed in `t`. -/
def E.arith (d : Dialect) (op : Op) (t : Ty) (x y : Int) : Res Int :=
  if !arithOk t then .ub
  else if d = .iso && op.overflows t x y then .ub
  else .ofOption (op.eval t x y)

/-- `-v` (`compl := false`) or `~v` computed in `t`. Under ISO C, `-` of the least value of a
signed type is undefined. -/
def E.unary (d : Dialect) (compl : Bool) (t : Ty) (v : Int) : Res Int :=
  if !arithOk t then .ub
  else if d = .iso && !compl && t.signed && v = t.min then .ub
  else pure (t.wrap (if compl then -v - 1 else -v))

/-- The type an expression has: the one it is annotated with, `bool` for a truth value. -/
def E.ty : E → Ty
  | .lit t .. | .named _ t _ | .var t _ | .index t .. | .neg t _ | .compl t _ | .bin _ t .. => t
  | .cond t .. | .cast t .. | .call t .. | .load t _ | .field t .. | .zero t | .init t _ => t
  | .strnlen .. => .size
  | .not _ | .cmp .. | .land .. | .lor .. => .bool

/-- Goes on if `b`; undefined otherwise. `E.eval` checks with it that each operand has the type its
operator computes in: C would convert it, and a program that leaves the conversion out is not the
one C runs. -/
def E.check (b : Bool) : Res Unit := if b then pure () else .ub

/-- Goes on if `t` is a scalar's type; `.outside` for a struct or union's, a value the semantics
does not hold. Checked before the value is looked up, which a struct's never is. -/
def E.scalar (t : Ty) : Res Unit := if t.isAgg then .outside else pure ()

/-- The constant `v` of type `t`. One outside the type would be a constant of another type in C. -/
def E.const (t : Ty) (v : Int) : Res Int := if t.wrap v = v then pure v else .ub

/-- An array's length. One kept in a variable is an array parameter's, outside the semantics. -/
def Len.eval : Len → Res Nat
  | .const n => pure n
  | .var _ => .outside

mutual

def E.eval (d : Dialect) (calls : Calls) (σ : Store) : E → Res Int
  | .lit t v _ | .named _ t v => E.const t v
  | .var t x => do
    E.scalar t
    let (t', v) ← .ofOption (σ.getTyped x)
    E.check (t' == t)
    pure v
  | .index t a n i => do
    E.scalar t
    let n ← n.eval
    let i ← E.eval d calls σ i
    let (t', xs) ← .ofOption (σ.getArr a)
    E.check (t' == t)
    if inBounds i n xs then pure xs[i.toNat]! else .ub
  | .neg t a => do
    E.check (a.ty == t)
    E.unary d false t (← E.eval d calls σ a)
  | .compl t a => do
    E.check (a.ty == t)
    E.unary d true t (← E.eval d calls σ a)
  | .not a => do
    E.check (a.ty == .bool)
    return if (← E.eval d calls σ a) = 0 then 1 else 0
  | .bin op t a b => do
    -- A shift's count has a type of its own.
    E.check (a.ty == t && (op matches .shl | .shr || b.ty == t))
    let x ← E.eval d calls σ a
    let y ← E.eval d calls σ b
    E.arith d op t x y
  | .cmp op t a b => do
    E.check (a.ty == t && b.ty == t)
    let x ← E.eval d calls σ a
    let y ← E.eval d calls σ b
    return if op.eval x y then 1 else 0
  | .land a b => do
    E.check (a.ty == .bool && b.ty == .bool)
    if (← E.eval d calls σ a) = 0 then return 0
    return if (← E.eval d calls σ b) = 0 then 0 else 1
  | .lor a b => do
    E.check (a.ty == .bool && b.ty == .bool)
    if (← E.eval d calls σ a) ≠ 0 then return 1
    return if (← E.eval d calls σ b) = 0 then 0 else 1
  | .cond t c a b => do
    E.scalar t
    E.check (a.ty == t && b.ty == t)
    if (← E.eval d calls σ c) ≠ 0 then E.eval d calls σ a else E.eval d calls σ b
  | .cast t s a => do
    E.check (a.ty == s)
    return t.wrap (← E.eval d calls σ a)
  | .call t f args => do
    E.scalar t
    let vs ← E.evalList d calls σ args
    -- A call in an expression has no effect, and a result.
    match ← calls f vs σ.g with
    | (some v, [], g) => if g = σ.g then pure v else .ub
    | _ => .ub
  | .load .. | .field .. | .zero _ | .init .. | .strnlen .. => .outside
termination_by e => sizeOf e

def E.evalList (d : Dialect) (calls : Calls) (σ : Store) : List E → Res (List Int)
  | [] => pure []
  | e :: es => do
    let v ← E.eval d calls σ e
    return v :: (← E.evalList d calls σ es)
termination_by es => sizeOf es

end

/-- What a call passes: a value, or the value of the variable it points to. -/
def Arg.eval (d : Dialect) (calls : Calls) (σ : Store) : Arg → Res Int
  | .val e => e.eval d calls σ
  | .ref x => .ofOption (σ.get x)
  | .addr _ | .arr .. => .outside

/-- Where a statement leaves its block. -/
inductive Flow where
  | normal
  | brk
  | cont
  | ret (v : Option Int)
  deriving DecidableEq, Repr, Inhabited

/-- Whether a condition holds. -/
def cond (d : Dialect) (calls : Calls) (c : E) (σ : Store) : Res Bool := do
  return (← c.eval d calls σ) ≠ 0

/-- A loop: while `test` holds, the body, then `step`. Each iteration takes a unit of fuel. -/
def loop (test : Store → Res Bool) (body : Store → Res (Flow × Store))
    (step : Store → Res Store) : Nat → Store → Res (Flow × Store)
  | 0, _ => .fuel
  | n + 1, σ => do
    if !(← test σ) then return (.normal, σ)
    let (fl, σ') ← body σ
    match fl with
    | .brk => return (.normal, σ')
    | .ret v => return (.ret v, σ')
    | .normal | .cont => loop test body step n (← step σ')

/-- `do body while (test)`. -/
def doLoop (body : Store → Res (Flow × Store)) (test : Store → Res Bool) :
    Nat → Store → Res (Flow × Store)
  | 0, _ => .fuel
  | n + 1, σ => do
    let (fl, σ') ← body σ
    match fl with
    | .brk => return (.normal, σ')
    | .ret v => return (.ret v, σ')
    | .normal | .cont => if ← test σ' then doLoop body test n σ' else return (.normal, σ')

/-- `σ` after a call returned `outs` for the variables `args` point to. -/
def writeBack (σ : Store) : List Arg → List Int → Option Store
  | [], [] => some σ
  | .val _ :: args, outs => writeBack σ args outs
  | .ref x :: args, v :: outs => do writeBack (← σ.set x v) args outs
  | .ref _ :: _, [] => none
  | [], _ :: _ => none
  | .addr _ :: _, _ => none
  | .arr .. :: _, _ => none

/-- Runs `x` as a block: what it declares ends with it. -/
def inBlock (σ : Store) (x : Res (Flow × Store)) : Res (Flow × Store) := do
  let (fl, σ') ← x
  return (fl, σ'.close σ)

mutual

/-- Runs a statement: where it leaves, and the variables after it. -/
def S.exec (d : Dialect) (calls : Calls) (fuel : Nat) : S → Store → Res (Flow × Store)
  | .skip, σ => pure (.normal, σ)
  | .seq a b, σ => do
    let (fl, σ) ← S.exec d calls fuel a σ
    match fl with
    | .normal => S.exec d calls fuel b σ
    | fl => pure (fl, σ)
  | .decl t _ x e, σ => do
    E.scalar t
    return (.normal, σ.push x t (← e.eval d calls σ))
  | .declArr t _ x n es, σ => do
    E.scalar t
    let vs ← E.evalList d calls σ es
    if vs.length ≤ n then return (.normal, σ.pushArr x t (vs ++ List.replicate (n - vs.length) 0))
    else .ub
  | .assign x e, σ => do
    let v ← e.eval d calls σ
    return (.normal, ← .ofOption (σ.set x v))
  | .store t a n i e, σ => do
    E.scalar t
    let n ← n.eval
    let i ← i.eval d calls σ
    let v ← e.eval d calls σ
    let (t, xs) ← .ofOption (σ.getArr a)
    if inBounds i n xs then return (.normal, ← .ofOption (σ.setArr a (xs.set i.toNat (t.wrap v))))
    else .ub
  | .call dst f args, σ => do
    -- Two pointers to one variable would alias, which the copies in and out do not model.
    if !(args.filterMap fun | .ref x => some x | _ => none).Nodup then .ub
    let vs ← args.mapM (Arg.eval d calls σ)
    let (r, outs, g) ← calls f vs σ.g
    let σ ← .ofOption (writeBack { σ with g } args outs)
    match dst, r with
    | none, _ => return (.normal, σ)
    | some (.var x), some v => return (.normal, ← .ofOption (σ.set x v))
    | some (.decl t _ x), some v => do
      E.scalar t
      return (.normal, σ.push x t v)
    | some .ret, some v => return (.ret (some v), σ)
    | some (.place _), some _ => .outside
    | some _, none => .ub
  | .ite c a b, σ => do
    if ← cond d calls c σ then inBlock σ (S.exec d calls fuel a σ)
    else inBlock σ (S.exec d calls fuel b σ)
  | .while c body, σ =>
    loop (cond d calls c) (fun σ => inBlock σ (S.exec d calls fuel body σ)) pure fuel σ
  | .doWhile body c, σ =>
    doLoop (fun σ => inBlock σ (S.exec d calls fuel body σ)) (cond d calls c) fuel σ
  | .for init c steps body, σ => inBlock σ do
    let (_, σ') ← S.exec d calls fuel init σ
    loop (cond d calls c) (fun σ => inBlock σ (S.exec d calls fuel body σ))
      (S.execSteps d calls fuel steps) fuel σ'
  | .switch e cases dflt, σ => do
    let v ← e.eval d calls σ
    let r ← match ← S.execCases d calls fuel v cases σ with
      | some r => pure r
      | none => match dflt with
        | some b => S.exec d calls fuel b σ
        | none => pure (.normal, σ)
    return (if r.1 = .brk then .normal else r.1, r.2.close σ)
  | .set .., _ | .declStr .., _ => .outside
  | .brk, σ => pure (.brk, σ)
  | .cont, σ => pure (.cont, σ)
  | .ret none, σ => pure (.ret none, σ)
  | .ret (some e), σ => do return (.ret (some (← e.eval d calls σ)), σ)
termination_by s => sizeOf s

/-- A `for`'s steps. -/
def S.execSteps (d : Dialect) (calls : Calls) (fuel : Nat) : List S → Store → Res Store
  | [], σ => pure σ
  | s :: ss, σ => do
    let (_, σ) ← S.exec d calls fuel s σ
    S.execSteps d calls fuel ss σ
termination_by ss => sizeOf ss

/-- The body of the first case with `v` among its labels, if one has. -/
def S.execCases (d : Dialect) (calls : Calls) (fuel : Nat) (v : Int) :
    List (List E × S) → Store → Res (Option (Flow × Store))
  | [], _ => pure none
  | (ls, b) :: rest, σ => do
    if v ∈ (← E.evalList d calls σ ls) then return some (← S.exec d calls fuel b σ)
    else S.execCases d calls fuel v rest σ
termination_by cs => sizeOf cs

end

/-- What the function `f` does when called with `args` (for a pointer parameter, the value it
points to) and the static variables `g`: see `Calls`. -/
def Fn.run (d : Dialect) (calls : Calls) (fuel : Nat) (f : Fn) (args : List Int) (g : Globals) :
    Res (Option Int × List Int × Globals) := do
  -- A struct or union passed or returned whole is not a value the semantics holds.
  if f.params.any (·.2.isAgg) || f.ret.any (·.isAgg) then .outside
  if args.length ≠ f.params.length then .ub
  let σ : Store := { g, vars := f.params.zipWith (fun (x, t) v => (x, t, t.wrap v)) args }
  let (fl, σ') ← S.exec d calls fuel f.body σ
  let outs ← f.outs.mapM fun x => Res.ofOption (σ'.get x)
  match fl, f.ret with
  | .normal, _ | .ret none, _ => return (none, outs, σ'.g)
  -- The value returned is converted to the result's type.
  | .ret (some v), some t => return (some (t.wrap v), outs, σ'.g)
  | .ret (some _), none | .brk, _ | .cont, _ => .ub

/-- A printed file's functions, and its static variables as they start. -/
structure Prog where
  fns : List Fn
  globals : Globals
  deriving Repr, Inhabited

/-- What the functions of `fns` do, run with `fuel`; `ext` answers for the others. Each call takes
a unit of fuel. -/
def Prog.calls (d : Dialect) (fns : List Fn) (ext : Calls) : Nat → Calls
  | 0 => fun _ _ _ => .fuel
  | n + 1 => fun f args g => match fns.find? (·.name = f) with
    | some fn => fn.run d (Prog.calls d fns ext n) n args g
    | none => ext f args g

/-- Calls the function `f` of `p` with `args`, from static variables `g`: with no platform. -/
def Prog.call (p : Prog) (d : Dialect) (fuel : Nat) (f : String) (args : List Int)
    (g : Globals := p.globals) :
    Res (Option Int × List Int × Globals) :=
  Prog.calls d p.fns (fun _ _ _ => .ub) (fuel + 1) f args g

end CStyle.CAst

end
