module

/-!
Runtime support for C-style Lean: the C scalar type names, and the classes that give C's casts,
conditions, array indices and bit fields their meaning.
-/

@[expose] public section

/-! C's fixed-width types are abbreviations, so signatures and proof goals show `uint32_t` while
every lemma and instance about `UInt32` still applies. -/

abbrev void := Unit
abbrev uint8_t := UInt8
abbrev uint16_t := UInt16
abbrev uint32_t := UInt32
abbrev uint64_t := UInt64
abbrev int8_t := Int8
abbrev int16_t := Int16
abbrev int32_t := Int32
abbrev int64_t := Int64
abbrev size_t := USize
abbrev ssize_t := ISize
/-- An integer that holds a pointer: a handle's identity (`CHandle`). -/
abbrev uintptr_t := UInt64
abbrev float := Float32
abbrev double := Float

/--
C's `strnlen` over the elements `getU s i` of an array of `size` elements: the number before the
first zero, counting at most `n` of them.
-/
@[specialize] def strnlenBy [BEq α] [OfNat α 0] (getU : σ → USize → α) (size : σ → Nat) (s : σ) (n : USize) :
    size_t :=
  go 0
where
  -- Counted in a `USize`, which compiles to a machine word, where a `Nat` would be checked for
  -- overflow at every step; a loop, where `findIdx?` would allocate its `Option`.
  go (i : USize) : size_t :=
    if h : i < min n (size s).toUSize then
      if getU s i == 0 then i else go (i + 1)
    else min n (size s).toUSize
  termination_by (min n (size s).toUSize).toNat - i.toNat
  decreasing_by
    have hlt : i.toNat < (min n (size s).toUSize).toNat := USize.lt_iff_toNat_lt.mp h
    have hsz : (min n (size s).toUSize).toNat < 2 ^ System.Platform.numBits :=
      (min n (size s).toUSize).toNat_lt_two_pow_numBits
    rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega

/-- An element C's byte functions (`memcmp`, `strncmp`) compare, as the `unsigned char` it is. -/
class CByte (α : Type) where
  toByte : α → UInt8

instance : CByte UInt8 := ⟨id⟩
instance : CByte Int8 := ⟨Int8.toUInt8⟩

/--
C's `memcmp` (`stopAtZero` false) or `strncmp` (true) over the elements `getU a i` and `getU b i`
of two arrays: comparing them as unsigned bytes, at most `n` and at most either array's size, and
for `strncmp` up to a zero both have, the sign of the first difference: -1, 0 or 1. Where C reads
past the end of an array, this stops at it.
-/
@[specialize] def bytesCmpBy [CByte α] (stopAtZero : Bool) (getU : σ → USize → α)
    (size : σ → Nat) (a b : σ) (n : USize) : int32_t :=
  go 0
where
  go (i : USize) : int32_t :=
    if h : i < min n (min (size a) (size b)).toUSize then
      let x := CByte.toByte (getU a i)
      let y := CByte.toByte (getU b i)
      if x < y then -1
      else if y < x then 1
      else if stopAtZero && x == 0 then 0
      else go (i + 1)
    else 0
  termination_by (min n (min (size a) (size b)).toUSize).toNat - i.toNat
  decreasing_by
    have hlt : i.toNat < (min n (min (size a) (size b)).toUSize).toNat := USize.lt_iff_toNat_lt.mp h
    have hsz : (min n (min (size a) (size b)).toUSize).toNat < 2 ^ System.Platform.numBits :=
      (min n (min (size a) (size b)).toUSize).toNat_lt_two_pow_numBits
    rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega

/--
What a C array parameter `T x[]` is: an `Array`, or a fixed array a caller declared (see
`cstyle_fixed_array%`), which a call then passes as it is. Lean specializes the function for each
instance its callers use, so a fixed array's elements are read and written in place.
-/
class CArray (σ : Type) (α : outParam Type) where
  get : σ → Nat → α
  modify : σ → Nat → (α → α) → σ
  getU : σ → USize → α
  modifyU : σ → USize → (α → α) → σ
  toArray : σ → Array α
  size : σ → Nat
  /-- `strnlenBy getU size`, which a fixed array of bytes computes with C's `strnlen`. -/
  strnlen [BEq α] [OfNat α 0] : σ → USize → size_t := strnlenBy getU size
  /-- `bytesCmpBy false getU size`, which a fixed array of bytes computes with C's `memcmp`. -/
  memcmp [CByte α] : σ → σ → USize → int32_t := bytesCmpBy false getU size
  /-- `bytesCmpBy true getU size`, which a fixed array of bytes computes with C's `strncmp`. -/
  strncmp [CByte α] : σ → σ → USize → int32_t := bytesCmpBy true getU size

instance [Inhabited α] : CArray (Array α) α where
  get a i := a[i]!
  modify a i f := a.modify i f
  getU a i := a[i.toNat]!
  modifyU a i f := a.modify i.toNat f
  toArray a := a
  size a := a.size

@[simp] theorem CArray.get_array [Inhabited α] (a : Array α) (i : Nat) : CArray.get a i = a[i]! := rfl
@[simp] theorem CArray.modify_array [Inhabited α] (a : Array α) (i : Nat) (f : α → α) :
    CArray.modify a i f = a.modify i f := rfl
@[simp] theorem CArray.getU_array [Inhabited α] (a : Array α) (i : USize) :
    CArray.getU a i = a[i.toNat]! := rfl
@[simp] theorem CArray.modifyU_array [Inhabited α] (a : Array α) (i : USize) (f : α → α) :
    CArray.modifyU a i f = a.modify i.toNat f := rfl
@[simp] theorem CArray.toArray_array [Inhabited α] (a : Array α) : CArray.toArray a = a := rfl
@[simp] theorem CArray.size_array [Inhabited α] (a : Array α) : CArray.size a = a.size := rfl

/--
A heap array, `T *xs = calloc(n, sizeof(T))`: an array that can be allocated zeroed. For bytes it is
a `ByteArray` (`char` an `Int8Array` over one) and for `double` a `FloatArray`, which keep their
elements unboxed; for other types an `Array`.
-/
class CHeapArray (σ : Type) (α : outParam Type) extends CArray σ α where
  /-- `n` zeroed elements. -/
  zeros : Nat → σ

instance [Inhabited α] : CHeapArray (Array α) α where
  zeros n := Array.replicate n default

instance : CHeapArray ByteArray UInt8 where
  get a i := a.get! i
  modify a i f := a.set! i (f (a.get! i))
  -- Unboxed reads and writes, checked against the size.
  getU a i := if h : i.toNat < a.size then a.uget i h else 0
  modifyU a i f := if h : i.toNat < a.size then a.uset i (f (a.uget i h)) h else a
  toArray a := a.data
  size a := a.size
  zeros n := ⟨Array.replicate n 0⟩

instance : CHeapArray FloatArray Float where
  get a i := a.get! i
  modify a i f := a.set! i (f (a.get! i))
  -- Unboxed reads and writes, checked against the size.
  getU a i := if h : i.toNat < a.size then a.uget i h else 0
  modifyU a i f := if h : i.toNat < a.size then a.uset i (f (a.uget i h)) h else a
  toArray a := a.data
  size a := a.size
  zeros n := ⟨Array.replicate n 0⟩

-- Structs holding heap arrays derive these.
instance (priority := low) : BEq FloatArray := ⟨fun a b => a.data == b.data⟩
instance (priority := low) : Repr FloatArray := ⟨fun a n => reprPrec a.data n⟩
instance (priority := low) : Repr ByteArray := ⟨fun a n => reprPrec a.data n⟩

/-- `char` elements, `Int8`s, kept as a `ByteArray` of their bits. -/
structure CStyle.Int8Array where
  bytes : ByteArray
  deriving Inhabited, BEq, DecidableEq, Repr

instance : CHeapArray CStyle.Int8Array Int8 where
  get a i := (a.bytes.get! i).toInt8
  modify a i f := ⟨a.bytes.set! i (f (a.bytes.get! i).toInt8).toUInt8⟩
  getU a i := if h : i.toNat < a.bytes.size then (a.bytes.uget i h).toInt8 else 0
  modifyU a i f :=
    if h : i.toNat < a.bytes.size then ⟨a.bytes.uset i (f (a.bytes.uget i h).toInt8).toUInt8 h⟩ else a
  toArray a := a.bytes.data.map (·.toInt8)
  size a := a.bytes.size
  zeros n := ⟨⟨Array.replicate n 0⟩⟩

/-- `strnlen(s, n)`: the number of elements of `s` before its first zero, at most `n`. Read in
place, so that a fixed array is not converted to an `Array` for it. -/
@[inline] def strnlen [CArray σ α] [BEq α] [OfNat α 0] (s : σ) (n : size_t) : size_t :=
  CArray.strnlen s n

/-- `memcmp(a, b, n)`: the sign of the first difference in the first `n` bytes of `a` and `b`, as
unsigned bytes, and at most their sizes: -1, 0 or 1. -/
@[inline] def memcmp [CArray σ α] [CByte α] (a b : σ) (n : size_t) : int32_t :=
  CArray.memcmp a b n

/-- `strncmp(a, b, n)`: as `memcmp`, stopping at a zero both strings have. -/
@[inline] def strncmp [CArray σ α] [CByte α] (a b : σ) (n : size_t) : int32_t :=
  CArray.strncmp a b n

/-- `strlen(s)`: the number of elements of `s` before its first zero, or all of them. -/
@[inline] def strlen [CArray σ α] [BEq α] [OfNat α 0] (s : σ) : size_t :=
  CArray.strnlen s (CArray.size s).toUSize

namespace CStyle

/-- `(β)x`. Integer conversions follow C: widening sign- or zero-extends by the source's
signedness, narrowing keeps the low bits. Float-to-integer saturates where C leaves the result
undefined. -/
class CCast (α : Type) (β : Type) where
  cast : α → β

instance (priority := low) : CCast α α := ⟨id⟩

/-- A C condition: nonzero is true. -/
class CCond (α : Type) where
  isTrue : α → Bool

instance : CCond Bool := ⟨id⟩

@[simp] theorem CCond.isTrue_bool (b : Bool) : CCond.isTrue b = b := rfl

/--
A pointer `T *` to one object on the heap, of type `P`: `NULL` or an object holding a `T`. For a
struct, `P` is `T.Ptr`, an inductive type whose constructor holds the struct's members, so that the
object is one allocation as C's is; for other types it is `Option T`.
-/
class CPtr (P : Type) (T : outParam Type) where
  null : P
  isSome : P → Bool
  /-- `*p`: the object's value, zero for `NULL`. -/
  get : P → T
  /-- `*p = f(*p)`: nothing for `NULL`. -/
  modify : P → (T → T) → P
  /-- A new object holding the value. -/
  new : T → P

instance [Inhabited α] : CPtr (Option α) α where
  null := none
  isSome := Option.isSome
  get p := p.getD default
  modify p f := p.map f
  new := some

/-- A pointer is true when it is not `NULL`. -/
instance [CPtr P T] : CCond P := ⟨CPtr.isSome⟩

/--
A pointer `T *` to an incomplete struct `T`, declared `struct T;` without members: an opaque
handle. A library hands such pointers out, and its callers keep them, compare them and pass them
back without ever seeing the object. Here there is no object: a handle is an identity, `id`, with
`NULL` as 0. It is copied freely rather than moved, compares with `==`, and cannot be
dereferenced. A model of the library mints handles, `(T *)(uintptr_t)n`, and keeps what each
stands for itself.
-/
class CHandle (P : Type) where
  id : P → uintptr_t
  ofId : uintptr_t → P

/-- A handle is true when it is not `NULL`. -/
instance [CHandle P] : CCond P := ⟨(CHandle.id · != 0)⟩
/-- `(uintptr_t)h`: the handle's identity. -/
instance [CHandle P] : CCast P uintptr_t := ⟨CHandle.id⟩
/-- `(T *)n`: the handle whose identity is `n`. -/
instance [CHandle P] : CCast uintptr_t P := ⟨CHandle.ofId⟩

@[simp] theorem CCond.isTrue_option [Inhabited α] (p : Option α) : CCond.isTrue p = p.isSome := rfl

/-- An array subscript. Negative signed indices clamp to 0. -/
class CIndex (α : Type) where
  toNat : α → Nat

instance : CIndex Nat := ⟨id⟩

/-- A type that can be stored in a bit field. `ofBits w` reads a `w`-bit value, sign-extending
signed types. -/
class CBitField (α : Type) where
  toBits : α → UInt64
  ofBits : (width : UInt64) → UInt64 → α

/-- The low `width` bits set, for `width` up to 64. Shifts take their count modulo 64, so neither
`1 <<< 64` nor `~~~0 >>> 64` would work for the edge cases. -/
@[inline] def lowBits (width : UInt64) : UInt64 :=
  if width = 0 then 0 else ~~~0 >>> (64 - width)

/-- The `width`-bit field at bit `offset` of `raw`. -/
@[inline] def getBits (raw offset width : UInt64) : UInt64 :=
  (raw >>> offset) &&& lowBits width

/-- `raw` with the `width`-bit field at bit `offset` replaced by the low bits of `v`. -/
@[inline] def setBits (raw offset width v : UInt64) : UInt64 :=
  let mask := lowBits width
  (raw &&& ~~~(mask <<< offset)) ||| ((v &&& mask) <<< offset)

/-- `x` sign-extended from its low `width` bits. -/
@[inline] def signExtend (width x : UInt64) : UInt64 :=
  ((x <<< (64 - width)).toInt64 >>> (64 - width).toInt64).toUInt64

/-! Members of structs larger than 8 bytes, which are stored as bytes. Bit `k` of the struct is
bit `k % 8` of byte `k / 8`, the same order a little-endian integer has in memory, so a member
reads the same however large its struct is. A field is at most 64 bits wide, so it spans at most 9
bytes: the recursions below take at most 9 steps, a byte's worth of the field each. -/

/-- Byte `i` of `bytes`, or 0 past the end. -/
@[inline] def byteAt (bytes : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bytes.size then bytes[i] else 0

/-- The `width`-bit field (at most 64) at bit `offset` of `bytes`. -/
def getByteBits (bytes : ByteArray) (offset width : Nat) : UInt64 :=
  if _h : width = 0 then 0 else
    -- The field's bits in byte `offset / 8`: `m` of them, from bit `k`.
    let k := offset % 8
    let m := min (8 - k) width
    let piece := ((byteAt bytes (offset / 8)).toUInt64 >>> k.toUInt64) &&& lowBits m.toUInt64
    piece ||| (getByteBits bytes (offset + m) (width - m) <<< m.toUInt64)
termination_by width
decreasing_by omega

/-- `bytes` with the `width`-bit field at bit `offset` replaced by the low bits of `v`. -/
def setByteBits (bytes : ByteArray) (offset width : Nat) (v : UInt64) : ByteArray :=
  if _h : width = 0 then bytes else
    let k := offset % 8
    let m := min (8 - k) width
    let byte := setBits (byteAt bytes (offset / 8)).toUInt64 k.toUInt64 m.toUInt64 v
    setByteBits (bytes.set! (offset / 8) byte.toUInt8) (offset + m) (width - m) (v >>> m.toUInt64)
termination_by width
decreasing_by omega

/-- `n` zero bytes. -/
def zeroBytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- The first `n` bytes of `bytes`, padded with zeros. -/
def resizeBytes (bytes : ByteArray) (n : Nat) : ByteArray :=
  (bytes ++ ⟨Array.replicate (n - bytes.size) 0⟩).extract 0 n

/-- `bytes` with each byte masked by the corresponding byte of `mask`. -/
def andBytes (bytes : ByteArray) (mask : Array UInt8) : ByteArray := Id.run do
  let mut bytes := bytes
  for h : i in [0:mask.size] do
    bytes := bytes.set! i (bytes[i]! &&& mask[i])
  return bytes

/-- The low `n` bytes of `x`, least significant first: its representation in memory on a
little-endian target. -/
def littleEndianBytes (x : UInt64) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => (x >>> (8 * i).toUInt64).toUInt8

/-! The C side of structs with C's layout: `cHeader` and `cTest` assemble each struct's
`cDecl` and `cCheck` into a header and a test program. -/

/-- `bytes` as the elements of a C array initializer. -/
def cByteList (bytes : List UInt8) : String :=
  ", ".intercalate (bytes.map fun b => toString b.toNat)

def cHeader (decls : List String) : String :=
  "// Generated by CStyle from Lean struct declarations. Do not edit.
#pragma once

#include <stdbool.h>
#include <stdint.h>
#include <string.h>

#include <lean/lean.h>

// The layouts are those of the System V ABI on little-endian targets, which Clang and GCC use on
// Linux and macOS for x86-64 and ARM64.
#if defined(_WIN32) || !defined(__BYTE_ORDER__) || __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error \"CStyle structs have the System V layout of little-endian targets\"
#endif
" ++ String.join (decls.map ("\n" ++ ·))

def cTest (header : String) (checks : List String) : String :=
  s!"// Generated by CStyle: checks that the C compiler lays out each struct as Lean does.
#include <stdio.h>

#include \"{header}\"

int main(void) \{
  int failures = 0;
{String.join checks}  return failures != 0;
}
"

instance : CBitField Bool := ⟨fun b => if b then 1 else 0, fun _ x => x != 0⟩

/-- C's `T a[N] = {...}`: the listed elements, then zeros up to `N`. Inlined, so that a constant
table is computed by its own module, where the compiler can run it to emit the table as data. -/
@[inline] def arrayInit [Inhabited α] (n : Nat) (xs : Array α) : Array α :=
  (xs ++ Array.replicate (n - xs.size) default).extract 0 n

instance : CCond UInt8 := ⟨(· != 0)⟩
instance : CCond UInt16 := ⟨(· != 0)⟩
instance : CCond UInt32 := ⟨(· != 0)⟩
instance : CCond UInt64 := ⟨(· != 0)⟩
instance : CCond USize := ⟨(· != 0)⟩
instance : CCond Int8 := ⟨(· != 0)⟩
instance : CCond Int16 := ⟨(· != 0)⟩
instance : CCond Int32 := ⟨(· != 0)⟩
instance : CCond Int64 := ⟨(· != 0)⟩
instance : CCond ISize := ⟨(· != 0)⟩
instance : CIndex UInt8 := ⟨(·.toNat)⟩
instance : CIndex UInt16 := ⟨(·.toNat)⟩
instance : CIndex UInt32 := ⟨(·.toNat)⟩
instance : CIndex UInt64 := ⟨(·.toNat)⟩
instance : CIndex USize := ⟨(·.toNat)⟩
instance : CIndex Int8 := ⟨(·.toInt.toNat)⟩
instance : CIndex Int16 := ⟨(·.toInt.toNat)⟩
instance : CIndex Int32 := ⟨(·.toInt.toNat)⟩
instance : CIndex Int64 := ⟨(·.toInt.toNat)⟩
instance : CIndex ISize := ⟨(·.toInt.toNat)⟩

-- Proofs see an index as the type's own `toNat`, as the lemmas about it are stated.
@[simp] theorem CIndex.toNat_nat (x : Nat) : CIndex.toNat x = x := rfl
@[simp] theorem CIndex.toNat_uint8 (x : UInt8) : CIndex.toNat x = x.toNat := rfl
@[simp] theorem CIndex.toNat_uint16 (x : UInt16) : CIndex.toNat x = x.toNat := rfl
@[simp] theorem CIndex.toNat_uint32 (x : UInt32) : CIndex.toNat x = x.toNat := rfl
@[simp] theorem CIndex.toNat_uint64 (x : UInt64) : CIndex.toNat x = x.toNat := rfl
@[simp] theorem CIndex.toNat_usize (x : USize) : CIndex.toNat x = x.toNat := rfl
@[simp] theorem CIndex.toNat_int8 (x : Int8) : CIndex.toNat x = x.toInt.toNat := rfl
@[simp] theorem CIndex.toNat_int16 (x : Int16) : CIndex.toNat x = x.toInt.toNat := rfl
@[simp] theorem CIndex.toNat_int32 (x : Int32) : CIndex.toNat x = x.toInt.toNat := rfl
@[simp] theorem CIndex.toNat_int64 (x : Int64) : CIndex.toNat x = x.toInt.toNat := rfl
@[simp] theorem CIndex.toNat_isize (x : ISize) : CIndex.toNat x = x.toInt.toNat := rfl

instance : CBitField UInt8 := ⟨(·.toUInt64), fun _ x => x.toUInt8⟩
instance : CBitField UInt16 := ⟨(·.toUInt64), fun _ x => x.toUInt16⟩
instance : CBitField UInt32 := ⟨(·.toUInt64), fun _ x => x.toUInt32⟩
instance : CBitField UInt64 := ⟨id, fun _ x => x⟩
instance : CBitField Int8 := ⟨(·.toUInt8.toUInt64), fun w x => (signExtend w x).toInt64.toInt8⟩
instance : CBitField Int16 := ⟨(·.toUInt16.toUInt64), fun w x => (signExtend w x).toInt64.toInt16⟩
instance : CBitField Int32 := ⟨(·.toUInt32.toUInt64), fun w x => (signExtend w x).toInt64.toInt32⟩
instance : CBitField Int64 := ⟨(·.toUInt64), fun w x => (signExtend w x).toInt64⟩

instance : CCast UInt8 UInt16 := ⟨fun x => x.toUInt16⟩
instance : CCast UInt8 UInt32 := ⟨fun x => x.toUInt32⟩
instance : CCast UInt8 UInt64 := ⟨fun x => x.toUInt64⟩
instance : CCast UInt8 USize := ⟨fun x => x.toUSize⟩
instance : CCast UInt8 Int8 := ⟨fun x => x.toInt8⟩
instance : CCast UInt8 Int16 := ⟨fun x => x.toUInt16.toInt16⟩
instance : CCast UInt8 Int32 := ⟨fun x => x.toUInt32.toInt32⟩
instance : CCast UInt8 Int64 := ⟨fun x => x.toUInt64.toInt64⟩
instance : CCast UInt8 ISize := ⟨fun x => x.toUSize.toISize⟩
instance : CCast UInt16 UInt8 := ⟨fun x => x.toUInt8⟩
instance : CCast UInt16 UInt32 := ⟨fun x => x.toUInt32⟩
instance : CCast UInt16 UInt64 := ⟨fun x => x.toUInt64⟩
instance : CCast UInt16 USize := ⟨fun x => x.toUSize⟩
instance : CCast UInt16 Int8 := ⟨fun x => x.toUInt8.toInt8⟩
instance : CCast UInt16 Int16 := ⟨fun x => x.toInt16⟩
instance : CCast UInt16 Int32 := ⟨fun x => x.toUInt32.toInt32⟩
instance : CCast UInt16 Int64 := ⟨fun x => x.toUInt64.toInt64⟩
instance : CCast UInt16 ISize := ⟨fun x => x.toUSize.toISize⟩
instance : CCast UInt32 UInt8 := ⟨fun x => x.toUInt8⟩
instance : CCast UInt32 UInt16 := ⟨fun x => x.toUInt16⟩
instance : CCast UInt32 UInt64 := ⟨fun x => x.toUInt64⟩
instance : CCast UInt32 USize := ⟨fun x => x.toUSize⟩
instance : CCast UInt32 Int8 := ⟨fun x => x.toUInt8.toInt8⟩
instance : CCast UInt32 Int16 := ⟨fun x => x.toUInt16.toInt16⟩
instance : CCast UInt32 Int32 := ⟨fun x => x.toInt32⟩
instance : CCast UInt32 Int64 := ⟨fun x => x.toUInt64.toInt64⟩
instance : CCast UInt32 ISize := ⟨fun x => x.toUSize.toISize⟩
instance : CCast UInt64 UInt8 := ⟨fun x => x.toUInt8⟩
instance : CCast UInt64 UInt16 := ⟨fun x => x.toUInt16⟩
instance : CCast UInt64 UInt32 := ⟨fun x => x.toUInt32⟩
instance : CCast UInt64 USize := ⟨fun x => x.toUSize⟩
instance : CCast UInt64 Int8 := ⟨fun x => x.toUInt8.toInt8⟩
instance : CCast UInt64 Int16 := ⟨fun x => x.toUInt16.toInt16⟩
instance : CCast UInt64 Int32 := ⟨fun x => x.toUInt32.toInt32⟩
instance : CCast UInt64 Int64 := ⟨fun x => x.toInt64⟩
instance : CCast UInt64 ISize := ⟨fun x => x.toUSize.toISize⟩
instance : CCast USize UInt8 := ⟨fun x => x.toUInt8⟩
instance : CCast USize UInt16 := ⟨fun x => x.toUInt16⟩
instance : CCast USize UInt32 := ⟨fun x => x.toUInt32⟩
instance : CCast USize UInt64 := ⟨fun x => x.toUInt64⟩
instance : CCast USize Int8 := ⟨fun x => x.toUInt8.toInt8⟩
instance : CCast USize Int16 := ⟨fun x => x.toUInt16.toInt16⟩
instance : CCast USize Int32 := ⟨fun x => x.toUInt32.toInt32⟩
instance : CCast USize Int64 := ⟨fun x => x.toUInt64.toInt64⟩
instance : CCast USize ISize := ⟨fun x => x.toISize⟩
instance : CCast Int8 UInt8 := ⟨fun x => x.toUInt8⟩
instance : CCast Int8 UInt16 := ⟨fun x => x.toInt16.toUInt16⟩
instance : CCast Int8 UInt32 := ⟨fun x => x.toInt32.toUInt32⟩
instance : CCast Int8 UInt64 := ⟨fun x => x.toInt64.toUInt64⟩
instance : CCast Int8 USize := ⟨fun x => x.toISize.toUSize⟩
instance : CCast Int8 Int16 := ⟨fun x => x.toInt16⟩
instance : CCast Int8 Int32 := ⟨fun x => x.toInt32⟩
instance : CCast Int8 Int64 := ⟨fun x => x.toInt64⟩
instance : CCast Int8 ISize := ⟨fun x => x.toISize⟩
instance : CCast Int16 UInt8 := ⟨fun x => x.toInt8.toUInt8⟩
instance : CCast Int16 UInt16 := ⟨fun x => x.toUInt16⟩
instance : CCast Int16 UInt32 := ⟨fun x => x.toInt32.toUInt32⟩
instance : CCast Int16 UInt64 := ⟨fun x => x.toInt64.toUInt64⟩
instance : CCast Int16 USize := ⟨fun x => x.toISize.toUSize⟩
instance : CCast Int16 Int8 := ⟨fun x => x.toInt8⟩
instance : CCast Int16 Int32 := ⟨fun x => x.toInt32⟩
instance : CCast Int16 Int64 := ⟨fun x => x.toInt64⟩
instance : CCast Int16 ISize := ⟨fun x => x.toISize⟩
instance : CCast Int32 UInt8 := ⟨fun x => x.toInt8.toUInt8⟩
instance : CCast Int32 UInt16 := ⟨fun x => x.toInt16.toUInt16⟩
instance : CCast Int32 UInt32 := ⟨fun x => x.toUInt32⟩
instance : CCast Int32 UInt64 := ⟨fun x => x.toInt64.toUInt64⟩
instance : CCast Int32 USize := ⟨fun x => x.toISize.toUSize⟩
instance : CCast Int32 Int8 := ⟨fun x => x.toInt8⟩
instance : CCast Int32 Int16 := ⟨fun x => x.toInt16⟩
instance : CCast Int32 Int64 := ⟨fun x => x.toInt64⟩
instance : CCast Int32 ISize := ⟨fun x => x.toISize⟩
instance : CCast Int64 UInt8 := ⟨fun x => x.toInt8.toUInt8⟩
instance : CCast Int64 UInt16 := ⟨fun x => x.toInt16.toUInt16⟩
instance : CCast Int64 UInt32 := ⟨fun x => x.toInt32.toUInt32⟩
instance : CCast Int64 UInt64 := ⟨fun x => x.toUInt64⟩
instance : CCast Int64 USize := ⟨fun x => x.toISize.toUSize⟩
instance : CCast Int64 Int8 := ⟨fun x => x.toInt8⟩
instance : CCast Int64 Int16 := ⟨fun x => x.toInt16⟩
instance : CCast Int64 Int32 := ⟨fun x => x.toInt32⟩
instance : CCast Int64 ISize := ⟨fun x => x.toISize⟩
instance : CCast ISize UInt8 := ⟨fun x => x.toInt8.toUInt8⟩
instance : CCast ISize UInt16 := ⟨fun x => x.toInt16.toUInt16⟩
instance : CCast ISize UInt32 := ⟨fun x => x.toInt32.toUInt32⟩
instance : CCast ISize UInt64 := ⟨fun x => x.toInt64.toUInt64⟩
instance : CCast ISize USize := ⟨fun x => x.toUSize⟩
instance : CCast ISize Int8 := ⟨fun x => x.toInt8⟩
instance : CCast ISize Int16 := ⟨fun x => x.toInt16⟩
instance : CCast ISize Int32 := ⟨fun x => x.toInt32⟩
instance : CCast ISize Int64 := ⟨fun x => x.toInt64⟩
instance : CCast UInt8 Float := ⟨fun x => x.toFloat⟩
instance : CCast Float UInt8 := ⟨fun x => x.toUInt8⟩
instance : CCast UInt8 Float32 := ⟨fun x => x.toFloat32⟩
instance : CCast Float32 UInt8 := ⟨fun x => x.toUInt8⟩
instance : CCast UInt16 Float := ⟨fun x => x.toFloat⟩
instance : CCast Float UInt16 := ⟨fun x => x.toUInt16⟩
instance : CCast UInt16 Float32 := ⟨fun x => x.toFloat32⟩
instance : CCast Float32 UInt16 := ⟨fun x => x.toUInt16⟩
instance : CCast UInt32 Float := ⟨fun x => x.toFloat⟩
instance : CCast Float UInt32 := ⟨fun x => x.toUInt32⟩
instance : CCast UInt32 Float32 := ⟨fun x => x.toFloat32⟩
instance : CCast Float32 UInt32 := ⟨fun x => x.toUInt32⟩
instance : CCast UInt64 Float := ⟨fun x => x.toFloat⟩
instance : CCast Float UInt64 := ⟨fun x => x.toUInt64⟩
instance : CCast UInt64 Float32 := ⟨fun x => x.toFloat32⟩
instance : CCast Float32 UInt64 := ⟨fun x => x.toUInt64⟩
instance : CCast USize Float := ⟨fun x => x.toFloat⟩
instance : CCast Float USize := ⟨fun x => x.toUSize⟩
instance : CCast USize Float32 := ⟨fun x => x.toFloat32⟩
instance : CCast Float32 USize := ⟨fun x => x.toUSize⟩
instance : CCast Int8 Float := ⟨fun x => x.toFloat⟩
instance : CCast Float Int8 := ⟨fun x => x.toInt8⟩
instance : CCast Int8 Float32 := ⟨fun x => x.toFloat32⟩
instance : CCast Float32 Int8 := ⟨fun x => x.toInt8⟩
instance : CCast Int16 Float := ⟨fun x => x.toFloat⟩
instance : CCast Float Int16 := ⟨fun x => x.toInt16⟩
instance : CCast Int16 Float32 := ⟨fun x => x.toFloat32⟩
instance : CCast Float32 Int16 := ⟨fun x => x.toInt16⟩
instance : CCast Int32 Float := ⟨fun x => x.toFloat⟩
instance : CCast Float Int32 := ⟨fun x => x.toInt32⟩
instance : CCast Int32 Float32 := ⟨fun x => x.toFloat32⟩
instance : CCast Float32 Int32 := ⟨fun x => x.toInt32⟩
instance : CCast Int64 Float := ⟨fun x => x.toFloat⟩
instance : CCast Float Int64 := ⟨fun x => x.toInt64⟩
instance : CCast Int64 Float32 := ⟨fun x => x.toFloat32⟩
instance : CCast Float32 Int64 := ⟨fun x => x.toInt64⟩
instance : CCast ISize Float := ⟨fun x => x.toFloat⟩
instance : CCast Float ISize := ⟨fun x => x.toISize⟩
instance : CCast ISize Float32 := ⟨fun x => x.toFloat32⟩
instance : CCast Float32 ISize := ⟨fun x => x.toISize⟩
instance : CCast Float Float32 := ⟨fun x => x.toFloat32⟩
instance : CCast Float32 Float := ⟨fun x => x.toFloat⟩
instance : CCast Bool UInt8 := ⟨fun b => if b then 1 else 0⟩
instance : CCast UInt8 Bool := ⟨fun x => x != 0⟩
instance : CCast Bool UInt16 := ⟨fun b => if b then 1 else 0⟩
instance : CCast UInt16 Bool := ⟨fun x => x != 0⟩
instance : CCast Bool UInt32 := ⟨fun b => if b then 1 else 0⟩
instance : CCast UInt32 Bool := ⟨fun x => x != 0⟩
instance : CCast Bool UInt64 := ⟨fun b => if b then 1 else 0⟩
instance : CCast UInt64 Bool := ⟨fun x => x != 0⟩
instance : CCast Bool USize := ⟨fun b => if b then 1 else 0⟩
instance : CCast USize Bool := ⟨fun x => x != 0⟩
instance : CCast Bool Int8 := ⟨fun b => if b then 1 else 0⟩
instance : CCast Int8 Bool := ⟨fun x => x != 0⟩
instance : CCast Bool Int16 := ⟨fun b => if b then 1 else 0⟩
instance : CCast Int16 Bool := ⟨fun x => x != 0⟩
instance : CCast Bool Int32 := ⟨fun b => if b then 1 else 0⟩
instance : CCast Int32 Bool := ⟨fun x => x != 0⟩
instance : CCast Bool Int64 := ⟨fun b => if b then 1 else 0⟩
instance : CCast Int64 Bool := ⟨fun x => x != 0⟩
instance : CCast Bool ISize := ⟨fun b => if b then 1 else 0⟩
instance : CCast ISize Bool := ⟨fun x => x != 0⟩


instance : CBitField USize := ⟨(·.toUInt64), fun _ x => x.toUSize⟩
instance : CBitField ISize := ⟨(·.toInt64.toUInt64), fun _ x => x.toInt64.toISize⟩
instance : CBitField Float := ⟨Float.toBits, fun _ x => Float.ofBits x⟩
instance : CBitField Float32 := ⟨(·.toBits.toUInt64), fun _ x => Float32.ofBits x.toUInt32⟩

/-! ## Storage of structs with C's layout

A struct of up to 8 bytes is stored in a `uint8_t`..`uint64_t` holding its bytes in little-endian
order, a larger one in a `ByteArray`. Either way bit `k` of the struct is bit `k % 8` of its byte
`k / 8`, and members are read and written at bit offsets. -/

/-- Where a struct with C's layout keeps its bytes. -/
class CStorage (σ : Type) where
  /-- The `width`-bit field (at most 64) at bit `offset`. -/
  readBits : σ → (offset width : Nat) → UInt64
  /-- Replaces the `width`-bit field at bit `offset` by the low bits of `v`. -/
  writeBits : σ → (offset width : Nat) → (v : UInt64) → σ

instance : CStorage UInt8 :=
  { readBits := fun st o w => getBits st.toUInt64 o.toUInt64 w.toUInt64,
    writeBits := fun st o w v => (setBits st.toUInt64 o.toUInt64 w.toUInt64 v).toUInt8 }
instance : CStorage UInt16 :=
  { readBits := fun st o w => getBits st.toUInt64 o.toUInt64 w.toUInt64,
    writeBits := fun st o w v => (setBits st.toUInt64 o.toUInt64 w.toUInt64 v).toUInt16 }
instance : CStorage UInt32 :=
  { readBits := fun st o w => getBits st.toUInt64 o.toUInt64 w.toUInt64,
    writeBits := fun st o w v => (setBits st.toUInt64 o.toUInt64 w.toUInt64 v).toUInt32 }
instance : CStorage UInt64 :=
  { readBits := fun st o w => getBits st o.toUInt64 w.toUInt64,
    writeBits := fun st o w v => setBits st o.toUInt64 w.toUInt64 v }
instance : CStorage ByteArray :=
  { readBits := getByteBits,
    writeBits := setByteBits }


/-- A type that can be a member of a struct with C's layout, `bits` wide. -/
class CValue (α : Type) where
  bits : Nat
  read {σ : Type} [CStorage σ] : σ → (offset : Nat) → α
  write {σ : Type} [CStorage σ] : σ → (offset : Nat) → α → σ

/-- `sizeof(T)`. -/
abbrev sizeOf (α : Type) [CValue α] : Nat := CValue.bits α / 8

/-- A member stored as `width` bits (between 1 and 64), encoded by `enc` and decoded by `dec`:
scalars, bit fields and structs of up to 8 bytes. -/
@[instance_reducible, inline] def bitsValue (width : Nat) (enc : α → UInt64) (dec : UInt64 → α) :
    CValue α :=
  { bits := width,
    read := fun st o => dec (CStorage.readBits st o width),
    write := fun st o v => CStorage.writeBits st o width (enc v) }

/-- A scalar member, or a bit field, `width` bits wide. -/
@[instance_reducible, inline] def scalarValue [CBitField α] (width : Nat) : CValue α :=
  bitsValue width CBitField.toBits (CBitField.ofBits width.toUInt64)

instance : CValue Bool := scalarValue 8
instance : CValue UInt8 := scalarValue 8
instance : CValue UInt16 := scalarValue 16
instance : CValue UInt32 := scalarValue 32
instance : CValue UInt64 := scalarValue 64
instance : CValue Int8 := scalarValue 8
instance : CValue Int16 := scalarValue 16
instance : CValue Int32 := scalarValue 32
instance : CValue Int64 := scalarValue 64
instance : CValue USize := scalarValue 64
instance : CValue ISize := scalarValue 64
instance : CValue Float := scalarValue 64
instance : CValue Float32 := scalarValue 32

/-- A member stored as `c` but seen through `to` and `of`, e.g. a struct as its bytes. -/
@[instance_reducible, inline] def mapValue (c : CValue β) (to : α → β) (of : β → α) : CValue α :=
  { bits := c.bits,
    read := fun st o => of (c.read st o),
    write := fun st o v => c.write st o (to v) }

/-- An array member of `n` elements, each stored as `c`; written padded with zeros. -/
@[instance_reducible, inline] def arrayValue [Inhabited α] (c : CValue α) (n : Nat) :
    CValue (Array α) :=
  { bits := n * c.bits,
    read := fun st o => Array.ofFn (n := n) fun i => c.read st (o + i.val * c.bits),
    write := fun st o xs =>
      (List.range n).foldl (fun st i => c.write st (o + i * c.bits) (xs[i]?.getD default)) st }

/-! What the compiler sees for `arrayValue`. Its element offsets are not constants, so in storage of
words each element's access is a chain over all the words; inlined, every array member's accessors
and every struct conversion would compile a copy of it. These are compiled once per element type
and storage type instead (specialized on the instances, not inlined). -/

/-- `arrayValue`'s read. -/
@[noinline] def arrayRead [Inhabited α] (c : CValue α) (n : Nat) {σ : Type} [CStorage σ]
    (st : σ) (o : Nat) : Array α :=
  Array.ofFn (n := n) fun i => c.read st (o + i.val * c.bits)

/-- Writes elements `i` to `n - 1` of `xs` at offset `o`, the rest of `arrayValue`'s write. -/
def arrayWriteFrom [Inhabited α] (c : CValue α) (n : Nat) {σ : Type} [CStorage σ] (o : Nat)
    (xs : Array α) (i : Nat) (st : σ) : σ :=
  if i < n then arrayWriteFrom c n o xs (i + 1) (c.write st (o + i * c.bits) (xs[i]?.getD default))
  else st
termination_by n - i

/-- `arrayValue`'s write. -/
@[noinline] def arrayWrite [Inhabited α] (c : CValue α) (n : Nat) {σ : Type} [CStorage σ]
    (st : σ) (o : Nat) (xs : Array α) : σ :=
  arrayWriteFrom c n o xs 0 st

/-- `arrayValue` as compiled: its read and write through `arrayRead` and `arrayWrite`. -/
@[instance_reducible, inline] def arrayValueCompiled [Inhabited α] (c : CValue α) (n : Nat) :
    CValue (Array α) :=
  { bits := n * c.bits,
    read := fun st o => arrayRead c n st o,
    write := fun st o xs => arrayWrite c n st o xs }

theorem arrayWriteFrom_eq [Inhabited α] (c : CValue α) (n : Nat) {σ : Type} [CStorage σ] (o : Nat)
    (xs : Array α) (i : Nat) (st : σ) :
    arrayWriteFrom c n o xs i st = (List.range' i (n - i)).foldl
      (fun st i => c.write st (o + i * c.bits) (xs[i]?.getD default)) st := by
  generalize hk : n - i = k
  induction k generalizing i st with
  | zero =>
    rw [arrayWriteFrom]
    simp only [show ¬ i < n by omega, ↓reduceIte]
    rfl
  | succ k ih =>
    rw [arrayWriteFrom]
    simp only [show i < n by omega, ↓reduceIte]
    rw [ih (i + 1) _ (by omega), List.range'_succ, List.foldl_cons]

@[csimp] theorem arrayValue_eq_arrayValueCompiled : @arrayValue = @arrayValueCompiled := by
  funext α _ c n
  simp only [arrayValue, arrayValueCompiled, arrayRead, arrayWrite, arrayWriteFrom_eq,
    List.range_eq_range', Nat.sub_zero]

/-- The bit offset of element `i` within an array of `b`-bit elements: where C's `s.xs[i]` reads.
A definition rather than `i * b` so that `simp` does not fold a literal subscript's offset into a
number, which the element lemmas, stated at `elemOffset i b`, could not match. -/
@[inline] def elemOffset (i b : Nat) : Nat := i * b

/-- `x`, a read through a union along the member path `path`, as `"rect_w"` for C's `u.rect.w`.
A union's members overlap, so the same read at the same offset is also another member's, such as
`u.circle.r`: naming the path lets the path's lemma, stated at it, say which member the read is. -/
@[inline] def throughUnion (_path : String) (x : α) : α := x

/-- Sets the `width` bits at bit `offset`, for checking a member's position against C's. -/
def fillOnes [CStorage σ] (st : σ) (offset width : Nat) : σ :=
  (List.range ((width + 63) / 64)).foldl (init := st) fun st i =>
    let w := min 64 (width - 64 * i)
    CStorage.writeBits st (offset + 64 * i) w (lowBits w.toUInt64)

/-- The part of a struct's C test that sets each member's bits, and then all of them, in C and
compares the bytes with Lean's `fillOnes` on zero storage. `members` are each member's name, the C
statements that set its bits, and its bit offset and width. One generic function keeps the code
generated per struct small. `nospecialize`: specializing it for each struct's storage cost more
than the rest of the definition. -/
@[nospecialize] def cCheckStruct [CStorage σ] (cType : String) (zero : σ) (bytesOf : σ → List UInt8)
    (members : List (String × String × Nat × Nat)) : String :=
  let block (what assign : String) (st : σ) : String :=
    s!"  \{
    {cType} s;
    memset(&s, 0, sizeof s);
{assign}    static const unsigned char expected[] = \{" ++ cByteList (bytesOf st) ++ s!"};
    if (memcmp(&s, expected, sizeof s) != 0) \{
      fprintf(stderr, \"{cType}: {what} differs from Lean's layout\\n\");
      failures++;
    }
  }
"
  let each := members.map fun (name, assign, o, w) =>
    block s!"member {name}" assign (fillOnes zero o w)
  let all := members.foldl (init := zero) fun st (_, _, o, w) => fillOnes st o w
  String.join (each ++ [block "all members" (String.join (members.map (·.2.1))) all])

end CStyle

end
