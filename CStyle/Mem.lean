module

public import CStyle.Runtime

/-!
Memory for `heap` functions: real pointers, `malloc` and pointer arithmetic.

Memory is one `ByteArray`. A pointer `Ptr n` is a byte address into it, where `n` names the type
pointed to; naming rather than giving the type lets a struct point to itself. `Pointee n α` says
which type the name `n` is, and each struct, typedef and scalar type declares one. Values are read
and written with their `CValue`, so the storage laws of CStyle.Laws apply to memory too (CStyle.MemLaws).

Address 0 is `NULL`; the first 8 bytes are never allocated. `free` does not reclaim memory.
-/

@[expose] public section

namespace CStyle

/-- A pointer to a value of the type named `n`: a byte address in `Mem`. -/
structure Ptr (n : Lean.Name) where
  addr : UInt64
  deriving DecidableEq, Inhabited, Repr

/-- The null pointer. -/
def NULL : Ptr n := ⟨0⟩

/-- The type named `n` is `α`. -/
class Pointee (n : Lean.Name) (α : outParam Type) where

instance : CValue (Ptr n) := bitsValue 64 (·.addr) (⟨·⟩)

/-- `sizeof(T)`. -/
abbrev sizeOf (α : Type) [CValue α] : Nat := CValue.bits α / 8

/-- Memory. -/
structure Mem where
  bytes : ByteArray

/-- Memory with nothing allocated. -/
def Mem.empty : Mem := ⟨zeroBytes 8⟩

instance : Inhabited Mem := ⟨Mem.empty⟩

/-- Runs a `heap` function on empty memory. -/
def Mem.run (f : StateM Mem α) : α := Id.run (f.run' Mem.empty)

/-- The value at bit address `b`. -/
@[inline] def Mem.read [CValue α] (m : Mem) (b : Nat) : α := CValue.read m.bytes b

/-- Memory with the value at bit address `b` replaced by `v`. Bytes past the end are not written. -/
@[inline] def Mem.write [CValue α] (m : Mem) (b : Nat) (v : α) : Mem := ⟨CValue.write m.bytes b v⟩

/-- `*p`. -/
@[inline] def Mem.load [Pointee n α] [CValue α] (m : Mem) (p : Ptr n) : α := m.read (8 * p.addr.toNat)

/-- `*p = v`. -/
@[inline] def Mem.store [Pointee n α] [CValue α] (m : Mem) (p : Ptr n) (v : α) : Mem :=
  m.write (8 * p.addr.toNat) v

/-- `malloc(size)`: `size` zero bytes, 8-byte aligned. -/
def Mem.alloc (size : Nat) : StateM Mem (Ptr n) := do
  let m ← get
  let addr := (m.bytes.size + 7) / 8 * 8
  set (Mem.mk (resizeBytes m.bytes (addr + max size 1)))
  return ⟨addr.toUInt64⟩

/-- `p + i`: the `i`th value of its type after `p`. -/
@[inline] def Ptr.add [Pointee n α] [CValue α] (p : Ptr n) (i : Int) : Ptr n :=
  ⟨(Int.toNat (p.addr.toNat + i * sizeOf α)).toUInt64⟩

instance : CCond (Ptr n) := ⟨(·.addr != 0)⟩

/-- `p + i`. -/
instance [Pointee n α] [CValue α] [CIndex β] : HAdd (Ptr n) β (Ptr n) :=
  ⟨fun p i => p.add (CIndex.toNat i)⟩

instance : Pointee ``Bool Bool := ⟨⟩
instance : Pointee ``uint8_t UInt8 := ⟨⟩
instance : Pointee ``uint16_t UInt16 := ⟨⟩
instance : Pointee ``uint32_t UInt32 := ⟨⟩
instance : Pointee ``uint64_t UInt64 := ⟨⟩
instance : Pointee ``int8_t Int8 := ⟨⟩
instance : Pointee ``int16_t Int16 := ⟨⟩
instance : Pointee ``int32_t Int32 := ⟨⟩
instance : Pointee ``int64_t Int64 := ⟨⟩
instance : Pointee ``size_t USize := ⟨⟩
instance : Pointee ``ssize_t ISize := ⟨⟩
instance : Pointee ``float Float32 := ⟨⟩
instance : Pointee ``double Float := ⟨⟩

end CStyle

end
