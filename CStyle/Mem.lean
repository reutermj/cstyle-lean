module

public import CStyle.Runtime

/-!
Memory for `heap` functions: real pointers, `malloc` and pointer arithmetic.

Memory is one `ByteArray`. A pointer `Ptr n` is a byte address into it, where `n` names the type
pointed to; naming rather than giving the type lets a struct point to itself. `Pointee n α` says
which type the name `n` is, and each struct, typedef and scalar type declares one. Values are read
and written with their `CValue`, so the storage laws of CStyle.Laws apply to memory too (CStyle.MemLaws).

Address 0 is `NULL`; the first 8 bytes are never allocated. Each block starts with an 8-byte header
holding its size; `free` puts the block on a free list, merged with free neighbours, and `malloc`
reuses the first free block that fits before growing memory.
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
  /-- Freed blocks, as the address of the header and the size including it, by address. No two
  are adjacent. -/
  freeBlocks : List (Nat × Nat) := []
  /-- String literals copied into memory, and their addresses: a literal has static storage, so
  each is copied once. -/
  strings : List (String × Nat) := []

/-- Memory with nothing allocated. -/
def Mem.empty : Mem := { bytes := zeroBytes 8 }

instance : Inhabited Mem := ⟨Mem.empty⟩

/-- Runs a `heap` function on empty memory. -/
def Mem.run (f : StateM Mem α) : α := Id.run (f.run' Mem.empty)

/-- The value at bit address `b`. -/
@[inline] def Mem.read [CValue α] (m : Mem) (b : Nat) : α := CValue.read m.bytes b

/-- Memory with the value at bit address `b` replaced by `v`. Bytes past the end are not written. -/
@[inline] def Mem.write [CValue α] (m : Mem) (b : Nat) (v : α) : Mem :=
  { m with bytes := CValue.write m.bytes b v }

/-- `*p`. -/
@[inline] def Mem.load [Pointee n α] [CValue α] (m : Mem) (p : Ptr n) : α := m.read (8 * p.addr.toNat)

/-- `*p = v`. -/
@[inline] def Mem.store [Pointee n α] [CValue α] (m : Mem) (p : Ptr n) (v : α) : Mem :=
  m.write (8 * p.addr.toNat) v

/-- `bytes` with the `n` bytes from `start` zero. -/
def zeroRange (bytes : ByteArray) (start n : Nat) : ByteArray := Id.run do
  let mut bytes := bytes
  for i in [start:start + n] do
    bytes := bytes.set! i 0
  return bytes

/-- The first free block of at least `need` bytes: its address and size, and the free blocks
left. A block with room for another one after `need` bytes is split. -/
def takeFree (need : Nat) : List (Nat × Nat) → Option ((Nat × Nat) × List (Nat × Nat))
  | [] => none
  | (a, s) :: rest =>
    if need ≤ s then
      if need + 16 ≤ s then some ((a, need), (a + need, s - need) :: rest)
      else some ((a, s), rest)
    else (takeFree need rest).map fun (b, rest') => (b, (a, s) :: rest')

/-- Adds the block at `a` of `s` bytes to free blocks ordered by address, merging it with the
blocks it touches. -/
def insertFree (a s : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(a, s)]
  | (b, t) :: rest =>
    if a + s < b then (a, s) :: (b, t) :: rest
    else if a + s = b then (a, s + t) :: rest
    else if b + t = a then
      match rest with
      | (c, u) :: rest' => if a + s = c then (b, t + s + u) :: rest' else (b, t + s) :: rest
      | [] => [(b, t + s)]
    else (b, t) :: insertFree a s rest

/-- `malloc(size)`: `size` zero bytes, 8-byte aligned. -/
def Mem.alloc (size : Nat) : StateM Mem (Ptr n) := do
  let m ← get
  let need := 8 + (max size 1 + 7) / 8 * 8
  let (start, total, bytes, free) := match takeFree need m.freeBlocks with
    | some ((a, s), rest) => (a, s, zeroRange m.bytes (a + 8) (s - 8), rest)
    | none =>
      let a := (m.bytes.size + 7) / 8 * 8
      (a, need, resizeBytes m.bytes (a + need), m.freeBlocks)
  set { m with bytes := CValue.write bytes (8 * start) total.toUInt64, freeBlocks := free }
  return ⟨(start + 8).toUInt64⟩

/-- `free(p)`. `NULL`, and a pointer whose header is not that of an allocated block, are ignored. -/
def Mem.free (p : Ptr n) : StateM Mem Unit := do
  let m ← get
  let addr := p.addr.toNat
  if addr < 16 then return
  let start := addr - 8
  let total := (CValue.read m.bytes (8 * start) : UInt64).toNat
  let valid := total ≥ 16 && total % 8 == 0 && addr % 8 == 0 && start + total ≤ m.bytes.size &&
    m.freeBlocks.all (fun (b, t) => start + total ≤ b || b + t ≤ start) &&
    m.strings.all (·.2 != addr)
  if valid then set { m with freeBlocks := insertFree start total m.freeBlocks }

/-- A string literal as a pointer: its UTF-8 bytes and a zero, copied into memory on first use. -/
def Mem.cstr (s : String) : StateM Mem (Ptr n) := do
  if let some a := (← get).strings.lookup s then return ⟨a.toUInt64⟩
  let p : Ptr n ← Mem.alloc (s.utf8ByteSize + 1)
  let bytes := s.toUTF8
  modify fun m => { m with
    bytes := (List.range bytes.size).foldl (fun b i => b.set! (p.addr.toNat + i) bytes[i]!) m.bytes,
    strings := (s, p.addr.toNat) :: m.strings }
  return p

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
