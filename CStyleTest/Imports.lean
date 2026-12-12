module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle
meta import CStyleTest.Basics
meta import CStyleTest.Handles
meta import CStyleTest.ImportsA
meta import CStyleTest.ImportsB

/-! Modules that each declare pointer types can be imported together: the instances on `T.«*»`
are named after `T`, not after `«*»`, which every pointer type shares. -/

#guard !(default : a_node.«*»).isSome && !(default : b_node.«*»).isSome
#guard !(default : Scene.«*»).isSome && !(default : lease.«*»).isSome
#guard (default : a_core.«*») == ⟨0⟩ && (default : b_core.«*») == ⟨0⟩
#guard ((default : a_lease).core, (default : b_lease).core) == (⟨0⟩, ⟨0⟩)
