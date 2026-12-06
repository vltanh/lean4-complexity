module

public import Complexity.CyclicOrdering.Statement
public import Complexity.CyclicOrdering.GalilMegiddo.NPComplete

/-!
# The statement and the library agree

The definitions of `Complexity.CyclicOrdering.Statement`, which use only Mathlib and CSLib, are
those of the library: polynomial time, NP and NP-hardness of the CSLib frontier library, and the
problem `CyclicOrdering.problem`.
-/

@[expose] public section

namespace CyclicOrderingChallenge

open Cslib Turing.MultiTapeTM

theorem polyTime_iff {α β : Type} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} :
    PolyTime f encIn encOut ↔ ComputableInPolyTime f encIn encOut :=
  ⟨fun h => ⟨h⟩, fun h => h.exists_bounds⟩

theorem np_eq {α : Type} (enc : α ↪ List Bool) : NP enc = Cslib.Complexity.NP enc := by
  ext A
  simp only [NP, Cslib.Complexity.NP, Cslib.Complexity.IsVerifier, Set.mem_ofPred_eq, polyTime_iff]
  rfl

theorem npHard_iff {β : Type} (encB : β ↪ List Bool) (B : Set β) :
    NPHard encB B ↔ Cslib.Complexity.NPHard encB B := by
  simp only [NPHard, Cslib.Complexity.NPHard, Cslib.Complexity.PolyTimeHard,
    Cslib.Complexity.HardUnder, np_eq, PolyTimeReducible, Cslib.Complexity.PolyTimeReducible,
    polyTime_iff]

theorem cyclicOrdering_eq : CyclicOrdering = _root_.CyclicOrdering.problem := rfl

theorem encInstance_eq : encInstance = _root_.CyclicOrdering.encInstance := rfl

end CyclicOrderingChallenge
