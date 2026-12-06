module

public import Complexity.CyclicOrdering.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cyclic Ordering: orderings by positions

A linear ordering of a set `α` is given here by positions `f : α → ℕ`, injective. Positions `f`
satisfy the triple `(a, b, c)` (`CyclicBy f t`) when `f a < f b < f c`, `f b < f c < f a` or
`f c < f a < f b`, and a list of triples is consistent (`SatisfiableOn`) when injective positions
satisfy all of them.

## Main results

* `CyclicOrdering.isCyclic_rotate`: rotating a linear ordering, which moves its last element to the
  front, does not change the triples it satisfies. A cyclic ordering, in Galil and Megiddo's
  definition, is a class of linear orderings under rotation; a triple is derived from it when the
  linear orderings of the class satisfy it.
* `CyclicOrdering.satisfiable_iff_satisfiableOn`: an instance on `Fin n` is satisfiable exactly
  when injective positions in `ℕ` satisfy its triples.
* `CyclicOrdering.CyclicBy.trans`, `CyclicOrdering.CyclicBy.not_reverse`: the rules of cyclic
  orderings that Galil and Megiddo's chains of implications use.
-/

@[expose] public section

namespace CyclicOrdering

open Finset Function

variable {α β : Type*}

/-- The positions `f` satisfy the triple `(a, b, c)`: `f a < f b < f c`, `f b < f c < f a` or
`f c < f a < f b`. -/
def CyclicBy (f : α → ℕ) (t : α × α × α) : Prop :=
  (f t.1 < f t.2.1 ∧ f t.2.1 < f t.2.2) ∨ (f t.2.1 < f t.2.2 ∧ f t.2.2 < f t.1) ∨
    (f t.2.2 < f t.1 ∧ f t.1 < f t.2.1)

instance (f : α → ℕ) (t : α × α × α) : Decidable (CyclicBy f t) := by
  unfold CyclicBy
  infer_instance

/-- Some injective positions satisfy every triple of `C`. -/
def SatisfiableOn (C : List (α × α × α)) : Prop :=
  ∃ f : α → ℕ, Injective f ∧ ∀ t ∈ C, CyclicBy f t

/-- The triple `t` with its elements mapped by `e`. -/
def mapTriple (e : α → β) (t : α × α × α) : β × β × β := (e t.1, e t.2.1, e t.2.2)

theorem isCyclic_iff_cyclicBy {n : ℕ} (π : Fin n ≃ Fin n) (t : Fin n × Fin n × Fin n) :
    IsCyclic π t ↔ CyclicBy (fun x => (π x : ℕ)) t :=
  Iff.rfl

theorem cyclicBy_mapTriple (f : β → ℕ) (e : α → β) (t : α × α × α) :
    CyclicBy f (mapTriple e t) ↔ CyclicBy (f ∘ e) t :=
  Iff.rfl

/-- Positions that order the elements alike satisfy the same triples. -/
theorem cyclicBy_congr {f g : α → ℕ} (h : ∀ x y, f x < f y ↔ g x < g y) (t : α × α × α) :
    CyclicBy f t ↔ CyclicBy g t := by
  simp only [CyclicBy, h]

/-! ### Cyclic orderings: rotation -/

/-- **Rotation.** The linear ordering `π` followed by the rotation `i ↦ i + 1 mod n`, which moves the
last element to the front, satisfies the same triples as `π`: a triple is derived from the cyclic
ordering of `π`, its class under rotation, exactly when `π` satisfies it. -/
theorem isCyclic_rotate {n : ℕ} (π : Fin n ≃ Fin n) (t : Fin n × Fin n × Fin n) :
    IsCyclic (π.trans (finRotate n)) t ↔ IsCyclic π t := by
  cases n with
  | zero => exact t.1.elim0
  | succ m =>
    simp only [IsCyclic, Equiv.trans_apply, Fin.lt_def, coe_finRotate, Fin.ext_iff, Fin.val_last]
    have := (π t.1).isLt
    have := (π t.2.1).isLt
    have := (π t.2.2).isLt
    split_ifs <;> omega

/-! ### Positions in `ℕ` -/

/-- Injective positions in `ℕ` order `Fin n` as a linear ordering does. -/
theorem exists_equiv_of_injective {n : ℕ} {f : Fin n → ℕ} (hf : Injective f) :
    ∃ π : Fin n ≃ Fin n, ∀ x y, π x < π y ↔ f x < f y := by
  classical
  have hs : (univ.image f).card = n := by
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  let e := (univ.image f).orderIsoOfFin hs
  let g : Fin n → Fin n := fun x => e.symm ⟨f x, mem_image_of_mem f (mem_univ x)⟩
  have hg : ∀ x y, g x < g y ↔ f x < f y := fun x y => by
    simp only [g, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
  have hinj : Injective g := fun x y h => hf (congrArg Subtype.val (e.symm.injective h))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj), hg⟩

/-- An instance on `Fin n` is satisfiable exactly when injective positions in `ℕ` satisfy its
triples. -/
theorem satisfiable_iff_satisfiableOn {n : ℕ} (C : List (Fin n × Fin n × Fin n)) :
    Satisfiable C ↔ SatisfiableOn C := by
  constructor
  · rintro ⟨π, h⟩
    exact ⟨fun x => π x, fun x y e => π.injective (Fin.ext e), fun t ht => h t ht⟩
  · rintro ⟨f, hf, h⟩
    obtain ⟨π, hπ⟩ := exists_equiv_of_injective hf
    exact ⟨π, fun t ht => (cyclicBy_congr (fun x y => hπ x y) t).2 (h t ht)⟩

/-- Consistency does not depend on the names of the elements. -/
theorem satisfiableOn_map_equiv (e : α ≃ β) (C : List (α × α × α)) :
    SatisfiableOn (C.map (mapTriple e)) ↔ SatisfiableOn C := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f ∘ e, hf.comp e.injective, fun t ht => h _ (List.mem_map_of_mem ht)⟩
  · rintro ⟨f, hf, h⟩
    refine ⟨f ∘ e.symm, hf.comp e.symm.injective, fun t ht => ?_⟩
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    rw [cyclicBy_mapTriple]
    convert h t' ht' using 2
    ext x
    simp

theorem SatisfiableOn.mono {C D : List (α × α × α)} (h : C ⊆ D) (hD : SatisfiableOn D) :
    SatisfiableOn C :=
  let ⟨f, hf, hD⟩ := hD
  ⟨f, hf, fun t ht => hD t (h ht)⟩

/-! ### The rules of cyclic orderings -/

/-- If `xyz` and `xzw` are satisfied, so is `yzw`. -/
theorem CyclicBy.trans {f : α → ℕ} {x y z w : α} (h1 : CyclicBy f (x, y, z))
    (h2 : CyclicBy f (x, z, w)) : CyclicBy f (y, z, w) := by
  simp only [CyclicBy] at *
  omega

/-- A triple and its reverse are not both satisfied. -/
theorem CyclicBy.not_reverse {f : α → ℕ} {x y z : α} (h : CyclicBy f (x, y, z)) :
    ¬ CyclicBy f (z, y, x) := by
  simp only [CyclicBy] at *
  omega

/-- Of three elements in distinct positions, one of the two cyclic orders is satisfied. -/
theorem cyclicBy_or_cyclicBy_swap {f : α → ℕ} {x y z : α} (hxy : f x ≠ f y) (hyz : f y ≠ f z)
    (hzx : f z ≠ f x) : CyclicBy f (x, y, z) ∨ CyclicBy f (x, z, y) := by
  simp only [CyclicBy]
  omega

end CyclicOrdering
