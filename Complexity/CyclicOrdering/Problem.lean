module

public import Complexity.CyclicOrdering.Basic
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Cyclic Ordering as a decision problem

An instance is a list of triples of natural numbers, encoded in binary. It belongs to the problem
when injective positions of the natural numbers satisfy all its triples (`SatisfiableOn`): the
triples are derived from one cyclic ordering of the elements that occur in them.

## Main definitions

* `CyclicOrdering.problem`, `CyclicOrdering.encInstance`: the problem and the encoding of its
  instances.

## Main results

* `CyclicOrdering.satisfiable_iff_mem_problem`: an instance on `Fin n`, with its elements read as
  natural numbers, belongs to the problem exactly when it is satisfiable.
* `CyclicOrdering.problem_mem_NP`: the problem belongs to `NP` (Galil, Megiddo 1977: "Our problem
  is obviously in NP"). A certificate lists the elements in the order of a linear ordering.
-/

@[expose] public section

namespace CyclicOrdering

open Function Cslib Cslib.Complexity Turing.MultiTapeTM

/-- The encoding of an instance: the list of its triples of natural numbers, in binary. -/
def encInstance : List (ℕ × ℕ × ℕ) ↪ List Bool := encList (encProd encNat (encProd encNat encNat))

/-- **Cyclic Ordering**: the lists of triples of natural numbers that are derived from one cyclic
ordering of the elements, that is, that injective positions satisfy. -/
def problem : Set (List (ℕ × ℕ × ℕ)) := {C | SatisfiableOn C}

/-! ### Instances with other elements -/

/-- Relabelling the elements injectively into `ℕ` keeps an instance consistent and inconsistent. -/
theorem satisfiableOn_map_iff {α : Type*} {e : α → ℕ} (he : Injective e)
    (C : List (α × α × α)) : SatisfiableOn (C.map (mapTriple e)) ↔ SatisfiableOn C := by
  classical
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f ∘ e, hf.comp he, fun t ht => h _ (List.mem_map_of_mem ht)⟩
  · rintro ⟨g, hg, h⟩
    let f : ℕ → ℕ := fun x => if hx : ∃ a, e a = x then 2 * g hx.choose else 2 * x + 1
    have hfe : ∀ a, f (e a) = 2 * g a := fun a => by
      have hx : ∃ a', e a' = e a := ⟨a, rfl⟩
      simp only [f, dite_eq_left hx, he hx.choose_spec]
    refine ⟨f, fun x y hxy => ?_, fun t ht => ?_⟩
    · by_cases hx : ∃ a, e a = x <;> by_cases hy : ∃ a, e a = y
      · obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        rw [hfe, hfe] at hxy
        exact congrArg e (hg (by omega))
      · obtain ⟨a, rfl⟩ := hx
        simp only [f, dite_eq_right hy, hfe] at hxy
        omega
      · obtain ⟨b, rfl⟩ := hy
        simp only [f, dite_eq_right hx, hfe] at hxy
        omega
      · simp only [f, dite_eq_right hx, dite_eq_right hy] at hxy
        omega
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
      rw [cyclicBy_mapTriple, cyclicBy_congr (g := g) (fun x y => by simp [hfe])]
      exact h t' ht'

/-- An instance on `Fin n`, with its elements read as natural numbers, belongs to the problem
exactly when it is satisfiable. -/
theorem satisfiable_iff_mem_problem {n : ℕ} (C : List (Fin n × Fin n × Fin n)) :
    Satisfiable C ↔ C.map (mapTriple Fin.val) ∈ problem := by
  rw [satisfiable_iff_satisfiableOn]
  exact (satisfiableOn_map_iff Fin.val_injective C).symm

/-! ### Membership in NP -/

/-- Positions `i`, `j`, `k` are in cyclic order. -/
def cyclicPos (i j k : ℕ) : Bool :=
  (decide (i < j) && decide (j < k)) || (decide (j < k) && decide (k < i)) ||
    (decide (k < i) && decide (i < j))

/-- The check of a certificate: every element of every triple occurs in the list `L`, and the
positions of their first occurrences satisfy the triple. -/
def check (x : List (ℕ × ℕ × ℕ) × List ℕ) : Bool :=
  x.1.all fun t => x.2.contains t.1 && x.2.contains t.2.1 && x.2.contains t.2.2 &&
    cyclicPos (x.2.idxOf t.1) (x.2.idxOf t.2.1) (x.2.idxOf t.2.2)

theorem computableInPolyTime_check :
    ComputableInPolyTime check (encProd encInstance (encList encNat)) encBool := by
  unfold check cyclicPos encInstance
  polytime

theorem cyclicPos_eq_true_iff {α : Type*} (f : α → ℕ) (t : α × α × α) :
    cyclicPos (f t.1) (f t.2.1) (f t.2.2) = true ↔ CyclicBy f t := by
  simp only [cyclicPos, CyclicBy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc]

/-- The elements of the triples, with repetitions. -/
def elements (C : List (ℕ × ℕ × ℕ)) : List ℕ := C.flatMap fun t => [t.1, t.2.1, t.2.2]

theorem length_elements (C : List (ℕ × ℕ × ℕ)) : (elements C).length = 3 * C.length := by
  induction C with
  | nil => rfl
  | cons t C ih =>
    simp only [elements, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    rw [ih]
    ring

/-- Renaming the elements, injectively on those that occur, keeps an instance consistent and
inconsistent. -/
theorem satisfiableOn_map_iff_of_injOn {g : ℕ → ℕ} {C : List (ℕ × ℕ × ℕ)}
    (hg : Set.InjOn g {x | x ∈ elements C}) :
    SatisfiableOn (C.map (mapTriple g)) ↔ SatisfiableOn C := by
  classical
  let g' : ℕ → ℕ := fun x => if x ∈ elements C then 2 * g x else 2 * x + 1
  have hg' : Injective g' := fun x y h => by
    by_cases hx : x ∈ elements C <;> by_cases hy : y ∈ elements C <;>
      simp only [g', hx, hy, ite_true, ite_false] at h
    · exact hg hx hy (by omega)
    all_goals omega
  have hmem : ∀ t ∈ C, t.1 ∈ elements C ∧ t.2.1 ∈ elements C ∧ t.2.2 ∈ elements C :=
    fun t ht => ⟨List.mem_flatMap.2 ⟨t, ht, by simp⟩, List.mem_flatMap.2 ⟨t, ht, by simp⟩,
      List.mem_flatMap.2 ⟨t, ht, by simp⟩⟩
  have heq : (C.map (mapTriple g)).map (mapTriple fun x => 2 * x) = C.map (mapTriple g') := by
    rw [List.map_map]
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨h1, h2, h3⟩ := hmem t ht
    simp [mapTriple, g', h1, h2, h3]
  have h2 : Injective fun x : ℕ => 2 * x := fun x y h => by simp only at h; omega
  rw [← satisfiableOn_map_iff h2, heq, satisfiableOn_map_iff hg']

/-- Positions that order the three elements of a triple alike satisfy it alike. -/
theorem cyclicBy_congr_triple {f g : ℕ → ℕ} {t : ℕ × ℕ × ℕ}
    (h : ∀ x ∈ [t.1, t.2.1, t.2.2], ∀ y ∈ [t.1, t.2.1, t.2.2], f x < f y ↔ g x < g y) :
    CyclicBy f t ↔ CyclicBy g t := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  simp only [CyclicBy, h.1.2.1, h.2.1.2.2, h.2.2.1]

/-- **Soundness of the check.** If a list passes the check, the instance is consistent: the
positions of the first occurrences in the list, extended injectively, satisfy it. -/
theorem satisfiableOn_of_check {C : List (ℕ × ℕ × ℕ)} {L : List ℕ} (h : check (C, L) = true) :
    SatisfiableOn C := by
  classical
  let f : ℕ → ℕ := fun x => if x ∈ L then 2 * L.idxOf x else 2 * x + 1
  refine ⟨f, fun x y hxy => ?_, fun t ht => ?_⟩
  · by_cases hx : x ∈ L <;> by_cases hy : y ∈ L <;> simp only [f, hx, hy, ite_true, ite_false] at hxy
    · exact (List.idxOf_inj hx).1 (by omega)
    all_goals omega
  · simp only [check, List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, hc⟩ := h t ht
    rw [cyclicPos_eq_true_iff (fun x => L.idxOf x) t] at hc
    refine (cyclicBy_congr_triple fun x hx y hy => ?_).2 hc
    have hxL : x ∈ L := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    have hyL : y ∈ L := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> assumption
    simp only [f, hxL, hyL, ite_true]
    omega

/-- The certificate of positions `f`: the elements, without repetitions, in the order of `f`. -/
def certificate (f : ℕ → ℕ) (C : List (ℕ × ℕ × ℕ)) : List ℕ :=
  (elements C).dedup.mergeSort fun a b => decide (f a ≤ f b)

theorem mem_certificate {f : ℕ → ℕ} {C : List (ℕ × ℕ × ℕ)} {x : ℕ} :
    x ∈ certificate f C ↔ x ∈ elements C := by
  rw [certificate, List.mem_mergeSort, List.mem_dedup]

/-- In the certificate of injective positions `f`, first occurrences are in the order of `f`. -/
theorem idxOf_lt_idxOf_iff {f : ℕ → ℕ} (hf : Injective f) {C : List (ℕ × ℕ × ℕ)} {x y : ℕ}
    (hx : x ∈ certificate f C) (hy : y ∈ certificate f C) :
    (certificate f C).idxOf x < (certificate f C).idxOf y ↔ f x < f y := by
  set L := certificate f C
  have hnd : L.Nodup := (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_dedup _)
  have hs : L.Pairwise fun a b => decide (f a ≤ f b) = true :=
    List.pairwise_mergeSort (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hlt : L.Pairwise fun a b => f a < f b := (hs.and hnd).imp fun {a b} h => by
    simp only [decide_eq_true_eq] at h
    exact lt_of_le_of_ne h.1 fun e => h.2 (hf e)
  have hix := List.idxOf_lt_length_iff.2 hx
  have hiy := List.idxOf_lt_length_iff.2 hy
  have key : ∀ {a b}, a ∈ L → b ∈ L → L.idxOf a < L.idxOf b → f a < f b := fun {a b} ha hb hab => by
    have := List.pairwise_iff_getElem.1 hlt _ _ (List.idxOf_lt_length_iff.2 ha)
      (List.idxOf_lt_length_iff.2 hb) hab
    rwa [List.getElem_idxOf, List.getElem_idxOf] at this
  refine ⟨key hx hy, fun h => ?_⟩
  rcases lt_trichotomy (L.idxOf x) (L.idxOf y) with h' | h' | h'
  · exact h'
  · rw [(List.idxOf_inj hx).1 h'] at h
    omega
  · have := key hy hx h'
    omega

/-- **Completeness of the check.** The certificate of injective positions that satisfy the
instance passes the check. -/
theorem check_certificate {f : ℕ → ℕ} (hf : Injective f) {C : List (ℕ × ℕ × ℕ)}
    (h : ∀ t ∈ C, CyclicBy f t) : check (C, certificate f C) = true := by
  simp only [check, List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem]
  intro t ht
  have hel : ∀ x ∈ [t.1, t.2.1, t.2.2], x ∈ certificate f C := fun x hx =>
    mem_certificate.2 (List.mem_flatMap.2 ⟨t, ht, hx⟩)
  refine ⟨⟨⟨hel _ (by simp), hel _ (by simp)⟩, hel _ (by simp)⟩, ?_⟩
  rw [cyclicPos_eq_true_iff (fun x => (certificate f C).idxOf x) t]
  exact (cyclicBy_congr_triple fun x hx y hy => idxOf_lt_idxOf_iff hf (hel x hx) (hel y hy)).2
    (h t ht)

/-- The certificate is no longer, encoded, than the instance. -/
theorem length_encList_certificate_le (f : ℕ → ℕ) (C : List (ℕ × ℕ × ℕ)) :
    (encList encNat (certificate f C)).length ≤ (encInstance C).length := by
  have hsub : List.Subperm (certificate f C) (elements C) :=
    (List.mergeSort_perm _ _).subperm.trans (List.dedup_sublist _).subperm
  obtain ⟨L', hperm, hsl⟩ := hsub
  rw [length_encList, ← hperm.map _ |>.sum_eq]
  refine ((hsl.map _).sum_le_sum fun _ _ => Nat.zero_le _).trans ?_
  rw [encInstance, length_encList, elements, List.flatMap, List.map_flatten, List.sum_flatten,
    List.map_map, List.map_map]
  apply List.sum_le_sum
  intro t _
  simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    length_encProd]
  omega

/-- **Cyclic Ordering is in NP** (`np`, Galil, Megiddo 1977: "Our problem is obviously in NP"). A
certificate lists the elements; it is accepted when the positions of their first occurrences
satisfy every triple. -/
theorem problem_mem_NP : problem ∈ NP encInstance :=
  mem_NP_of_check (p := Polynomial.X) (Decoder.list Decoder.nat) computableInPolyTime_check
    (fun _ _ h => satisfiableOn_of_check h)
    fun C ⟨f, hf, h⟩ => ⟨certificate f C, check_certificate hf h, by
      simpa using length_encList_certificate_le f C⟩

end CyclicOrdering
