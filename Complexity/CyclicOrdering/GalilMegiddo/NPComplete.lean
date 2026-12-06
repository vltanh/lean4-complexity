module

public import Complexity.CyclicOrdering.GalilMegiddo.Reduction
public import Complexity.CyclicOrdering.Problem
public import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-!
# Cyclic Ordering is NP-complete

Z. Galil, N. Megiddo, *Cyclic ordering is NP-complete*, Theor. Comput. Sci. 5 (1977) 179–182.
Their reduction, on formulas in conjunctive normal form over the variables `ℕ`, encoded in binary
(`Cslib.Complexity.encCNF`): the literals of each clause are put in the order of their variables
(`sortedClause`), and the elements are numbered, `α_τ, β_τ, γ_τ` as `6τ, 6τ + 2, 6τ + 4` and the
new elements of the clause with index `ν` as `10ν + 1, …, 10ν + 9` (`elemNat`).

The source assumes, without loss of generality, that the three literals of each clause have
distinct variables, in increasing order. The reduction here starts from the formulas whose clauses
have three literals on distinct variables (`Cslib.Complexity.EUThreeSAT`, NP-complete in the CSLib
frontier library), and sorts the literals of each clause.

## Main results

* `CyclicOrdering.GalilMegiddo.mem_problem_reduceNat_iff`: **Theorem 3** for these formulas.
* `CyclicOrdering.GalilMegiddo.computableInPolyTime_toProblem`: the reduction is computable in
  polynomial time.
* `CyclicOrdering.problem_npComplete`: **Cyclic Ordering is NP-complete** (Galil, Megiddo 1977).
-/

@[expose] public section

namespace CyclicOrdering.GalilMegiddo

open Function Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### The reduction on formulas over `ℕ` -/

/-- Three literals in the order of their variables. -/
def sort3 (x y z : Cslib.Logic.PL.Literal ℕ) :
    Cslib.Logic.PL.Literal ℕ × Cslib.Logic.PL.Literal ℕ × Cslib.Logic.PL.Literal ℕ :=
  if x.1 ≤ y.1 then
    if y.1 ≤ z.1 then (x, y, z) else if x.1 ≤ z.1 then (x, z, y) else (z, x, y)
  else
    if x.1 ≤ z.1 then (y, x, z) else if y.1 ≤ z.1 then (y, z, x) else (z, y, x)

/-- The first three literals of a clause, in the order of their variables. -/
def sortedClause (c : Clause ℕ) :
    Cslib.Logic.PL.Literal ℕ × Cslib.Logic.PL.Literal ℕ × Cslib.Logic.PL.Literal ℕ :=
  sort3 (c.getD 0 (0, false)) (c.getD 1 (0, false)) (c.getD 2 (0, false))

/-- The triple of a literal, numbered: `α_τ β_τ γ_τ` is `(6τ, 6τ + 2, 6τ + 4)` for `u_τ`, and the
reverse `α_τ γ_τ β_τ` for `ū_τ`. -/
def cotNat (ℓ : Cslib.Logic.PL.Literal ℕ) : ℕ × ℕ × ℕ :=
  if ℓ.2 then (6 * ℓ.1, 6 * ℓ.1 + 2, 6 * ℓ.1 + 4) else (6 * ℓ.1, 6 * ℓ.1 + 4, 6 * ℓ.1 + 2)

/-- `Δ⁰ = {acj, bjk, ckl, dfj, ejl, flm, gik, hkm, imn, nml}` for the clause with index `ν` and
literals `x`, `y`, `z`, whose triples are `abc`, `def`, `ghi`, and whose new elements `j, k, l, m, n`
are `10ν + 1, 10ν + 3, …, 10ν + 9`. -/
def gadgetOf (ν : ℕ) (x y z : Cslib.Logic.PL.Literal ℕ) : List (ℕ × ℕ × ℕ) :=
  [((cotNat x).1, (cotNat x).2.2, 10 * ν + 1), ((cotNat x).2.1, 10 * ν + 1, 10 * ν + 3),
    ((cotNat x).2.2, 10 * ν + 3, 10 * ν + 5), ((cotNat y).1, (cotNat y).2.2, 10 * ν + 1),
    ((cotNat y).2.1, 10 * ν + 1, 10 * ν + 5), ((cotNat y).2.2, 10 * ν + 5, 10 * ν + 7),
    ((cotNat z).1, (cotNat z).2.2, 10 * ν + 3), ((cotNat z).2.1, 10 * ν + 3, 10 * ν + 7),
    ((cotNat z).2.2, 10 * ν + 7, 10 * ν + 9), (10 * ν + 9, 10 * ν + 7, 10 * ν + 5)]

/-- `Δ⁰` of the clause `c` with index `ν`, its literals sorted. -/
def gadget (ν : ℕ) (c : Clause ℕ) : List (ℕ × ℕ × ℕ) :=
  gadgetOf ν (sortedClause c).1 (sortedClause c).2.1 (sortedClause c).2.2

/-- The instance of a formula: `Δ⁰_1 ∪ … ∪ Δ⁰_p`. -/
def reduceNat (φ : CNF ℕ) : List (ℕ × ℕ × ℕ) := φ.zipIdx.flatMap fun q => gadget q.2 q.1

/-- **The reduction**: the instance of a formula whose clauses have three literals on distinct
variables, and an inconsistent instance, `{012, 210}`, for any other formula. -/
def toProblem (φ : CNF ℕ) : List (ℕ × ℕ × ℕ) :=
  if EUThreeSAT.syntaxCheck φ then reduceNat φ else [(0, 1, 2), (2, 1, 0)]

end CyclicOrdering.GalilMegiddo

namespace CyclicOrdering.GalilMegiddo

open Function Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### Polynomial time -/

/-- The encoding of a literal. -/
abbrev encLit : Cslib.Logic.PL.Literal ℕ ↪ List Bool := encProd encNat encBool

/-- The encoding of three literals. -/
abbrev encLit3 :
    Cslib.Logic.PL.Literal ℕ × Cslib.Logic.PL.Literal ℕ × Cslib.Logic.PL.Literal ℕ ↪ List Bool :=
  encProd encLit (encProd encLit encLit)

/-- Multiplying by a constant, in binary. -/
@[fun_prop]
theorem computableInPolyTime_const_mul (k : ℕ) {γ : Type} {encIn : γ ↪ List Bool} {x : γ → ℕ}
    (hx : ComputableInPolyTime x encIn encNat) :
    ComputableInPolyTime (fun a => k * x a) encIn encNat :=
  ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const k) hx

/-- Adding a constant, in binary. -/
@[fun_prop]
theorem computableInPolyTime_add_const (c : ℕ) {γ : Type} {encIn : γ ↪ List Bool} {x : γ → ℕ}
    (hx : ComputableInPolyTime x encIn encNat) :
    ComputableInPolyTime (fun a => x a + c) encIn encNat :=
  ComputableInPolyTime.binary_add' hx (ComputableInPolyTime.const c)

/-- A number in unary, read in binary. -/
theorem computableInPolyTime_unary_fst {β : Type} {encB : β ↪ List Bool} :
    ComputableInPolyTime (fun q : ℕ × β => q.1) (encProd encUnary encB) encNat :=
  ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encB)

theorem computableInPolyTime_sort3 :
    ComputableInPolyTime (fun t : Cslib.Logic.PL.Literal ℕ × Cslib.Logic.PL.Literal ℕ ×
      Cslib.Logic.PL.Literal ℕ => sort3 t.1 t.2.1 t.2.2) encLit3 encLit3 := by
  unfold sort3
  polytime

@[fun_prop]
theorem computableInPolyTime_sort3' {γ : Type} {encIn : γ ↪ List Bool}
    {x y z : γ → Cslib.Logic.PL.Literal ℕ} (hx : ComputableInPolyTime x encIn encLit)
    (hy : ComputableInPolyTime y encIn encLit) (hz : ComputableInPolyTime z encIn encLit) :
    ComputableInPolyTime (fun a => sort3 (x a) (y a) (z a)) encIn encLit3 :=
  computableInPolyTime_sort3.comp (hx.prod (hy.prod hz))

@[fun_prop]
theorem computableInPolyTime_sortedClause :
    ComputableInPolyTime sortedClause (encList encLit) encLit3 := by
  unfold sortedClause
  fun_prop [EUThreeSAT.computableInPolyTime_literalAt]

theorem computableInPolyTime_cotNat :
    ComputableInPolyTime cotNat encLit (encProd encNat (encProd encNat encNat)) := by
  unfold cotNat
  fun_prop

@[fun_prop]
theorem computableInPolyTime_cotNat' {γ : Type} {encIn : γ ↪ List Bool}
    {x : γ → Cslib.Logic.PL.Literal ℕ} (hx : ComputableInPolyTime x encIn encLit) :
    ComputableInPolyTime (fun a => cotNat (x a)) encIn (encProd encNat (encProd encNat encNat)) :=
  computableInPolyTime_cotNat.comp hx

theorem computableInPolyTime_gadgetOf :
    ComputableInPolyTime (fun q : ℕ × (Cslib.Logic.PL.Literal ℕ × Cslib.Logic.PL.Literal ℕ ×
      Cslib.Logic.PL.Literal ℕ) => gadgetOf q.1 q.2.1 q.2.2.1 q.2.2.2)
      (encProd encUnary encLit3) encInstance := by
  unfold gadgetOf encInstance
  fun_prop [computableInPolyTime_unary_fst]

theorem computableInPolyTime_gadget :
    ComputableInPolyTime (fun q : Clause ℕ × ℕ => gadget q.2 q.1)
      (encProd (encList encLit) encUnary) encInstance := by
  unfold gadget
  exact computableInPolyTime_gadgetOf.comp
    ((ComputableInPolyTime.snd _ _).prod (computableInPolyTime_sortedClause.comp
      (ComputableInPolyTime.fst _ _)))

theorem computableInPolyTime_reduceNat : ComputableInPolyTime reduceNat encCNF encInstance := by
  unfold reduceNat encCNF encInstance
  exact ComputableInPolyTime.flatMapWithInput (f := fun _ q => gadget q.2 q.1)
    (ComputableInPolyTime.zipIdx _) (computableInPolyTime_gadget.comp (ComputableInPolyTime.snd _ _))

/-- The reduction is computable in polynomial time. -/
theorem computableInPolyTime_toProblem : ComputableInPolyTime toProblem encCNF encInstance := by
  unfold toProblem
  exact ComputableInPolyTime.ite' EUThreeSAT.computableInPolyTime_syntaxCheck
    computableInPolyTime_reduceNat (ComputableInPolyTime.const _)

/-! ### Correctness: Theorem 3 -/

section Correctness

variable {r p : ℕ}

/-- The elements numbered in `ℕ`: `(τ, q)` of `A` as `2(3τ + q)`, `(ν, q)` of `B_ν` as
`2(5ν + q) + 1`. -/
def elemNat : Elem r p → ℕ
  | .inl x => 2 * (3 * x.1 + x.2)
  | .inr x => 2 * (5 * x.1 + x.2) + 1

theorem elemNat_injective : Injective (elemNat (r := r) (p := p)) := by
  rintro (⟨a, i⟩ | ⟨a, i⟩) (⟨b, j⟩ | ⟨b, j⟩) h <;> simp only [elemNat] at h
  · have := i.isLt
    have := j.isLt
    have hab : (a : ℕ) = b := by omega
    have hij : (i : ℕ) = j := by omega
    rw [Fin.ext hab, Fin.ext hij]
  · omega
  · omega
  · have := i.isLt
    have := j.isLt
    have hab : (a : ℕ) = b := by omega
    have hij : (i : ℕ) = j := by omega
    rw [Fin.ext hab, Fin.ext hij]

/-- The three literals of `sort3` are those given. -/
theorem mem_sort3 (x y z ℓ : Cslib.Logic.PL.Literal ℕ) :
    (ℓ = (sort3 x y z).1 ∨ ℓ = (sort3 x y z).2.1 ∨ ℓ = (sort3 x y z).2.2) ↔
      (ℓ = x ∨ ℓ = y ∨ ℓ = z) := by
  unfold sort3
  split_ifs <;> tauto

/-- `sort3` orders literals on distinct variables strictly. -/
theorem sort3_lt {x y z : Cslib.Logic.PL.Literal ℕ} (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1)
    (hyz : y.1 ≠ z.1) :
    (sort3 x y z).1.1 < (sort3 x y z).2.1.1 ∧ (sort3 x y z).2.1.1 < (sort3 x y z).2.2.1 := by
  unfold sort3
  split_ifs <;> simp only <;> omega

/-- A bound on the variables of a formula. -/
def bound (φ : CNF ℕ) : ℕ := φ.vars.sum + 1

theorem bound_pos (φ : CNF ℕ) : 0 < bound φ := Nat.succ_pos _

theorem lt_bound {φ : CNF ℕ} {c : Clause ℕ} (hc : c ∈ φ) {ℓ : Cslib.Logic.PL.Literal ℕ}
    (hℓ : ℓ ∈ c) : ℓ.1 < bound φ := by
  have : ℓ.1 ∈ φ.vars := List.mem_map.2 ⟨ℓ, List.mem_flatten.2 ⟨c, hc, hℓ⟩, rfl⟩
  exact Nat.lt_succ_of_le (List.le_sum_of_mem this)

/-- The first three literals of a clause of the formula have variables below the bound. -/
theorem sortedClause_lt_bound {φ : CNF ℕ} {c : Clause ℕ} (hc : c ∈ φ) :
    (sortedClause c).1.1 < bound φ ∧ (sortedClause c).2.1.1 < bound φ ∧
      (sortedClause c).2.2.1 < bound φ := by
  have hget : ∀ i, (c.getD i (0, false)).1 < bound φ := fun i => by
    rw [List.getD_eq_getElem?_getD]
    cases h : c[i]? with
    | none => exact Nat.succ_pos _
    | some ℓ => exact lt_bound hc (List.mem_of_getElem? h)
  have hm := fun ℓ => (mem_sort3 (c.getD 0 (0, false)) (c.getD 1 (0, false))
    (c.getD 2 (0, false)) ℓ).1
  refine ⟨?_, ?_, ?_⟩
  · rcases hm _ (Or.inl rfl) with h | h | h <;> rw [sortedClause, h] <;> exact hget _
  · rcases hm _ (Or.inr (Or.inl rfl)) with h | h | h <;> rw [sortedClause, h] <;> exact hget _
  · rcases hm _ (Or.inr (Or.inr rfl)) with h | h | h <;> rw [sortedClause, h] <;> exact hget _

/-- A literal over `ℕ` as a literal over `Fin b`, its variable reduced modulo `b`. -/
def litFin (b : ℕ) (hb : 0 < b) (ℓ : Cslib.Logic.PL.Literal ℕ) : SAT.Literal b :=
  (⟨ℓ.1 % b, Nat.mod_lt _ hb⟩, ℓ.2)

/-- The formula as a formula of the source: the literals of each clause sorted, over the variables
below the bound. -/
def toCNF3 (φ : CNF ℕ) : SAT.CNF3 (bound φ) φ.length := fun ν =>
  (litFin _ (bound_pos φ) (sortedClause φ[(ν : ℕ)]).1,
    litFin _ (bound_pos φ) (sortedClause φ[(ν : ℕ)]).2.1,
    litFin _ (bound_pos φ) (sortedClause φ[(ν : ℕ)]).2.2)

theorem litFin_val {b : ℕ} (hb : 0 < b) {ℓ : Cslib.Logic.PL.Literal ℕ} (h : ℓ.1 < b) :
    ((litFin b hb ℓ).1 : ℕ) = ℓ.1 :=
  Nat.mod_eq_of_lt h

/-- The sorted literals of a clause with three literals on distinct variables. -/
theorem sortedClause_eq {c : Clause ℕ} (hc : c.IsExactThreeDistinct) :
    ∃ x y z : Cslib.Logic.PL.Literal ℕ, c = [x, y, z] ∧ x.1 ≠ y.1 ∧ x.1 ≠ z.1 ∧ y.1 ≠ z.1 ∧
      sortedClause c = sort3 x y z := by
  obtain ⟨x, y, z, rfl, h⟩ := Clause.isExactThreeDistinct_iff.1 hc
  exact ⟨x, y, z, rfl, h.1, h.2.1, h.2.2, rfl⟩

/-- The formula of the source has its clauses ordered. -/
theorem isOrdered_toCNF3 {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) : (toCNF3 φ).IsOrdered := by
  intro ν
  have hmem := List.getElem_mem ν.isLt
  obtain ⟨x, y, z, -, hxy, hxz, hyz, hs⟩ := sortedClause_eq (hφ _ hmem)
  obtain ⟨h1, h2, h3⟩ := sortedClause_lt_bound hmem
  have hlt := sort3_lt hxy hxz hyz
  rw [← hs] at hlt
  simp only [toCNF3, Fin.lt_def, litFin_val _ h1, litFin_val _ h2, litFin_val _ h3]
  exact hlt

/-- A literal of the formula of the source holds exactly when it holds over `ℕ`. -/
theorem holds_litFin {b : ℕ} (hb : 0 < b) (σ : ℕ → Bool) {ℓ : Cslib.Logic.PL.Literal ℕ}
    (h : ℓ.1 < b) : (litFin b hb ℓ).Holds (fun τ => σ τ) ↔ σ ℓ.1 = ℓ.2 := by
  simp only [SAT.Literal.Holds, litFin_val hb h]
  rfl

/-- Satisfiability is that of the formula of the source. -/
theorem satisfiable_toCNF3_iff {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) :
    (toCNF3 φ).Satisfiable ↔ φ.Satisfiable := by
  have key : ∀ (σ : ℕ → Bool) (ν : Fin φ.length),
      ((toCNF3 φ ν).1.Holds (fun τ => σ τ) ∨ (toCNF3 φ ν).2.1.Holds (fun τ => σ τ) ∨
        (toCNF3 φ ν).2.2.Holds (fun τ => σ τ)) ↔ φ[(ν : ℕ)].eval σ = true := by
    intro σ ν
    have hmem := List.getElem_mem ν.isLt
    obtain ⟨x, y, z, hc, -, -, -, hs⟩ := sortedClause_eq (hφ _ hmem)
    obtain ⟨h1, h2, h3⟩ := sortedClause_lt_bound hmem
    simp only [toCNF3, holds_litFin _ σ h1, holds_litFin _ σ h2, holds_litFin _ σ h3]
    rw [hs, Clause.eval_eq_true_iff, hc]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    have := fun ℓ => mem_sort3 x y z ℓ
    constructor
    · rintro (h | h | h)
      · rcases (this _).1 (Or.inl rfl) with e | e | e <;> rw [e] at h <;> tauto
      · rcases (this _).1 (Or.inr (Or.inl rfl)) with e | e | e <;> rw [e] at h <;> tauto
      · rcases (this _).1 (Or.inr (Or.inr rfl)) with e | e | e <;> rw [e] at h <;> tauto
    · rintro (h | h | h)
      · rcases (this _).2 (Or.inl rfl) with e | e | e <;> rw [e] at h <;> tauto
      · rcases (this _).2 (Or.inr (Or.inl rfl)) with e | e | e <;> rw [e] at h <;> tauto
      · rcases (this _).2 (Or.inr (Or.inr rfl)) with e | e | e <;> rw [e] at h <;> tauto
  constructor
  · rintro ⟨σ', hσ'⟩
    let σ : ℕ → Bool := fun v => if h : v < bound φ then σ' ⟨v, h⟩ else false
    refine ⟨σ, (CNF.eval_eq_true_iff σ φ).2 fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    refine (key σ ⟨i, hi⟩).1 ?_
    have hσ : (fun τ : Fin (bound φ) => σ τ) = σ' := funext fun τ => by simp [σ, τ.isLt]
    rw [hσ]
    exact hσ' ⟨i, hi⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨fun τ => σ τ, fun ν => (key σ ν).2 ((CNF.eval_eq_true_iff σ φ).1 hσ _
      (List.getElem_mem ν.isLt))⟩

/-- The triple of a literal, numbered. -/
theorem mapTriple_cot_litFin {b : ℕ} (hb : 0 < b) {ℓ : Cslib.Logic.PL.Literal ℕ} (h : ℓ.1 < b) :
    mapTriple (elemNat (r := b) (p := p)) (cot (litFin b hb ℓ)) = cotNat ℓ := by
  obtain ⟨v, s⟩ := ℓ
  have hv : v % b = v := Nat.mod_eq_of_lt h
  cases s <;>
    simp only [mapTriple, cot, litFin, elemNat, cotNat, hv, Bool.false_eq_true, ite_true,
      ite_false, Fin.val_zero, Fin.val_one, Fin.val_two, Prod.mk.injEq] <;> omega

/-- The instance of the formula of the source, numbered, is the instance computed over `ℕ`. -/
theorem map_instanceOn_toCNF3 (φ : CNF ℕ) :
    (instanceOn (toCNF3 φ)).map (mapTriple elemNat) = reduceNat φ := by
  have hz : φ.zipIdx = (List.finRange φ.length).map fun ν : Fin φ.length => (φ[(ν : ℕ)], (ν : ℕ)) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [List.getElem_zipIdx]
  rw [instanceOn, reduceNat, hz, List.map_flatMap, List.flatMap_map]
  congr 1
  funext ν
  have hmem := List.getElem_mem ν.isLt
  obtain ⟨h1, h2, h3⟩ := sortedClause_lt_bound hmem
  have e1 := mapTriple_cot_litFin (p := φ.length) (bound_pos φ) h1
  have e2 := mapTriple_cot_litFin (p := φ.length) (bound_pos φ) h2
  have e3 := mapTriple_cot_litFin (p := φ.length) (bound_pos φ) h3
  simp only [mapTriple, Prod.ext_iff] at e1 e2 e3
  simp only [delta0, List.map_cons, List.map_nil, mapTriple, emb, toCNF3, gadget, gadgetOf]
  simp only [e1.1, e1.2.1, e1.2.2, e2.1, e2.2.1, e2.2.2, e3.1, e3.2.1, e3.2.2]
  have v3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have v4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  simp only [elemNat, Fin.val_zero, Fin.val_one, Fin.val_two, v3, v4, List.cons.injEq,
    Prod.mk.injEq, and_true, true_and]
  omega

/-- **Theorem 3** (Galil, Megiddo 1977), for formulas over `ℕ` whose clauses have three literals on
distinct variables: the formula is satisfiable exactly when its instance is consistent. -/
theorem mem_problem_reduceNat_iff {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) :
    reduceNat φ ∈ problem ↔ φ.Satisfiable := by
  rw [← map_instanceOn_toCNF3, problem, Set.mem_ofPred_eq, satisfiableOn_map_iff elemNat_injective,
    ← satisfiable_toCNF3_iff hφ, theorem3 (isOrdered_toCNF3 hφ), satisfiable_iff_satisfiableOn,
    reduce, satisfiableOn_map_equiv]

/-- The instance `{012, 210}` is inconsistent. -/
theorem not_mem_problem_bad : [(0, 1, 2), (2, 1, 0)] ∉ problem := by
  rintro ⟨f, -, h⟩
  exact (h (0, 1, 2) (by simp)).not_reverse (h (2, 1, 0) (by simp))

/-- The reduction maps exactly the formulas of `EUThreeSAT` to consistent instances. -/
theorem mem_problem_toProblem_iff (φ : CNF ℕ) : toProblem φ ∈ problem ↔ φ ∈ EUThreeSAT := by
  unfold toProblem
  split_ifs with h
  · have h' := (EUThreeSAT.syntaxCheck_iff φ).1 h
    rw [mem_problem_reduceNat_iff h']
    exact ⟨fun hs => ⟨h', hs⟩, fun hs => hs.2⟩
  · refine ⟨fun hm => absurd hm not_mem_problem_bad, fun hm => absurd ((EUThreeSAT.syntaxCheck_iff φ).2 hm.1) h⟩

/-- `EUThreeSAT` reduces to Cyclic Ordering in polynomial time. -/
theorem polyTimeReducible_EUThreeSAT_problem :
    PolyTimeReducible encCNF encInstance EUThreeSAT problem :=
  ⟨toProblem, computableInPolyTime_toProblem, fun φ => (mem_problem_toProblem_iff φ).symm⟩

end Correctness

end CyclicOrdering.GalilMegiddo

namespace CyclicOrdering

open Cslib.Complexity

/-- **Satisfiability with three literals per clause is NP-hard** (`cook`; S. A. Cook, *The
complexity of theorem-proving procedures*, STOC 1971, and R. M. Karp, *Reducibility among
combinatorial problems*, 1972, which Galil and Megiddo cite), for clauses of three literals on
distinct variables: `Cslib.Complexity.EUThreeSAT_npHard` of the CSLib frontier library, which
derives it from its Cook–Levin theorem. -/
theorem euThreeSAT_npHard : NPHard encCNF EUThreeSAT :=
  EUThreeSAT_npHard

/-- Cyclic Ordering is NP-hard. -/
theorem problem_npHard : NPHard encInstance problem :=
  euThreeSAT_npHard.trans GalilMegiddo.polyTimeReducible_EUThreeSAT_problem

/-- **Cyclic Ordering is NP-complete** (`np-complete`, Galil, Megiddo 1977: "This will imply, by
definition, that cyclic ordering is NP-complete"). -/
theorem problem_npComplete : NPComplete encInstance problem :=
  ⟨problem_mem_NP, problem_npHard⟩

end CyclicOrdering
