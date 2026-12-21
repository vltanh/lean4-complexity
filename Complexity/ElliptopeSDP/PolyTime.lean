module

public import Complexity.ElliptopeSDP.Algorithm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# The path-following algorithm runs in polynomial time

Matrices are encoded as lists of rows of integers in signed binary, and numbers in binary. The
operations on matrices are sums and tables over ranges of indices. The two loops need a bound on
their states: the numbers of the method of Faddeev and LeVerrier grow by at most the same factor in
each step, whose length is polynomial in that of the input, and the points of the path are kept
below a bound by the algorithm itself.

## Main definitions

* `ElliptopeSDP.encMat`: the encoding of a list of rows.

## Main results

* `ElliptopeSDP.computableInPolyTime_leVerrierL`: the method of Faddeev and LeVerrier.
* `ElliptopeSDP.computableInPolyTime_run`: the path.
* `ElliptopeSDP.computableInPolyTime_approx`: the algorithm.
-/

@[expose] public section

namespace ElliptopeSDP

open Cslib Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- The encoding of a vector of integers, in signed binary. -/
abbrev encVec : List ℤ ↪ List Bool := encList encIntBin

/-- The encoding of a matrix: the list of its rows, with the entries in signed binary. -/
abbrev encMat : List (List ℤ) ↪ List Bool := encList (encList encIntBin)

section Operations

variable {γ β δ : Type} {encIn : γ ↪ List Bool} {encB : β ↪ List Bool} {encD : δ ↪ List Bool}

/-- Use a computed value several times. -/
theorem computableInPolyTime_bind {g : γ → β} {f : γ → β → δ}
    (hg : ComputableInPolyTime g encIn encB)
    (hf : ComputableInPolyTime (fun p : γ × β => f p.1 p.2) (encProd encIn encB) encD) :
    ComputableInPolyTime (fun x => f x (g x)) encIn encD :=
  hf.comp (id'.prod hg)

@[fun_prop]
theorem computableInPolyTime_ent {M : γ → List (List ℤ)} {i j : γ → ℕ}
    (hM : ComputableInPolyTime M encIn encMat) (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => ent (M x) (i x) (j x)) encIn encIntBin := by
  unfold ent
  exact listGetDWithInput (listGetDWithInput hM hi []) hj 0

@[fun_prop]
theorem computableInPolyTime_sumTo {n : γ → ℕ} {f : γ → ℕ → ℤ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hf : ComputableInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encProd encIn encUnary) encIntBin) :
    ComputableInPolyTime (fun x => sumTo (n x) (f x)) encIn encIntBin := by
  unfold sumTo
  exact intBin_sum.comp (mapWithInput (ComputableInPolyTime.range.comp hn) hf)

@[fun_prop]
theorem computableInPolyTime_vec {n : γ → ℕ} {f : γ → ℕ → ℤ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hf : ComputableInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encProd encIn encUnary) encIntBin) :
    ComputableInPolyTime (fun x => (List.range (n x)).map (f x)) encIn encVec :=
  mapWithInput (ComputableInPolyTime.range.comp hn) hf

@[fun_prop]
theorem computableInPolyTime_tab {n : γ → ℕ} {f : γ → ℕ → ℕ → ℤ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hf : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => f p.1.1 p.1.2 p.2)
      (encProd (encProd encIn encUnary) encUnary) encIntBin) :
    ComputableInPolyTime (fun x => tab (n x) (f x)) encIn encMat := by
  unfold tab
  refine mapWithInput (f := fun x i => (List.range (n x)).map fun j => f x i j)
    (ComputableInPolyTime.range.comp hn) ?_
  exact computableInPolyTime_vec (f := fun (p : γ × ℕ) j => f p.1 p.2 j)
    (hn.comp (fst encIn encUnary)) hf

/-- The quotient of integers rounded toward zero. -/
@[fun_prop]
theorem computableInPolyTime_tdiv {a b : γ → ℤ} (ha : ComputableInPolyTime a encIn encIntBin)
    (hb : ComputableInPolyTime b encIn encIntBin) :
    ComputableInPolyTime (fun x => (a x).tdiv (b x)) encIn encIntBin := by
  have h := intBin_signMagnitude'
    (bool_xor.comp ((intBin_isNeg.comp ha).prod (intBin_isNeg.comp hb)))
    (binary_div' (intBin_natAbs.comp ha) (intBin_natAbs.comp hb))
  refine h.of_enc_eq fun x => congrArg encIntBin ?_
  simp only [Function.comp_apply]
  generalize a x = a, b x = b
  have hcast : ∀ m n : ℕ, (m : ℤ).tdiv n = ((m / n : ℕ) : ℤ) := fun m n => rfl
  by_cases ha : a < 0 <;> by_cases hb : b < 0 <;>
    simp only [ha, hb, decide_true, decide_false, Bool.xor_true, Bool.xor_false, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat ha.le
    obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hb.le
    rw [Int.neg_tdiv_neg, hcast, Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_natCast,
      Int.natAbs_natCast]
  · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat ha.le
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hb)
    rw [Int.neg_tdiv, hcast, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 ha)
    obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hb.le
    rw [Int.tdiv_neg, hcast, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 ha)
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hb)
    rw [hcast, Int.natAbs_natCast, Int.natAbs_natCast]

/-- The sum of the absolute values of the entries of a matrix. -/
theorem computableInPolyTime_natAbsSum :
    ComputableInPolyTime (fun A : List (List ℤ) => (A.map fun r => (r.map Int.natAbs).sum).sum)
      encMat encNat :=
  binary_sum.comp (map (binary_sum.comp (map intBin_natAbs)))

end Operations

/-! ### The method of Faddeev and LeVerrier -/

section LeVerrier

/-- The sum of the absolute values of the entries. -/
def natAbsSum (A : List (List ℤ)) : ℕ := (A.map fun r => (r.map Int.natAbs).sum).sum

theorem natAbs_ent_le (A : List (List ℤ)) (i j : ℕ) : (ent A i j).natAbs ≤ natAbsSum A := by
  rw [ent]
  by_cases hi : i < A.length
  · rw [List.getD_eq_getElem _ _ hi]
    by_cases hj : j < A[i].length
    · rw [List.getD_eq_getElem _ _ hj]
      exact (List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hj))).trans
        (List.le_sum_of_mem (List.mem_map_of_mem
          (f := fun r : List ℤ => (r.map Int.natAbs).sum) (List.getElem_mem hi)))
    · rw [List.getD_eq_default _ _ (not_lt.1 hj)]
      simp
  · rw [List.getD_eq_default _ _ (not_lt.1 hi)]
    simp

theorem natAbs_sumTo_le {n : ℕ} {f : ℕ → ℤ} {b : ℕ} (h : ∀ i, (f i).natAbs ≤ b) :
    (sumTo n f).natAbs ≤ n * b := by
  rw [sumTo_eq]
  refine (Int.natAbs_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul _ (fun i : Fin n => (f i).natAbs) b fun i _ => h i).trans ?_)
  simp

/-- A bound on the factor by which the numbers of the method grow in a step, for a matrix of size
`n` whose entries have absolute values that sum to at most `a`. -/
def growthFactor (n a : ℕ) : ℕ := (n * (n * a) + 1) * (n * a + 1)

/-- A state of the method with numbers at most `μ`: a matrix with at most `n` rows, each of length
at most `n`. -/
def LeVerrierBound (n μ : ℕ) (s : List (List ℤ) × ℤ) : Prop :=
  s.1.length ≤ n ∧ (∀ r ∈ s.1, r.length ≤ n ∧ ∀ v ∈ r, v.natAbs ≤ μ) ∧ s.2.natAbs ≤ μ

theorem LeVerrierBound.natAbs_ent_le {n μ : ℕ} {s : List (List ℤ) × ℤ}
    (h : LeVerrierBound n μ s) (i j : ℕ) : (ent s.1 i j).natAbs ≤ μ := by
  rw [ent]
  by_cases hi : i < s.1.length
  · rw [List.getD_eq_getElem _ _ hi]
    by_cases hj : j < s.1[i].length
    · rw [List.getD_eq_getElem _ _ hj]
      exact (h.2.1 _ (List.getElem_mem hi)).2 _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (not_lt.1 hj)]
      simp
  · rw [List.getD_eq_default _ _ (not_lt.1 hi)]
    simp

theorem LeVerrierBound.step {n a μ : ℕ} {A : List (List ℤ)} {s : List (List ℤ) × ℤ}
    (hA : natAbsSum A ≤ a) (h : LeVerrierBound n μ s) (j : ℕ) :
    LeVerrierBound n (growthFactor n a * μ) (leVerrierStepL n A s j) := by
  have hentA := fun i j => (ElliptopeSDP.natAbs_ent_le A i j).trans hA
  have hM : ∀ i l, (sumTo n (fun r => ent A i r * ent s.1 r l) +
      if i = l then s.2 else 0).natAbs ≤ (n * a + 1) * μ := fun i l => by
    refine (Int.natAbs_add_le _ _).trans ?_
    have h1 : (sumTo n fun r => ent A i r * ent s.1 r l).natAbs ≤ n * (a * μ) :=
      natAbs_sumTo_le fun r => by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (hentA i r) (h.natAbs_ent_le r l)
    have h2 : (if i = l then s.2 else 0).natAbs ≤ μ := by
      split_ifs
      · exact h.2.2
      · simp
    calc _ ≤ n * (a * μ) + μ := add_le_add h1 h2
      _ = _ := by ring
  have hle : (n * a + 1) * μ ≤ growthFactor n a * μ :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hrow : LeVerrierBound n ((n * a + 1) * μ) ((leVerrierStepL n A s j).1, 0) := by
    refine ⟨by simp [leVerrierStepL, tab], fun r hr => ?_, by simp⟩
    simp only [leVerrierStepL, tab, List.mem_map] at hr
    obtain ⟨i, -, rfl⟩ := hr
    refine ⟨by simp, fun v hv => ?_⟩
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hv
    exact hM i l
  refine ⟨hrow.1, fun r hr => ⟨(hrow.2.1 r hr).1, fun v hv => ((hrow.2.1 r hr).2 v hv).trans hle⟩,
    ?_⟩
  have h3 : (sumTo n fun i => sumTo n fun r =>
      ent A i r * ent (leVerrierStepL n A s j).1 r i).natAbs ≤ n * (n * (a * ((n * a + 1) * μ))) :=
    natAbs_sumTo_le fun i => natAbs_sumTo_le fun r => by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hentA i r) (hrow.natAbs_ent_le r i)
  calc (leVerrierStepL n A s j).2.natAbs
      ≤ (-sumTo n fun i => sumTo n fun r =>
          ent A i r * ent (leVerrierStepL n A s j).1 r i).natAbs := by
        rw [leVerrierStepL, Int.natAbs_tdiv]
        exact Nat.div_le_self _ _
    _ ≤ n * (n * (a * ((n * a + 1) * μ))) := by rwa [Int.natAbs_neg]
    _ ≤ _ := by
        rw [growthFactor]
        nlinarith [Nat.zero_le ((n * a + 1) * μ)]

/-- The length of the code of a state with bounded numbers. -/
theorem length_enc_leVerrierBound_le {n μ : ℕ} {s : List (List ℤ) × ℤ}
    (h : LeVerrierBound n μ s) :
    (encProd encMat encIntBin s).length ≤
      2 * (n * (2 * (n * (2 * (μ.size + 1) + 1)) + 1)) + 1 + (μ.size + 1) := by
  have h1 : ∀ v : ℤ, v.natAbs ≤ μ → (encIntBin v).length ≤ μ.size + 1 := fun v hv => by
    rw [length_encIntBin]
    exact Nat.add_le_add_right (Nat.size_le_size hv) 1
  rw [length_encProd]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ?_) 1) (h1 _ h.2.2)
  exact length_encList_le_mul _ h.1 fun r hr =>
    length_encList_le_mul _ (h.2.1 r hr).1 fun v hv => h1 v ((h.2.1 r hr).2 v hv)

theorem computableInPolyTime_leVerrierStepL :
    ComputableInPolyTime (fun p : ((ℕ × List (List ℤ)) × (List (List ℤ) × ℤ)) × ℕ =>
      leVerrierStepL p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encMat) (encProd encMat encIntBin)) encUnary)
      (encProd encMat encIntBin) := by
  unfold leVerrierStepL
  refine computableInPolyTime_bind (encB := encMat)
    (f := fun (p : ((ℕ × List (List ℤ)) × (List (List ℤ) × ℤ)) × ℕ) M => (M,
      (-sumTo p.1.1.1 fun i => sumTo p.1.1.1 fun r => ent p.1.1.2 i r * ent M r i).tdiv
        ((p.2 : ℤ) + 1))) ?_ ?_
  · fun_prop
  · fun_prop

/-- **The method of Faddeev and LeVerrier runs in polynomial time.** -/
theorem computableInPolyTime_leVerrierL :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ) => leVerrierL p.1 p.2)
      (encProd encUnary encMat) (encProd encMat encIntBin) := by
  -- the bound on the numbers in all steps
  have hbig : ComputableInPolyTime
      (fun p : ℕ × List (List ℤ) => growthFactor p.1 (natAbsSum p.2) ^ p.1)
      (encProd encUnary encMat) encNat := by
    have hn : ComputableInPolyTime (fun p : ℕ × List (List ℤ) => p.1)
        (encProd encUnary encMat) encUnary := fst _ _
    have hn' : ComputableInPolyTime (fun p : ℕ × List (List ℤ) => p.1)
        (encProd encUnary encMat) encNat := unary_to_binary.comp hn
    have ha : ComputableInPolyTime (fun p : ℕ × List (List ℤ) => natAbsSum p.2)
        (encProd encUnary encMat) encNat := computableInPolyTime_natAbsSum.comp (snd _ _)
    have h1 := const (encIn := encProd encUnary encMat) (encOut := encNat) 1
    unfold growthFactor
    exact binary_pow' (binary_mul' (binary_add' (binary_mul' hn' (binary_mul' hn' ha)) h1)
      (binary_add' (binary_mul' hn' ha) h1)) hn
  have hsize : PolyBounded (fun p : ℕ × List (List ℤ) => (encProd encUnary encMat p).length)
      fun p => (growthFactor p.1 (natAbsSum p.2) ^ p.1).size := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using hbig.polyBounded_length
  have hn : PolyBounded (fun p : ℕ × List (List ℤ) => (encProd encUnary encMat p).length)
      fun p => p.1 := (fst encUnary encMat).polyBounded
  have hpos : ∀ n a, 1 ≤ growthFactor n a := fun n a =>
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  refine (foldlWith_spec (par := id) (step := fun p s j => leVerrierStepL p.1 p.2 s j)
    (encP := encProd encUnary encMat) (encA := encUnary) (encL := encList encUnary)
    (init := fun _ => ([], 1)) id' (ComputableInPolyTime.range.comp (fst _ _)) (const _)
    computableInPolyTime_leVerrierStepL
    (fun p l s => LeVerrierBound p.1 (growthFactor p.1 (natAbsSum p.2) ^ l.length) s)
    (fun p => ⟨by simp, by simp, by simp⟩) ?_
    (size := fun p => 2 * (p.1 * (2 * (p.1 * (2 *
      ((growthFactor p.1 (natAbsSum p.2) ^ p.1).size + 1) + 1)) + 1)) + 1 +
      ((growthFactor p.1 (natAbsSum p.2) ^ p.1).size + 1)) ?_ ?_).1
  · intro p l s j _ hs
    rw [List.length_append, List.length_singleton, pow_succ, Nat.mul_comm]
    exact hs.step le_rfl j
  · have c := fun m : ℕ => PolyBounded.const
      (size := fun p : ℕ × List (List ℤ) => (encProd encUnary encMat p).length) m
    exact (((c 2).mul (hn.mul (((c 2).mul (hn.mul (((c 2).mul (hsize.add (c 1))).add (c 1)))).add
      (c 1)))).add (c 1)).add (hsize.add (c 1))
  · intro p l s hl hs
    have hlen : l.length ≤ p.1 := by simpa using hl.length_le
    have hle := Nat.pow_le_pow_right (hpos p.1 (natAbsSum p.2)) hlen
    exact length_enc_leVerrierBound_le ⟨hs.1, fun r hr => ⟨(hs.2.1 r hr).1, fun v hv =>
      ((hs.2.1 r hr).2 v hv).trans hle⟩, hs.2.2.trans hle⟩

end LeVerrier

/-! ### The path -/

section Path

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The encoding of an input: the rows in signed binary, and `k` in binary. -/
abbrev encInput : Input ↪ List Bool := encProd encMat encNat

@[fun_prop]
theorem computableInPolyTime_invL {n : γ → ℕ} {A : γ → List (List ℤ)}
    (hn : ComputableInPolyTime n encIn encUnary) (hA : ComputableInPolyTime A encIn encMat) :
    ComputableInPolyTime (fun x => invL (n x) (A x)) encIn (encProd encMat encIntBin) := by
  have h : ComputableInPolyTime (fun p : List (List ℤ) × ℤ => (p.1, -p.2))
      (encProd encMat encIntBin) (encProd encMat encIntBin) :=
    (fst _ _).prod (intBin_neg.comp (snd _ _))
  exact h.comp (computableInPolyTime_leVerrierL.comp (hn.prod hA))

@[fun_prop]
theorem computableInPolyTime_size : ComputableInPolyTime size encInput encUnary :=
  (length_list _).comp (fst _ _)

theorem computableInPolyTime_size_binary : ComputableInPolyTime size encInput encNat :=
  unary_to_binary.comp computableInPolyTime_size

@[fun_prop]
theorem computableInPolyTime_scale : ComputableInPolyTime scale encInput encNat := by
  have h : ComputableInPolyTime absSum encInput encNat :=
    computableInPolyTime_natAbsSum.comp (fst _ _)
  unfold scale
  exact binary_add' (binary_mul' (binary_mul' (const 8) computableInPolyTime_size_binary)
    (snd _ _)) (binary_mul' (const 4) h)

@[fun_prop]
theorem computableInPolyTime_den : ComputableInPolyTime den encInput encNat := by
  unfold den
  exact binary_mul' (binary_mul' (const 8) computableInPolyTime_size_binary)
    computableInPolyTime_scale

@[fun_prop]
theorem computableInPolyTime_goal : ComputableInPolyTime goal encInput encNat := by
  unfold goal
  exact binary_mul' (binary_mul' (binary_mul' (const 2) computableInPolyTime_size_binary)
    (snd _ _)) computableInPolyTime_den

@[fun_prop]
theorem computableInPolyTime_bound : ComputableInPolyTime bound encInput encNat := by
  unfold bound
  exact binary_mul' (binary_mul' (binary_mul' (const 4) computableInPolyTime_size_binary)
    computableInPolyTime_scale) computableInPolyTime_den

theorem computableInPolyTime_rounds : ComputableInPolyTime rounds encInput encUnary := by
  have h : ComputableInPolyTime (fun x : Input => 2 * size x * x.2 * scale x) encInput encNat :=
    binary_mul' (binary_mul' (binary_mul' (const 2) computableInPolyTime_size_binary) (snd _ _))
      computableInPolyTime_scale
  unfold rounds
  exact unary_mul' (unary_mul' (const 16) computableInPolyTime_size) (binary_size.comp h)

/-- The encoding of an input with a point of the path. -/
abbrev encState : ℕ × List ℤ ↪ List Bool := encProd encNat encVec

/-- The encoding of the data of a Newton step. -/
abbrev encNewton : (List (List ℤ) × ℤ) × ℤ × List ℤ ↪ List Bool :=
  encProd (encProd encMat encIntBin) (encProd encIntBin encVec)

theorem computableInPolyTime_slackL :
    ComputableInPolyTime (fun p : Input × List ℤ => slackL p.1 p.2) (encProd encInput encVec)
      encMat := by
  unfold slackL
  fun_prop

theorem computableInPolyTime_newtonL :
    ComputableInPolyTime (fun p : Input × ℕ × List ℤ => newtonL p.1 p.2.1 p.2.2)
      (encProd encInput encState) encNewton := by
  have hx : ComputableInPolyTime (fun p : Input × ℕ × List ℤ => p.1)
      (encProd encInput encState) encInput := fst _ _
  have hZ : ComputableInPolyTime (fun p : Input × ℕ × List ℤ => p.2.2)
      (encProd encInput encState) encVec := (snd _ _).comp (snd _ _)
  refine computableInPolyTime_bind (encB := encProd encMat encIntBin)
    (g := fun p : Input × ℕ × List ℤ => invL (size p.1) (slackL p.1 p.2.2))
    (f := fun p w => (w, (invL (size p.1) (sqL (size p.1) w.1)).2,
      (List.range (size p.1)).map fun i => sumTo (size p.1) fun j =>
        ent (invL (size p.1) (sqL (size p.1) w.1)).1 i j *
          ((den p.1 : ℤ) * den p.1 * ent w.1 j j - p.2.1 * w.2))) ?_ ?_
  · exact computableInPolyTime_invL (computableInPolyTime_size.comp hx)
      (computableInPolyTime_slackL.comp (hx.prod hZ))
  · unfold sqL
    fun_prop

theorem computableInPolyTime_nextParam :
    ComputableInPolyTime (fun p : Input × ℕ => nextParam p.1 p.2) (encProd encInput encNat)
      encNat := by
  have hn : ComputableInPolyTime (fun p : Input × ℕ => 8 * size p.1) (encProd encInput encNat)
      encNat := binary_mul' (const 8) (computableInPolyTime_size_binary.comp (fst _ _))
  have hG : ComputableInPolyTime (fun p : Input × ℕ => goal p.1) (encProd encInput encNat)
      encNat := computableInPolyTime_goal.comp (fst _ _)
  have h : ComputableInPolyTime (fun p : Input × ℕ => p.2 + p.2 / (8 * size p.1))
      (encProd encInput encNat) encNat := binary_add' (snd _ _) (binary_div' (snd _ _) hn)
  unfold nextParam
  exact ite_decide (binary_le' hG h) hG h

@[fun_prop]
theorem computableInPolyTime_clamp {x : γ → Input} {v : γ → ℤ}
    (hx : ComputableInPolyTime x encIn encInput) (hv : ComputableInPolyTime v encIn encIntBin) :
    ComputableInPolyTime (fun p => clamp (x p) (v p)) encIn encIntBin := by
  unfold clamp
  exact ite_decide (binary_le' (intBin_natAbs.comp hv) (computableInPolyTime_bound.comp hx)) hv
    (const 0)

theorem computableInPolyTime_nextPoint :
    ComputableInPolyTime (fun p : Input × ℕ × List ℤ => nextPoint p.1 p.2.1 p.2.2)
      (encProd encInput encState) encVec := by
  refine computableInPolyTime_bind (encB := encNewton)
    (f := fun (p : Input × ℕ × List ℤ) w => (List.range (size p.1)).map fun i => clamp p.1
      (p.2.2.getD i 0 + (w.1.2 * w.2.2.getD i 0).tdiv ((den p.1 : ℤ) * den p.1 * w.2.1)))
    computableInPolyTime_newtonL ?_
  fun_prop

theorem computableInPolyTime_step :
    ComputableInPolyTime (fun p : Input × ℕ × List ℤ => step p.1 p.2)
      (encProd encInput encState) encState := by
  have hx : ComputableInPolyTime (fun p : Input × ℕ × List ℤ => p.1)
      (encProd encInput encState) encInput := fst _ _
  have hZ : ComputableInPolyTime (fun p : Input × ℕ × List ℤ => p.2.2)
      (encProd encInput encState) encVec := (snd _ _).comp (snd _ _)
  have hm : ComputableInPolyTime (fun p : Input × ℕ × List ℤ => nextParam p.1 p.2.1)
      (encProd encInput encState) encNat :=
    computableInPolyTime_nextParam.comp (hx.prod ((fst _ _).comp (snd _ _)))
  exact hm.prod (computableInPolyTime_nextPoint.comp (hx.prod (hm.prod hZ)))

theorem computableInPolyTime_start : ComputableInPolyTime start encInput encState := by
  have h1 : ComputableInPolyTime (fun x : Input => 8 * size x) encInput encNat :=
    binary_mul' (const 8) computableInPolyTime_size_binary
  have h2 : ComputableInPolyTime (fun x : Input => ((scale x * den x : ℕ) : ℤ)) encInput
      encIntBin := intBin_natCast.comp (binary_mul' computableInPolyTime_scale
        computableInPolyTime_den)
  exact h1.prod (computableInPolyTime_vec (f := fun x _ => ((scale x * den x : ℕ) : ℤ))
    computableInPolyTime_size (h2.comp (fst _ _)))

/-- The states of the path: the parameter and the coordinates are bounded. -/
def StateBound (x : Input) (s : ℕ × List ℤ) : Prop :=
  s.1 ≤ goal x + 8 * size x ∧ s.2.length ≤ size x ∧ ∀ v ∈ s.2, v.natAbs ≤ bound x

theorem stateBound_start (x : Input) : StateBound x (start x) := by
  refine ⟨Nat.le_add_left _ _, by simp [start], fun v hv => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
  have hn : 1 ≤ size x := by
    have := List.mem_range.1 hi
    omega
  rw [Int.natAbs_natCast, bound, Nat.mul_assoc]
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem natAbs_clamp_le (x : Input) (v : ℤ) : (clamp x v).natAbs ≤ bound x := by
  unfold clamp
  split_ifs with h
  · exact h
  · simp

theorem nextParam_le (x : Input) (m : ℕ) : nextParam x m ≤ goal x := by
  unfold nextParam
  split_ifs with h
  · exact le_rfl
  · omega

theorem stateBound_step (x : Input) (s : ℕ × List ℤ) : StateBound x (step x s) := by
  refine ⟨(nextParam_le x s.1).trans (Nat.le_add_right _ _), by simp [step, nextPoint],
    fun v hv => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
  exact natAbs_clamp_le x _

theorem length_encState_le {x : Input} {s : ℕ × List ℤ} (h : StateBound x s) :
    (encState s).length ≤ 2 * (goal x + 8 * size x).size + 1 +
      size x * (2 * ((bound x).size + 1) + 1) := by
  rw [length_encProd]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ?_) 1) ?_
  · simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size h.1
  · refine length_encList_le_mul _ h.2.1 fun v hv => ?_
    rw [length_encIntBin]
    exact Nat.add_le_add_right (Nat.size_le_size (h.2.2 v hv)) 1

/-- **The path is computed in polynomial time.** -/
theorem computableInPolyTime_run : ComputableInPolyTime run encInput encState := by
  have hsize : ∀ {f : Input → ℕ}, ComputableInPolyTime f encInput encNat →
      PolyBounded (fun x => (encInput x).length) fun x => (f x).size := fun hf => by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using hf.polyBounded_length
  have hn : PolyBounded (fun x => (encInput x).length) size :=
    computableInPolyTime_size.polyBounded
  have h1 : ComputableInPolyTime (fun x : Input => goal x + 8 * size x) encInput encNat :=
    binary_add' computableInPolyTime_goal
      (binary_mul' (const 8) computableInPolyTime_size_binary)
  have c := fun m : ℕ => PolyBounded.const (size := fun x => (encInput x).length) m
  exact (iterateWith_spec (step := step) id' computableInPolyTime_rounds
    computableInPolyTime_start computableInPolyTime_step (fun x _ s => StateBound x s)
    stateBound_start (fun x _ s _ _ => stateBound_step x s)
    ((((c 2).mul (hsize h1)).add (c 1)).add
      (hn.mul (((c 2).mul ((hsize computableInPolyTime_bound).add (c 1))).add (c 1))))
    (fun x _ s _ hs => length_encState_le hs)).1

theorem computableInPolyTime_primalL :
    ComputableInPolyTime (fun p : Input × ℕ × List ℤ => primalL p.1 p.2)
      (encProd encInput encState) (encProd encMat encNat) := by
  refine computableInPolyTime_bind (encB := encNewton)
    (g := fun p : Input × ℕ × List ℤ => newtonL p.1 p.2.1 p.2.2)
    (f := fun (p : Input × ℕ × List ℤ) w =>
      (tab (size p.1) fun i j => ((p.2.1 : ℤ) * w.1.2 * w.2.1).sign *
        ((den p.1 : ℤ) * den p.1 * w.2.1 * ent w.1.1 i j -
          sumTo (size p.1) fun l => ent w.1.1 i l * w.2.2.getD l 0 * ent w.1.1 l j),
        if (p.2.1 : ℤ) * w.1.2 * w.2.1 = 0 then 1 else ((p.2.1 : ℤ) * w.1.2 * w.2.1).natAbs))
    computableInPolyTime_newtonL ?_
  fun_prop

/-- **The algorithm runs in polynomial time**, for `B` in signed binary and `k` in binary. -/
theorem computableInPolyTime_approx :
    ComputableInPolyTime approx encInput (encProd encMat encNat) :=
  computableInPolyTime_bind (f := fun x s => primalL x s) computableInPolyTime_run
    computableInPolyTime_primalL

end Path

end ElliptopeSDP
