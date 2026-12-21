module

public import Complexity.ElliptopeSDP.Algorithm
public import Complexity.ElliptopeSDP.FaddeevLeVerrier
public import Complexity.ElliptopeSDP.LogBarrier
public import Mathlib.Analysis.Matrix.Order

/-!
# The integer computation of the Newton step

The lists of integers of the algorithm, read as matrices: the method of Faddeev and LeVerrier on
lists gives the inverse of the slack `S = diag(Z / Q) - B` and of the entrywise square of `S⁻¹`,
the quotients computed from them are the coordinates of the Newton step, and the output is the
primal prediction.

## Main definitions

* `ElliptopeSDP.toMat n M`: the `n × n` matrix with rows `M`.
* `ElliptopeSDP.slack n x Z`: the slack `diag(Z / Q) - B`.
* `ElliptopeSDP.newtonDir n x m Z`: the Newton step at the point `Z / Q` for the parameter `m / Q`.

## Main results

* `ElliptopeSDP.toMat_mul_invL`: the inverse of a matrix of integers.
* `ElliptopeSDP.newtonDir_spec`: the equations of the Newton step.
* `ElliptopeSDP.primalL_eq`: the output is the primal prediction.
-/

@[expose] public section

namespace ElliptopeSDP

open Matrix Finset

/-- The `n × n` matrix with rows `M`. -/
def toMat (n : ℕ) (M : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ := of fun i j => ent M i j

@[simp]
theorem toMat_apply (n : ℕ) (M : List (List ℤ)) (i j : Fin n) : toMat n M i j = ent M i j := rfl

theorem toMat_tab (n : ℕ) (f : ℕ → ℕ → ℤ) : toMat n (tab n f) = of fun i j : Fin n => f i j := by
  ext i j
  rw [toMat_apply, ent_tab i.isLt j.isLt, of_apply]

theorem toMat_nil (n : ℕ) : toMat n [] = 0 := by
  ext i j
  simp [ent]

theorem toMat_leVerrierStepL (n : ℕ) (A : List (List ℤ)) (s : List (List ℤ) × ℤ) (j : ℕ) :
    (toMat n (leVerrierStepL n A s j).1, (leVerrierStepL n A s j).2) =
      leVerrierStep (toMat n A) (toMat n s.1, s.2) j := by
  have h : toMat n (leVerrierStepL n A s j).1 = toMat n A * toMat n s.1 + s.2 • 1 := by
    rw [leVerrierStepL, toMat_tab]
    ext i l
    rw [of_apply, sumTo_eq, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [toMat_apply, Fin.val_inj]
  refine Prod.ext h ?_
  rw [leVerrierStep, ← h, leVerrierStepL]
  simp only
  congr 2
  rw [sumTo_eq, trace]
  refine sum_congr rfl fun i _ => ?_
  rw [sumTo_eq, diag_apply, Matrix.mul_apply]
  rfl

theorem toMat_leVerrierL (n : ℕ) (A : List (List ℤ)) :
    (toMat n (leVerrierL n A).1, (leVerrierL n A).2) = leVerrier (toMat n A) n := by
  have h := List.foldl_hom (fun s : List (List ℤ) × ℤ => (toMat n s.1, s.2))
    (g₁ := leVerrierStepL n A) (g₂ := leVerrierStep (toMat n A)) (l := List.range n)
    (init := ([], 1)) (fun s j => (toMat_leVerrierStepL n A s j).symm)
  rw [toMat_nil] at h
  exact h.symm

/-- The pair `(N, D)` of `invL` satisfies `A N = D`. -/
theorem toMat_mul_invL (n : ℕ) (A : List (List ℤ)) :
    toMat n A * toMat n (invL n A).1 = (invL n A).2 • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  have h := mul_leVerrier (toMat n A)
  rw [Fintype.card_fin, ← toMat_leVerrierL] at h
  exact h

theorem invL_ne_zero {n : ℕ} {A : List (List ℤ)} (hA : (toMat n A).det ≠ 0) :
    (invL n A).2 ≠ 0 := by
  have h := leVerrier_ne_zero hA
  rw [Fintype.card_fin, ← toMat_leVerrierL] at h
  exact neg_ne_zero.2 h

/-- The matrix of integers read in the real numbers. -/
def realMat (n : ℕ) (M : List (List ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  (toMat n M).map (Int.cast : ℤ → ℝ)

theorem realMat_apply (n : ℕ) (M : List (List ℤ)) (i j : Fin n) :
    realMat n M i j = (ent M i j : ℝ) := rfl

/-- The pair `(N, D)` of `invL` satisfies `A N = D` in the real numbers. -/
theorem realMat_mul_invL (n : ℕ) (A : List (List ℤ)) :
    realMat n A * realMat n (invL n A).1 =
      ((invL n A).2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  have h := congrFun (congrFun (toMat_mul_invL n A) i) j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h ⊢
  simp only [realMat_apply, toMat_apply] at h ⊢
  exact_mod_cast h

/-- The inverse of a real matrix that is an integer matrix up to a factor. -/
theorem inv_eq_of_realMat {n : ℕ} {A : List (List ℤ)} {S : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hc : c ≠ 0) (hA : realMat n A = c • S) (hS : S.det ≠ 0) :
    (invL n A).2 ≠ 0 ∧ S⁻¹ = (c / (invL n A).2) • realMat n (invL n A).1 := by
  have hdet : (toMat n A).det ≠ 0 := by
    intro h
    have h1 : (realMat n A).det = ((toMat n A).det : ℝ) :=
      ((Int.castRingHom ℝ).map_det (toMat n A)).symm
    rw [h, Int.cast_zero, hA, det_smul] at h1
    exact (mul_ne_zero (pow_ne_zero _ hc) hS) h1
  have hD := invL_ne_zero hdet
  have hD' : ((invL n A).2 : ℝ) ≠ 0 := by exact_mod_cast hD
  refine ⟨hD, inv_eq_right_inv ?_⟩
  have h := realMat_mul_invL n A
  rw [hA, Matrix.smul_mul] at h
  rw [Matrix.mul_smul, div_eq_inv_mul, ← smul_smul, h, smul_smul, inv_mul_cancel₀ hD', one_smul]

/-! ### The slack and the Newton step -/

section Newton

variable (n : ℕ) (x : Input)

/-- The matrix `B` of an input. -/
abbrev matB : Matrix (Fin n) (Fin n) ℝ := realMat n x.1

/-- The point `Z / Q`. -/
noncomputable def point (Z : List ℤ) : Fin n → ℝ := fun i => (Z.getD i 0 : ℝ) / den x

/-- The slack `diag(Z / Q) - B`. -/
noncomputable def slack (Z : List ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (point n x Z) - matB n x

/-- The Newton step computed by the algorithm. -/
noncomputable def newtonDir (m : ℕ) (Z : List ℤ) : Fin n → ℝ := fun i =>
  ((newtonL x m Z).1.2 * (newtonL x m Z).2.2.getD i 0 : ℝ) /
    ((den x : ℝ) ^ 3 * (newtonL x m Z).2.1)

variable {n x}

theorem realMat_slackL (hn : size x = n) (hQ : den x ≠ 0) (Z : List ℤ) :
    realMat n (slackL x Z) = (den x : ℝ) • slack n x Z := by
  have hQ' : (den x : ℝ) ≠ 0 := by exact_mod_cast hQ
  subst hn
  ext i j
  rw [realMat_apply, slackL, ent_tab i.isLt j.isLt, Matrix.smul_apply, slack, Matrix.sub_apply,
    diagonal_apply, matB, realMat_apply, point]
  simp only [Fin.val_inj]
  split_ifs with h
  · push_cast
    rw [smul_eq_mul, mul_sub, mul_div_cancel₀ _ hQ']
  · push_cast
    rw [smul_eq_mul]
    ring

/-- The inverse of the slack, from the data of the Newton step. -/
theorem slack_inv (hn : size x = n) (hQ : den x ≠ 0) {Z : List ℤ} (hS : (slack n x Z).PosDef)
    (m : ℕ) : (newtonL x m Z).1.2 ≠ 0 ∧ ∀ i j, (slack n x Z)⁻¹ i j =
      (den x : ℝ) / (newtonL x m Z).1.2 * (ent (newtonL x m Z).1.1 i j : ℤ) := by
  have hQ' : (den x : ℝ) ≠ 0 := by exact_mod_cast hQ
  have h := inv_eq_of_realMat hQ' (realMat_slackL hn hQ Z) hS.det_pos.ne'
  have e : (newtonL x m Z).1 = invL n (slackL x Z) := by rw [newtonL, hn]
  rw [e]
  refine ⟨h.1, fun i j => ?_⟩
  rw [h.2]
  rfl

/-- The equations of the Newton step at the point `Z / Q` for the parameter `m / Q`. -/
theorem newtonDir_spec (hn : size x = n) (hQ : den x ≠ 0) {Z : List ℤ}
    (hS : (slack n x Z).PosDef) (m : ℕ) : (newtonL x m Z).2.1 ≠ 0 ∧ ∀ i,
      ∑ j, (slack n x Z)⁻¹ i j ^ 2 * newtonDir n x m Z j =
        (slack n x Z)⁻¹ i i - (m : ℝ) / den x := by
  have hQ' : (den x : ℝ) ≠ 0 := by exact_mod_cast hQ
  obtain ⟨hD, hW⟩ := slack_inv hn hQ hS m
  set w := newtonL x m Z with hw
  have hD' : (w.1.2 : ℝ) ≠ 0 := by exact_mod_cast hD
  have hr : w.2.1 = (invL n (sqL n w.1.1)).2 := by rw [hw, newtonL, hn]
  -- the entrywise square of the inverse
  have hK : realMat n (sqL n w.1.1) =
      ((w.1.2 : ℝ) / den x) ^ 2 • ((slack n x Z)⁻¹ ⊙ (slack n x Z)⁻¹) := by
    ext i j
    rw [realMat_apply, sqL, ent_tab i.isLt j.isLt, Matrix.smul_apply, hadamard_apply, hW,
      smul_eq_mul]
    push_cast
    field_simp
  obtain ⟨hD2, -⟩ := inv_eq_of_realMat (pow_ne_zero 2 (div_ne_zero hD' hQ')) hK
    (hS.inv.hadamard hS.inv).det_pos.ne'
  have hD2' : (w.2.1 : ℝ) ≠ 0 := by rw [hr]; exact_mod_cast hD2
  refine ⟨by rw [hr]; exact hD2, fun i => ?_⟩
  have hmul := toMat_mul_invL n (sqL n w.1.1)
  set v : Fin n → ℤ := fun j => (den x : ℤ) * den x * ent w.1.1 j j - m * w.1.2 with hv
  have hu : ∀ j : Fin n, w.2.2.getD j 0 =
      ∑ l : Fin n, toMat n (invL n (sqL n w.1.1)).1 j l * v l := fun j => by
    have e : w.2.2 = (List.range n).map fun i => sumTo n fun j =>
        ent (invL n (sqL n w.1.1)).1 i j *
          ((den x : ℤ) * den x * ent w.1.1 j j - m * w.1.2) := by rw [hw, newtonL, hn]
    rw [e, getD_map_range j.isLt, sumTo_eq]
    rfl
  -- the equations over the integers
  have hint : ∑ j : Fin n, ent w.1.1 i j * ent w.1.1 i j * w.2.2.getD j 0 = w.2.1 * v i := by
    have h := congrFun (congrArg (fun M => M *ᵥ v) hmul) i
    simp only [← mulVec_mulVec, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at h
    rw [hr, ← h, mulVec, dotProduct]
    refine sum_congr rfl fun j _ => ?_
    rw [toMat_apply, sqL, ent_tab i.isLt j.isLt, hu j]
    rfl
  have hreal : ∑ j : Fin n, (ent w.1.1 i j : ℝ) * ent w.1.1 i j * w.2.2.getD j 0 =
      w.2.1 * v i := by exact_mod_cast hint
  calc ∑ j, (slack n x Z)⁻¹ i j ^ 2 * newtonDir n x m Z j
      = ∑ j : Fin n, ((den x : ℝ) * w.1.2 * w.2.1)⁻¹ *
          ((ent w.1.1 i j : ℝ) * ent w.1.1 i j * w.2.2.getD j 0) := by
        refine sum_congr rfl fun j _ => ?_
        rw [hW, newtonDir, ← hw]
        field_simp
    _ = ((den x : ℝ) * w.1.2 * w.2.1)⁻¹ * (w.2.1 * v i) := by rw [← mul_sum, hreal]
    _ = _ := by
        rw [hW, hv]
        push_cast
        field_simp

/-- **The output of the algorithm is the primal prediction** at the point `Z / Q` for the parameter
`m / Q`. -/
theorem primalL_eq (hn : size x = n) (hQ : den x ≠ 0) {m : ℕ} (hm : m ≠ 0) {Z : List ℤ}
    (hS : (slack n x Z).PosDef) (i j : Fin n) :
    (ent (primalL x (m, Z)).1 i j : ℝ) / (primalL x (m, Z)).2 =
      primal (slack n x Z) ((m : ℝ) / den x) (newtonDir n x m Z) i j := by
  have hQ' : (den x : ℝ) ≠ 0 := by exact_mod_cast hQ
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  obtain ⟨hD, hW⟩ := slack_inv hn hQ hS m
  obtain ⟨hD2, -⟩ := newtonDir_spec hn hQ hS m
  have hD' : ((newtonL x m Z).1.2 : ℝ) ≠ 0 := by exact_mod_cast hD
  have hD2' : ((newtonL x m Z).2.1 : ℝ) ≠ 0 := by exact_mod_cast hD2
  have hmul : (((slack n x Z)⁻¹ * diagonal (newtonDir n x m Z) * (slack n x Z)⁻¹) i j) =
      ∑ l, (slack n x Z)⁻¹ i l * newtonDir n x m Z l * (slack n x Z)⁻¹ l j := by
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun l _ => by rw [mul_diagonal]
  rw [primal, Matrix.smul_apply, Matrix.sub_apply, hmul, primalL]
  simp only [hW, newtonDir]
  set w := newtonL x m Z with hw
  rw [hn, ent_tab i.isLt j.isLt, sumTo_eq]
  set e : ℤ := (m : ℤ) * w.1.2 * w.2.1 with he
  have he0 : (e : ℝ) ≠ 0 := by
    rw [he]; push_cast; exact mul_ne_zero (mul_ne_zero hm' hD') hD2'
  rw [ite_eq_right (by exact_mod_cast he0 : e ≠ 0)]
  have hsign : ∀ v : ℝ, (e.sign : ℝ) * v / (e.natAbs : ℝ) = v / e := fun v => by
    have h1 : (e.sign : ℝ) * (e.natAbs : ℝ) = e := by
      rw [← Int.cast_natCast (R := ℝ) e.natAbs, ← Int.cast_mul, Int.sign_mul_natAbs]
    have h2 : (e.natAbs : ℝ) ≠ 0 := fun h => he0 (by rw [← h1, h, mul_zero])
    have h3 : (e.sign : ℝ) * e.sign = 1 := by
      have : e.sign * e.sign = 1 := by
        have : e ≠ 0 := by exact_mod_cast he0
        rcases lt_or_gt_of_ne this with h | h
        · rw [Int.sign_eq_neg_one_of_neg h]; rfl
        · rw [Int.sign_eq_one_of_pos h]; rfl
      exact_mod_cast this
    rw [div_eq_div_iff h2 he0, ← h1]
    linear_combination (v * (e.natAbs : ℝ)) * h3
  rw [Int.cast_mul, hsign, he]
  push_cast
  rw [smul_eq_mul, sub_div, mul_sub, mul_sum, sum_div]
  congr 1
  · field_simp
  · refine sum_congr rfl fun l _ => ?_
    field_simp

end Newton

end ElliptopeSDP
