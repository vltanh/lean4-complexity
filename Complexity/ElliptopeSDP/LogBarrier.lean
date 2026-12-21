module

public import Complexity.ElliptopeSDP.Defs
public import Complexity.ElliptopeSDP.Diagonalization
public import Mathlib.Analysis.Real.Sqrt

/-!
# The central path of the dual of the elliptope program

The dual of maximizing `tr (B X)` over the elliptope is to minimize `∑ i, z i` over the diagonals
`z` for which the slack `S = diag(z) - B` is positive semidefinite. A logarithmic barrier method
follows the minimizers of `t ∑ i, z i - log det S`, for a parameter `t` that grows.

The facts of this paragraph are background, which no lemma of the package states. The gradient of
the barrier function is `t - W i i`, for `W = S⁻¹`, and its Hessian is `W i j ^ 2`, the matrix of
the form `sqForm W`. At the minimizer the diagonal entries of `W` are `t`, so `W / t` belongs to the
elliptope, and its duality gap is `n / t`. The Newton decrement is the norm of the gradient that is
dual to the Hessian. The definition `Centered S t lam` says that it is at most `lam`, as an
inequality for `W`, without derivatives.

Following the path with one Newton step for each increase of `t` is the method of Y. Nesterov and A.
Nemirovskii (*Interior-point polynomial algorithms in convex programming*, SIAM 1994, Section 3.2).
The matrix `W i j ^ 2` and the prediction `W - W diag(d) W` of the primal solution are those of the
dual scaling of S. J. Benson, Y. Ye and X. Zhang (*Solving large-scale sparse semidefinite programs
for combinatorial optimization*, SIAM J. Optim. 10 (2000) 443–461), as S. J. Benson and Y. Ye
describe it (*DSDP5: software for semidefinite programming*, 2005); their steps are controlled by a
potential function. The estimates are proved directly for this program: in the basis where `S` is
the identity and the step is diagonal, they are inequalities between sums of real numbers.

## Main definitions

* `ElliptopeSDP.Centered S t lam`: `S` is positive definite with Newton decrement at most `lam`.

## Main results

* `ElliptopeSDP.Centered.retarget`: the decrement after a change of `t`.
* `ElliptopeSDP.Centered.newton`: a Newton step squares the decrement.
* `ElliptopeSDP.Centered.perturb`: the decrement after a small change of `S`.
* `ElliptopeSDP.Centered.primal_mem_elliptope`, `ElliptopeSDP.Centered.trace_primal`: near the
  central path, the first-order prediction of `(S + diag(d))⁻¹ / t`, for the Newton step `d`,
  belongs to the elliptope and has duality gap at most `2 n / t`.
* `ElliptopeSDP.Centered.trace_le`: its value is within `2 n / t` of the maximum.
-/

@[expose] public section

namespace ElliptopeSDP

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `S` is positive definite, and its Newton decrement for the barrier function of parameter `t`
is at most `lam`: the vector `W i i - t`, for `W = S⁻¹`, has norm at most `lam` in the dual of the
norm `√(sqForm W z)`. -/
structure Centered (S : Matrix ι ι ℝ) (t lam : ℝ) : Prop where
  posDef : S.PosDef
  bound : ∀ z : ι → ℝ, |∑ i, z i * (S⁻¹ i i - t)| ≤ lam * √(sqForm S⁻¹ z)

theorem exists_basis {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∃ L : Matrix ι ι ℝ, Lᵀ * S * L = 1 := by
  obtain ⟨L, -, h, -⟩ := exists_diagonalization hS (isHermitian_zero (n := ι))
  exact ⟨L, h⟩

theorem sqForm_inv_nonneg {S : Matrix ι ι ℝ} (hS : S.PosDef) (z : ι → ℝ) :
    0 ≤ sqForm S⁻¹ z := by
  obtain ⟨L, hL⟩ := exists_basis hS
  rw [sqForm_inv hL]
  positivity

omit [DecidableEq ι] in
/-- The sum of the squares of the diagonal entries is at most that of all entries. -/
theorem sum_diag_sq_le (M : Matrix ι ι ℝ) : ∑ k, M k k ^ 2 ≤ ∑ k, ∑ l, M k l ^ 2 :=
  sum_le_sum fun k _ => single_le_sum (f := fun l => M k l ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ k)

omit [DecidableEq ι] in
/-- `|∑ i, u i * v i| ≤ √(∑ i, u i ^ 2) * √(∑ i, v i ^ 2)`. -/
theorem abs_sum_mul_le (u v : ι → ℝ) :
    |∑ i, u i * v i| ≤ √(∑ i, u i ^ 2) * √(∑ i, v i ^ 2) := by
  rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The trace of `diag(z) W` in terms of the norm of `z`. -/
theorem abs_sum_mul_inv_le {S : Matrix ι ι ℝ} (hS : S.PosDef) (z : ι → ℝ) :
    |∑ i, z i * S⁻¹ i i| ≤ √(Fintype.card ι) * √(sqForm S⁻¹ z) := by
  obtain ⟨L, hL⟩ := exists_basis hS
  rw [sum_mul_inv hL, sqForm_inv hL]
  have h := abs_sum_mul_le (fun _ : ι => (1 : ℝ)) fun k => (Lᵀ * diagonal z * L) k k
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sum_diag_sq_le _))
    (Real.sqrt_nonneg _))

/-- Changing the parameter from `t` to `t'`, with `|t' - t| ≤ η t`, adds at most `η (√n + lam)` to
the Newton decrement. -/
theorem Centered.retarget {S : Matrix ι ι ℝ} {t t' lam η : ℝ} (h : Centered S t lam) (ht : 0 < t)
    (hη : |t' - t| ≤ η * t) : Centered S t' (lam + η * (√(Fintype.card ι) + lam)) := by
  refine ⟨h.posDef, fun z => ?_⟩
  set s := √(sqForm S⁻¹ z) with hs
  have h1 := h.bound z
  have h2 := abs_sum_mul_inv_le h.posDef z
  rw [← hs] at h1 h2
  have h0 : 0 ≤ η := by
    by_contra hneg
    have := abs_nonneg (t' - t)
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) ht]
  have h3 : t * |∑ i, z i| ≤ (√(Fintype.card ι) + lam) * s := by
    have e : t * ∑ i, z i = ∑ i, z i * S⁻¹ i i - ∑ i, z i * (S⁻¹ i i - t) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have e' : t * |∑ i, z i| = |t * ∑ i, z i| := by rw [abs_mul, abs_of_pos ht]
    rw [e', e]
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add h2 h1)
  have e : ∑ i, z i * (S⁻¹ i i - t') =
      ∑ i, z i * (S⁻¹ i i - t) - (t' - t) * ∑ i, z i := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  calc _ ≤ |∑ i, z i * (S⁻¹ i i - t)| + |(t' - t) * ∑ i, z i| := abs_sub _ _
    _ ≤ lam * s + η * t * |∑ i, z i| := by
        rw [abs_mul]
        exact add_le_add h1 (mul_le_mul_of_nonneg_right hη (abs_nonneg _))
    _ ≤ lam * s + η * ((√(Fintype.card ι) + lam) * s) := by
        rw [mul_assoc]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 h0)
    _ = _ := by ring

theorem Centered.mono {S : Matrix ι ι ℝ} {t lam lam' : ℝ} (h : Centered S t lam)
    (hl : lam ≤ lam') : Centered S t lam' :=
  ⟨h.posDef, fun z => (h.bound z).trans (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _))⟩

omit [DecidableEq ι] in
/-- Each summand of a sum of squares with a small root is small. -/
theorem abs_le_sqrt_sum (a : ι → ℝ) (k : ι) : |a k| ≤ √(∑ i, a i ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => a i ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ k))

omit [DecidableEq ι] in
/-- `√(∑ i, a i ^ 4) ≤ ∑ i, a i ^ 2`. -/
theorem sqrt_sum_sq_sq_le (a : ι → ℝ) : √(∑ i, (a i ^ 2) ^ 2) ≤ ∑ i, a i ^ 2 := by
  refine Real.sqrt_le_iff.2 ⟨sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  exact sum_sq_le_sq_sum_of_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
/-- The entries `m k k / (1 + a k)` have at most the norm of `z` for `(S + E)⁻¹`. -/
theorem sum_diag_div_sq_le {a : ι → ℝ} (ha : ∀ k, 0 < 1 + a k) (M : Matrix ι ι ℝ) :
    ∑ k, ((1 + a k)⁻¹ * M k k) ^ 2 ≤ ∑ k, ∑ l, (1 + a k)⁻¹ * (1 + a l)⁻¹ * M k l ^ 2 := by
  refine sum_le_sum fun k _ => ?_
  refine le_trans (le_of_eq ?_) (single_le_sum
    (f := fun l => (1 + a k)⁻¹ * (1 + a l)⁻¹ * M k l ^ 2) (fun l _ => ?_) (mem_univ k))
  · ring
  · have := inv_pos.2 (ha k)
    have := inv_pos.2 (ha l)
    positivity

/-- The size of a Newton step in the basis where `S` is the identity: at most the decrement. -/
theorem Centered.step_le {S : Matrix ι ι ℝ} {t lam : ℝ} {d : ι → ℝ} (h : Centered S t lam)
    (hlam : 0 ≤ lam) (hd : ∀ i, ∑ j, S⁻¹ i j ^ 2 * d j = S⁻¹ i i - t) {L : Matrix ι ι ℝ} {a : ι → ℝ}
    (hL : Lᵀ * S * L = 1) (ha : Lᵀ * diagonal d * L = diagonal a) :
    √(∑ k, a k ^ 2) ≤ lam := by
  have hnorm : ∑ k, a k ^ 2 = sqForm S⁻¹ d := by
    rw [sqForm_inv hL, ha]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_eq_single k (fun l _ hl => by rw [diagonal_apply_ne' _ hl]; ring) (by simp),
      diagonal_apply_eq]
  have h1 := h.bound d
  have h2 : ∑ i, d i * (S⁻¹ i i - t) = sqForm S⁻¹ d := by
    rw [sqForm]
    refine sum_congr rfl fun i _ => ?_
    rw [← hd i, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [h2, abs_of_nonneg (sqForm_inv_nonneg h.posDef d), ← hnorm] at h1
  set r := √(∑ k, a k ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : ∑ k, a k ^ 2 = r ^ 2 := (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm
  rw [hr2] at h1
  by_contra hcon
  nlinarith

/-- **A Newton step squares the Newton decrement.** For the step `d` with
`∑ j, W i j ^ 2 * d j = W i i - t`. -/
theorem Centered.newton {S : Matrix ι ι ℝ} {t lam : ℝ} {d : ι → ℝ} (h : Centered S t lam)
    (hlam : 0 ≤ lam) (hlam1 : lam < 1) (hd : ∀ i, ∑ j, S⁻¹ i j ^ 2 * d j = S⁻¹ i i - t) :
    Centered (S + diagonal d) t (lam ^ 2) := by
  obtain ⟨L, a, hL, ha⟩ := exists_diagonalization h.posDef
    (isHermitian_diagonal d)
  have hle := h.step_le hlam hd hL ha
  have hpos : ∀ k, 0 < 1 + a k := fun k => by
    have := (abs_le_sqrt_sum a k).trans hle
    have := neg_abs_le (a k)
    linarith
  refine ⟨posDef_add hL ha hpos, fun z => ?_⟩
  set M := Lᵀ * diagonal z * L with hM
  -- the new gradient against `z`
  have hgrad : ∑ i, z i * ((S + diagonal d)⁻¹ i i - t) =
      ∑ k, a k ^ 2 * ((1 + a k)⁻¹ * M k k) := by
    have e1 : ∑ i, z i * (S + diagonal d)⁻¹ i i = ∑ k, (1 + a k)⁻¹ * M k k := by
      rw [inv_add_eq hL ha hpos, sum_mul_conj]
    have e2 : ∑ i, z i * S⁻¹ i i = ∑ k, M k k := sum_mul_inv hL z
    have e3 : ∑ i, z i * (S⁻¹ i i - t) = ∑ k, a k * M k k := by
      have hS := inv_eq hL
      calc ∑ i, z i * (S⁻¹ i i - t) = ∑ i, z i * (L * diagonal a * Lᵀ) i i := by
            refine sum_congr rfl fun i _ => ?_
            have : L * diagonal a * Lᵀ = S⁻¹ * diagonal d * S⁻¹ := by
              rw [← ha, hS]; simp only [Matrix.mul_assoc]
            rw [← hd i, this, Matrix.mul_apply]
            congr 1
            refine sum_congr rfl fun j _ => ?_
            have hsymm : S⁻¹ j i = S⁻¹ i j := by
              have := h.posDef.inv.isHermitian.apply i j
              simpa using this
            rw [mul_diagonal, hsymm]
            ring
        _ = _ := sum_mul_conj L a z
    have e4 : ∑ i, z i * ((S + diagonal d)⁻¹ i i - t) =
        ∑ i, z i * (S + diagonal d)⁻¹ i i - ∑ i, z i * S⁻¹ i i + ∑ i, z i * (S⁻¹ i i - t) := by
      rw [← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e4, e1, e2, e3, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have := (hpos k).ne'
    field_simp
    ring
  rw [hgrad, inv_add_eq hL ha hpos, sqForm_conj]
  refine (abs_sum_mul_le _ _).trans (mul_le_mul ?_
    (Real.sqrt_le_sqrt (sum_diag_div_sq_le hpos M)) (Real.sqrt_nonneg _) (sq_nonneg _))
  refine (sqrt_sum_sq_sq_le a).trans ?_
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rwa [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at this

/-- The trace of the square of `W E`, in the common basis. -/
theorem sum_sq_eq_trace {S E L : Matrix ι ι ℝ} {a : ι → ℝ} (hL : Lᵀ * S * L = 1)
    (ha : Lᵀ * E * L = diagonal a) : ∑ k, a k ^ 2 = trace (S⁻¹ * E * (S⁻¹ * E)) := by
  calc ∑ k, a k ^ 2 = trace (diagonal a * diagonal a) := by
        rw [diagonal_mul_diagonal, trace_diagonal]
        exact sum_congr rfl fun k _ => sq (a k)
    _ = trace (Lᵀ * (E * L * Lᵀ * E * L)) := by
        rw [← ha]; simp only [Matrix.mul_assoc]
    _ = trace (E * L * Lᵀ * E * L * Lᵀ) := trace_mul_comm _ _
    _ = trace (E * (S⁻¹ * E * S⁻¹)) := by rw [inv_eq hL]; simp only [Matrix.mul_assoc]
    _ = trace (S⁻¹ * E * S⁻¹ * E) := trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Adding a symmetric `E` with `tr (W E W E) ≤ ρ ^ 2` changes the decrement from `lam` to at most
`(1 + ρ) lam + ρ`. -/
theorem Centered.perturb {S E : Matrix ι ι ℝ} {t lam ρ : ℝ} (h : Centered S t lam)
    (hlam : 0 ≤ lam) (hE : E.IsHermitian) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htr : trace (S⁻¹ * E * (S⁻¹ * E)) ≤ ρ ^ 2) : Centered (S + E) t ((1 + ρ) * lam + ρ) := by
  obtain ⟨L, a, hL, ha⟩ := exists_diagonalization h.posDef hE
  have hle : √(∑ k, a k ^ 2) ≤ ρ := by
    rw [sum_sq_eq_trace hL ha]
    exact Real.sqrt_le_iff.2 ⟨hρ, htr⟩
  have habs : ∀ k, |a k| ≤ ρ := fun k => (abs_le_sqrt_sum a k).trans hle
  have hpos : ∀ k, 0 < 1 + a k := fun k => by
    have := habs k
    have := neg_abs_le (a k)
    linarith
  refine ⟨posDef_add hL ha hpos, fun z => ?_⟩
  set M := Lᵀ * diagonal z * L with hM
  set s := √(sqForm (S + E)⁻¹ z) with hs
  have hform : sqForm (S + E)⁻¹ z = ∑ k, ∑ l, (1 + a k)⁻¹ * (1 + a l)⁻¹ * M k l ^ 2 := by
    rw [inv_add_eq hL ha hpos, sqForm_conj]
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  -- the norm for `S` against the norm for `S + E`
  have hcmp : √(sqForm S⁻¹ z) ≤ (1 + ρ) * s := by
    rw [hs, ← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 1 + ρ), ← Real.sqrt_mul (sq_nonneg _), hform,
      sqForm_inv hL]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun l _ => ?_
    have hk : 1 ≤ (1 + ρ) * (1 + a k)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (hpos k)]
      linarith [habs k, le_abs_self (a k)]
    have hl : 1 ≤ (1 + ρ) * (1 + a l)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (hpos l)]
      linarith [habs l, le_abs_self (a l)]
    calc M k l ^ 2 = 1 * 1 * M k l ^ 2 := by ring
      _ ≤ ((1 + ρ) * (1 + a k)⁻¹) * ((1 + ρ) * (1 + a l)⁻¹) * M k l ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hk hl zero_le_one (zero_le_one.trans hk))
            (sq_nonneg _)
      _ = _ := by ring
  have hdiff : |∑ i, z i * (S + E)⁻¹ i i - ∑ i, z i * S⁻¹ i i| ≤ ρ * s := by
    have e : ∑ i, z i * (S + E)⁻¹ i i - ∑ i, z i * S⁻¹ i i =
        ∑ k, (-a k) * ((1 + a k)⁻¹ * M k k) := by
      rw [inv_add_eq hL ha hpos, sum_mul_conj, sum_mul_inv hL, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      have := (hpos k).ne'
      field_simp
      ring
    rw [e, hs, hform]
    refine (abs_sum_mul_le _ _).trans (mul_le_mul ?_
      (Real.sqrt_le_sqrt (sum_diag_div_sq_le hpos M)) (Real.sqrt_nonneg _) hρ)
    simpa using hle
  have e : ∑ i, z i * ((S + E)⁻¹ i i - t) =
      ∑ i, z i * (S⁻¹ i i - t) + (∑ i, z i * (S + E)⁻¹ i i - ∑ i, z i * S⁻¹ i i) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ lam * ((1 + ρ) * s) + ρ * s :=
        add_le_add ((h.bound z).trans (mul_le_mul_of_nonneg_left hcmp hlam)) hdiff
    _ = _ := by ring

/-- The diagonal entries of the inverse of a centered matrix are close to `t`. -/
theorem Centered.abs_diag_sub_le {S : Matrix ι ι ℝ} {t lam : ℝ} (h : Centered S t lam) (i : ι) :
    |S⁻¹ i i - t| ≤ lam * S⁻¹ i i := by
  have hb := h.bound (Pi.single i 1)
  have h1 : ∑ j, (Pi.single i 1 : ι → ℝ) j * (S⁻¹ j j - t) = S⁻¹ i i - t := by
    rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have h2 : sqForm S⁻¹ (Pi.single i 1) = S⁻¹ i i ^ 2 := by
    rw [sqForm, sum_eq_single i (fun j _ hj => by simp [hj]) (by simp),
      sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have hnn : 0 ≤ S⁻¹ i i := h.posDef.inv.posSemidef.diag_nonneg
  rwa [h1, h2, Real.sqrt_sq hnn] at hb

/-- The entries of a positive semidefinite matrix are bounded by its diagonal. -/
theorem sq_le_diag_mul_diag {W : Matrix ι ι ℝ} (hW : W.PosSemidef) (i j : ι) :
    W i j ^ 2 ≤ W i i * W j j := by
  by_cases hij : i = j
  · subst hij; exact (sq _).le
  have hsymm : W j i = W i j := by simpa using hW.isHermitian.apply i j
  have key : ∀ x y : ℝ, 0 ≤ x ^ 2 * W i i + 2 * x * y * W i j + y ^ 2 * W j j := fun x y => by
    have h := hW.dotProduct_mulVec_nonneg (Pi.single i x + Pi.single j y)
    rw [star_trivial, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct] at h
    simp only [mulVec_single, single_dotProduct, Pi.smul_apply, col_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h
    rw [hsymm] at h
    nlinarith
  have hi : 0 ≤ W i i := hW.diag_nonneg
  have hj : 0 ≤ W j j := hW.diag_nonneg
  have h1 := key (W j j) (-(W i j))
  have h2 := key (-(W i j)) (W i i)
  have h3 := key 1 1
  have h4 := key 1 (-1)
  rcases eq_or_lt_of_le hj with h0 | h0
  · rcases eq_or_lt_of_le hi with h0' | h0'
    · have h5 : W i j = 0 := by
        rw [← h0, ← h0'] at h3 h4
        linarith
      rw [h5, ← h0, ← h0']
      norm_num
    · nlinarith
  · nlinarith

/-! ### The primal prediction -/

section Primal

variable {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {t lam : ℝ} {d : Fin n → ℝ}

/-- The first-order prediction of `(S + diag(d))⁻¹ / t`. -/
noncomputable def primal (S : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (d : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  t⁻¹ • (S⁻¹ - S⁻¹ * diagonal d * S⁻¹)

theorem primal_apply_self (hS : S.PosDef) (ht : t ≠ 0)
    (hd : ∀ i, ∑ j, S⁻¹ i j ^ 2 * d j = S⁻¹ i i - t) (i : Fin n) : primal S t d i i = 1 := by
  have h : (S⁻¹ * diagonal d * S⁻¹) i i = S⁻¹ i i - t := by
    rw [Matrix.mul_apply, ← hd i]
    refine sum_congr rfl fun j _ => ?_
    have hsymm : S⁻¹ j i = S⁻¹ i j := by simpa using hS.inv.isHermitian.apply i j
    rw [mul_diagonal, hsymm]
    ring
  rw [primal, Matrix.smul_apply, Matrix.sub_apply, h, sub_sub_cancel, smul_eq_mul,
    inv_mul_cancel₀ ht]

/-- The primal prediction is `L diag((1 - a) / t) Lᵀ` in the basis `L`. -/
theorem primal_eq_conj {L : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} (hL : Lᵀ * S * L = 1)
    (ha : Lᵀ * diagonal d * L = diagonal a) :
    primal S t d = L * diagonal (fun k => t⁻¹ * (1 - a k)) * Lᵀ := by
  have e : diagonal (fun k => t⁻¹ * (1 - a k)) = t⁻¹ • (1 - diagonal a) := by
    rw [← diagonal_one, diagonal_sub, ← diagonal_smul]
    rfl
  rw [primal, inv_eq hL, e, ← ha]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_assoc]

/-- Near the central path, the primal prediction for the Newton step belongs to the elliptope. -/
theorem Centered.primal_mem_elliptope (h : Centered S t lam) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (ht : 0 < t)
    (hd : ∀ i, ∑ j, S⁻¹ i j ^ 2 * d j = S⁻¹ i i - t) : primal S t d ∈ elliptope n := by
  refine ⟨?_, primal_apply_self h.posDef ht.ne' hd⟩
  obtain ⟨L, a, hL, ha⟩ := exists_diagonalization h.posDef (isHermitian_diagonal d)
  have hle := h.step_le hlam hd hL ha
  have hdiag : (diagonal fun k => t⁻¹ * (1 - a k)).PosSemidef := by
    refine PosSemidef.diagonal fun k => mul_nonneg (inv_pos.2 ht).le ?_
    have := (le_abs_self (a k)).trans ((abs_le_sqrt_sum a k).trans hle)
    linarith
  rw [primal_eq_conj hL ha, ← conjTranspose_eq_transpose_of_trivial]
  exact hdiag.mul_mul_conjTranspose_same L

/-- The duality gap of the primal prediction is at most `2 n / t`. -/
theorem Centered.trace_primal (h : Centered S t lam) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (ht : 0 < t)
    (hd : ∀ i, ∑ j, S⁻¹ i j ^ 2 * d j = S⁻¹ i i - t) :
    trace (S * primal S t d) ≤ 2 * n / t := by
  obtain ⟨L, a, hL, ha⟩ := exists_diagonalization h.posDef (isHermitian_diagonal d)
  have hle := h.step_le hlam hd hL ha
  have e : trace (S * primal S t d) = ∑ k, t⁻¹ * (1 - a k) := by
    rw [primal_eq_conj hL ha, ← trace_diagonal]
    calc trace (S * (L * diagonal (fun k => t⁻¹ * (1 - a k)) * Lᵀ))
        = trace (S * L * diagonal (fun k => t⁻¹ * (1 - a k)) * Lᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = trace (Lᵀ * (S * L * diagonal fun k => t⁻¹ * (1 - a k))) := trace_mul_comm _ _
      _ = trace (Lᵀ * S * L * diagonal fun k => t⁻¹ * (1 - a k)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL, Matrix.one_mul]
  have hk : ∀ k, t⁻¹ * (1 - a k) ≤ t⁻¹ * 2 := fun k => by
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 ht).le
    have h1 := (abs_le_sqrt_sum a k).trans hle
    have h2 := neg_abs_le (a k)
    linarith
  rw [e]
  calc ∑ k, t⁻¹ * (1 - a k) ≤ ∑ _k : Fin n, t⁻¹ * 2 := sum_le_sum fun k _ => hk k
    _ = 2 * n / t := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The trace of the product of a positive definite and a positive semidefinite matrix is
nonnegative. -/
theorem trace_mul_nonneg {A Y : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hY : Y.PosSemidef) :
    0 ≤ trace (A * Y) := by
  obtain ⟨L, hL⟩ := exists_basis hA.inv
  have hA' : A = L * Lᵀ := by
    rw [← inv_eq hL, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det A).1 hA.isUnit)]
  have h := (hY.conjTranspose_mul_mul_same L).trace_nonneg
  rwa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
    ← hA', trace_mul_comm] at h

/-- **Weak duality at the prediction.** For the slack `S = diag(z) - B`, no matrix of the elliptope
has a value `tr (B Y)` above that of the primal prediction by more than `2 n / t`. -/
theorem Centered.trace_le {B : Matrix (Fin n) (Fin n) ℝ} {z : Fin n → ℝ}
    (h : Centered (diagonal z - B) t lam) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) (ht : 0 < t)
    (hd : ∀ i, ∑ j, (diagonal z - B)⁻¹ i j ^ 2 * d j = (diagonal z - B)⁻¹ i i - t)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y ∈ elliptope n) :
    trace (B * Y) ≤ trace (B * primal (diagonal z - B) t d) + 2 * n / t := by
  have hval : ∀ X : Matrix (Fin n) (Fin n) ℝ, (∀ i, X i i = 1) →
      trace (B * X) = ∑ i, z i - trace ((diagonal z - B) * X) := fun X hX => by
    rw [Matrix.sub_mul, trace_sub]
    have : trace (diagonal z * X) = ∑ i, z i := by
      rw [trace]
      exact sum_congr rfl fun i _ => by rw [diag_apply, diagonal_mul, hX i, mul_one]
    rw [this]
    ring
  rw [hval Y hY.2, hval _ (primal_apply_self h.posDef ht.ne' hd)]
  have h1 := h.trace_primal hlam hlam1 ht hd
  have h2 := trace_mul_nonneg h.posDef hY.1
  linarith

end Primal

end ElliptopeSDP
