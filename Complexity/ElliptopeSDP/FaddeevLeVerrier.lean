module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# The method of Faddeev and LeVerrier for the inverse of an integer matrix

For a square integer matrix `A` of size `n` with characteristic polynomial `p`, let `M 0 = 0`,
`c 0 = 1`, and
`M (j + 1) = A * M j + c j`, `c (j + 1) = - tr (A * M (j + 1)) / (j + 1)`.
Then `c j` is the coefficient of `p` of degree `n - j`, the division is exact, `M j` is the
coefficient of degree `n - j` of the adjugate of `X - A`, and `A * M n = - c n`. So `M n / (- c n)`
is the inverse of `A` when `A` is invertible, computed with ring operations and exact divisions by
the numbers up to `n` (U. J. J. Le Verrier 1840; D. K. Faddeev, V. N. Faddeeva, *Computational
methods of linear algebra*, 1963).

The trace formula comes from Jacobi's formula: the derivative of `p = det (X - A)` is the trace of
the adjugate of `X - A`.

## Main definitions

* `ElliptopeSDP.leVerrier A j`: the pair `(M j, c j)`.

## Main results

* `ElliptopeSDP.derivative_charpoly`: Jacobi's formula for the characteristic polynomial.
* `ElliptopeSDP.leVerrier_eq`: the pairs are coefficients of the adjugate and of `p`.
* `ElliptopeSDP.mul_leVerrier`, `ElliptopeSDP.leVerrier_ne_zero`: `A * M n = - c n`, and `c n ≠ 0`
  when `det A ≠ 0`.
-/

@[expose] public section

namespace ElliptopeSDP

open Matrix Finset Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The derivative of a determinant is the sum over the columns of the determinants with that column
differentiated. -/
theorem derivative_det {R : Type*} [CommRing R] (M : Matrix ι ι R[X]) :
    derivative M.det = ∑ i, (M.updateCol i fun k => derivative (M k i)).det := by
  simp only [det_apply, derivative_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [← smul_sum, Units.smul_def, Units.smul_def, map_zsmul, derivative_prod_finset]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase univ _ (mem_univ i), updateCol_self, mul_comm]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  rw [updateCol_ne (ne_of_mem_erase hk)]

/-- **Jacobi's formula** for the characteristic polynomial: its derivative is the trace of the
adjugate of the characteristic matrix. -/
theorem derivative_charpoly {R : Type*} [CommRing R] (A : Matrix ι ι R) :
    derivative A.charpoly = trace (adjugate (charmatrix A)) := by
  rw [charpoly, derivative_det, trace]
  refine sum_congr rfl fun i _ => ?_
  have h : (fun k => derivative (charmatrix A k i)) = Pi.single i 1 := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [charmatrix_apply_eq]
    · simp [hk]
  rw [h, diag_apply, ← transpose_apply (adjugate _), adjugate_transpose, adjugate_apply,
    updateRow_transpose, det_transpose]

/-- The coefficient of degree `m` of the adjugate of the characteristic matrix. -/
noncomputable def adjCoeff (A : Matrix ι ι ℤ) (m : ℕ) : Matrix ι ι ℤ :=
  of fun i j => (adjugate (charmatrix A) i j).coeff m

theorem charmatrix_mul_adjugate_apply (A : Matrix ι ι ℤ) (i j : ι) :
    X * adjugate (charmatrix A) i j - ∑ l, C (A i l) * adjugate (charmatrix A) l j =
      if i = j then A.charpoly else 0 := by
  have h := congrFun (congrFun (mul_adjugate (charmatrix A)) i) j
  have e : charmatrix A = diagonal (fun _ => (X : ℤ[X])) - A.map C := rfl
  rw [e, Matrix.sub_mul, Matrix.sub_apply, diagonal_mul, Matrix.mul_apply, ← e] at h
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ← charpoly] at h
  simpa [Matrix.map_apply] using h

theorem adjCoeff_eq (A : Matrix ι ι ℤ) (m : ℕ) :
    adjCoeff A m = A * adjCoeff A (m + 1) + (A.charpoly.coeff (m + 1)) • (1 : Matrix ι ι ℤ) := by
  ext i j
  have h := congrArg (fun p => p.coeff (m + 1)) (charmatrix_mul_adjugate_apply A i j)
  simp only [coeff_sub, coeff_X_mul, finsetSum_coeff, coeff_C_mul] at h
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [adjCoeff, of_apply]
  split_ifs at h ⊢ with hij
  · linarith
  · simp only [coeff_zero] at h
    linarith

theorem mul_adjCoeff_zero (A : Matrix ι ι ℤ) :
    A * adjCoeff A 0 = -(A.charpoly.coeff 0) • (1 : Matrix ι ι ℤ) := by
  ext i j
  have h := congrArg (fun p => p.coeff 0) (charmatrix_mul_adjugate_apply A i j)
  simp only [coeff_sub, coeff_X_mul_zero, finsetSum_coeff, coeff_C_mul] at h
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [adjCoeff, of_apply]
  split_ifs at h ⊢ with hij
  · linarith
  · simp only [coeff_zero] at h
    linarith

/-- The adjugate of the characteristic matrix has degree less than the size of the matrix. -/
theorem adjCoeff_eq_zero (A : Matrix ι ι ℤ) {m : ℕ} (hm : Fintype.card ι ≤ m) :
    adjCoeff A m = 0 := by
  set D := univ.sup fun i => univ.sup fun j => (adjugate (charmatrix A) i j).natDegree with hD
  have hbig : ∀ m, D < m → adjCoeff A m = 0 := fun m hDm => by
    ext i j
    refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hDm)
    exact (le_sup (f := fun j => (adjugate (charmatrix A) i j).natDegree) (mem_univ j)).trans
      (le_sup (f := fun i => univ.sup fun j => (adjugate (charmatrix A) i j).natDegree)
        (mem_univ i))
  have hdown : ∀ r m, Fintype.card ι ≤ m → D < m + r → adjCoeff A m = 0 := by
    intro r
    induction r with
    | zero => exact fun m _ h => hbig m h
    | succ r ih =>
      intro m hm h
      rw [adjCoeff_eq, ih (m + 1) (by omega) (by omega), coeff_eq_zero_of_natDegree_lt
        (by rw [charpoly_natDegree_eq_dim]; omega)]
      simp
  exact hdown (D + 1) m hm (by omega)

theorem trace_adjCoeff (A : Matrix ι ι ℤ) (m : ℕ) :
    trace (adjCoeff A m) = (m + 1) * A.charpoly.coeff (m + 1) := by
  have h := congrArg (fun p => p.coeff m) (derivative_charpoly A)
  simp only [coeff_derivative, trace, finsetSum_coeff, diag_apply] at h
  rw [trace, mul_comm, h]
  rfl

/-- The trace of the product with `A`. -/
theorem trace_mul_adjCoeff (A : Matrix ι ι ℤ) (m : ℕ) :
    trace (A * adjCoeff A m) = (m - Fintype.card ι) * A.charpoly.coeff m := by
  cases m with
  | zero =>
    rw [mul_adjCoeff_zero, trace_smul, trace_one]
    simp
    ring
  | succ m =>
    have h : A * adjCoeff A (m + 1) =
        adjCoeff A m - (A.charpoly.coeff (m + 1)) • (1 : Matrix ι ι ℤ) := by
      rw [adjCoeff_eq A m, add_sub_cancel_right]
    rw [h, trace_sub, trace_adjCoeff, trace_smul, trace_one, smul_eq_mul]
    push_cast
    ring

/-- A step of the method of Faddeev and LeVerrier: from `(M j, c j)` to `(M (j + 1), c (j + 1))`. -/
def leVerrierStep (A : Matrix ι ι ℤ) (s : Matrix ι ι ℤ × ℤ) (j : ℕ) : Matrix ι ι ℤ × ℤ :=
  (A * s.1 + s.2 • 1, (-trace (A * (A * s.1 + s.2 • 1))).tdiv ((j : ℤ) + 1))

/-- The pairs `(M j, c j)` of the method of Faddeev and LeVerrier. -/
def leVerrier (A : Matrix ι ι ℤ) (j : ℕ) : Matrix ι ι ℤ × ℤ :=
  (List.range j).foldl (leVerrierStep A) (0, 1)

theorem leVerrier_succ (A : Matrix ι ι ℤ) (j : ℕ) :
    leVerrier A (j + 1) = leVerrierStep A (leVerrier A j) j := by
  rw [leVerrier, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, leVerrier]

/-- `M j` and `c j` are the coefficients of degree `n - j` of the adjugate of `X - A` and of the
characteristic polynomial. -/
theorem leVerrier_eq (A : Matrix ι ι ℤ) {j : ℕ} (hj : j ≤ Fintype.card ι) :
    leVerrier A j =
      (adjCoeff A (Fintype.card ι - j), A.charpoly.coeff (Fintype.card ι - j)) := by
  induction j with
  | zero =>
    rw [Nat.sub_zero, adjCoeff_eq_zero A le_rfl]
    have h := A.charpoly_monic.coeff_natDegree
    rw [charpoly_natDegree_eq_dim] at h
    rw [h]
    rfl
  | succ j ih =>
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + (j + 1) := ⟨Fintype.card ι - (j + 1), by omega⟩
    have e1 : Fintype.card ι - j = m + 1 := by omega
    have e2 : Fintype.card ι - (j + 1) = m := by omega
    rw [leVerrier_succ, ih (by omega), e1, e2, leVerrierStep]
    simp only
    rw [← adjCoeff_eq, trace_mul_adjCoeff, hm]
    congr 1
    have : -(((m : ℤ) - ((m + (j + 1) : ℕ) : ℤ)) * A.charpoly.coeff m) =
        ((j : ℤ) + 1) * A.charpoly.coeff m := by
      push_cast; ring
    rw [this]
    exact Int.mul_tdiv_cancel_left _ (by omega)

/-- **The inverse by the method of Faddeev and LeVerrier**: `A * M n = - c n`. -/
theorem mul_leVerrier (A : Matrix ι ι ℤ) :
    A * (leVerrier A (Fintype.card ι)).1 =
      (-(leVerrier A (Fintype.card ι)).2) • (1 : Matrix ι ι ℤ) := by
  rw [leVerrier_eq A le_rfl, Nat.sub_self]
  exact mul_adjCoeff_zero A

theorem leVerrier_ne_zero {A : Matrix ι ι ℤ} (hA : A.det ≠ 0) :
    (leVerrier A (Fintype.card ι)).2 ≠ 0 := by
  rw [leVerrier_eq A le_rfl, Nat.sub_self]
  intro h
  rw [det_eq_sign_charpoly_coeff] at hA
  simp only at h
  rw [h, mul_zero] at hA
  exact hA rfl

end ElliptopeSDP
