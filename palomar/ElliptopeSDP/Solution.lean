module

public import Complexity.ElliptopeSDP.Bridge

/-! # The elliptope program in polynomial time: the proofs of the statements of record

Restates each theorem of `ElliptopeSDP.Challenge` word for word, in the namespace
`ElliptopeSDPChallenge`, and proves it from the library, through the agreement of the Challenge's
definitions with those of the library (`Complexity.ElliptopeSDP.Bridge`).
-/

@[expose] public section

namespace ElliptopeSDPChallenge

/-- **The semidefinite program over the elliptope is approximated in polynomial time.** One function
`f`, computable in polynomial time, takes the rows of a symmetric integer matrix `B` and a number
`k ≥ 1` in binary to the rows of an integer matrix `A` of the same size and a denominator `d > 0`,
such that `A / d` belongs to the elliptope and no matrix of the elliptope has a value above
`tr (B A) / d + 1 / k`. -/
theorem exists_polyTime_approx : ∃ f : List (List ℤ) × ℕ → List (List ℤ) × ℕ,
    PolyTime f encMatrixNat encMatrixNat ∧
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ), B.IsSymm → ∀ k : ℕ, 0 < k →
      ∃ (A : Matrix (Fin n) (Fin n) ℤ) (d : ℕ), 0 < d ∧ f (rows B, k) = (rows A, d) ∧
        ratio A d ∈ elliptope n ∧
          ∀ Y ∈ elliptope n, value B Y ≤ value B (ratio A d) + 1 / k :=
  exists_approx

/-- The matrices `x xᵀ` of the sign vectors `x` belong to the elliptope. -/
theorem vecMulVec_mem_elliptope {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i = 1 ∨ x i = -1) :
    Matrix.vecMulVec x x ∈ elliptope n := by
  refine ⟨by simpa using Matrix.posSemidef_vecMulVec_self_star x, fun i => ?_⟩
  rcases hx i with h | h <;> simp [Matrix.vecMulVec_apply, h]

/-- The value of the program at `x xᵀ` is the quadratic form of `B` at `x`. -/
theorem value_vecMulVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℝ) :
    value B (Matrix.vecMulVec x x) = ∑ i, ∑ j, B i j * x i * x j := by
  simp only [value, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.vecMulVec_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The elliptope of size two is a segment: the off-diagonal entry is between `-1` and `1`. -/
theorem mem_elliptope_two_iff (r : ℝ) : !![1, r; r, 1] ∈ elliptope 2 ↔ |r| ≤ 1 := by
  constructor
  · rintro ⟨h, -⟩
    have h1 := h.dotProduct_mulVec_nonneg ![1, 1]
    have h2 := h.dotProduct_mulVec_nonneg ![1, -1]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · intro h
    obtain ⟨h1, h2⟩ := abs_le.1 h
    refine ⟨.of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      fun x => ?_, fun i => by fin_cases i <;> rfl⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_trivial,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (x 0 - x 1)),
      mul_nonneg (neg_le_iff_add_nonneg.1 h1) (sq_nonneg (x 0 + x 1))]

/-- The program of the triangle, with the entries `-1` off the diagonal, has the value `3`, which
the matrix with the entries `-1 / 2` off the diagonal attains. -/
theorem isGreatest_value_triangle :
    IsGreatest (value !![0, -1, -1; -1, 0, -1; -1, -1, 0] '' elliptope 3) 3 := by
  constructor
  · refine ⟨!![1, -1 / 2, -1 / 2; -1 / 2, 1, -1 / 2; -1 / 2, -1 / 2, 1],
      ⟨.of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i <;> fin_cases j <;> simp)
        fun x => ?_, fun i => by fin_cases i <;> rfl⟩, ?_⟩
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 0 - x 2)]
    · simp [value, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
  · rintro _ ⟨X, ⟨hX, hd⟩, rfl⟩
    have h := hX.dotProduct_mulVec_nonneg ![1, 1, 1]
    have h0 := hd 0
    have h1 := hd 1
    have h2 := hd 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
    simp [value, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
    linarith

end ElliptopeSDPChallenge
