module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Simultaneous diagonalization of a positive definite and a symmetric matrix

For a positive definite real matrix `S` and a symmetric matrix `E` there is a change of basis `L`
with `Lᵀ S L = 1` and `Lᵀ E L` diagonal. The matrices `S + E` and `S⁻¹` are read off in this basis,
and with them the quadratic form `z ↦ ∑ i j, z i * z j * (W i j) ^ 2` of `W = L diag(c) Lᵀ`, which
is `∑ k l, c k * c l * (Lᵀ diag(z) L k l) ^ 2`.

## Main definitions

* `ElliptopeSDP.sqForm W z`: the quadratic form of the entrywise square of `W`.

## Main results

* `ElliptopeSDP.exists_diagonalization`: the change of basis.
* `ElliptopeSDP.inv_add_eq`, `ElliptopeSDP.posDef_add`: the inverse and the definiteness of `S + E`
  in this basis.
* `ElliptopeSDP.sqForm_conj`, `ElliptopeSDP.sum_mul_conj`: the quadratic form and the diagonal of
  `L diag(c) Lᵀ`.
-/

@[expose] public section

namespace ElliptopeSDP

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quadratic form of the entrywise square of a matrix. -/
def sqForm (W : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ := ∑ i, ∑ j, z i * z j * W i j ^ 2

/-- A symmetric real matrix is diagonal in an orthonormal basis. -/
theorem exists_orthogonal_diagonalization {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ (U : Matrix ι ι ℝ) (a : ι → ℝ), Uᵀ * U = 1 ∧ Uᵀ * A * U = diagonal a := by
  refine ⟨hA.eigenvectorUnitary, hA.eigenvalues, ?_, ?_⟩
  · have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  · have := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    simpa using this

/-- **Simultaneous diagonalization.** A positive definite matrix and a symmetric matrix are the
identity and a diagonal matrix in a common basis. -/
theorem exists_diagonalization {S E : Matrix ι ι ℝ} (hS : S.PosDef) (hE : E.IsHermitian) :
    ∃ (L : Matrix ι ι ℝ) (a : ι → ℝ), Lᵀ * S * L = 1 ∧ Lᵀ * E * L = diagonal a := by
  obtain ⟨U, s, hU, hs⟩ := exists_orthogonal_diagonalization hS.isHermitian
  have hU' : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).2 (isUnit_det_of_left_inverse hU)
  have hpos : (diagonal s).PosDef := by
    rw [← hs, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact hU'.posDef_star_left_conjugate_iff.2 hS
  have hs0 : ∀ i, 0 < s i := posDef_diagonal_iff.1 hpos
  set P : Matrix ι ι ℝ := U * diagonal fun i => (√(s i))⁻¹ with hP
  have hPS : Pᵀ * S * P = 1 := by
    have : Pᵀ * S * P = diagonal (fun i => (√(s i))⁻¹) * (Uᵀ * S * U) *
        diagonal fun i => (√(s i))⁻¹ := by
      rw [hP, transpose_mul, diagonal_transpose]
      simp only [Matrix.mul_assoc]
    rw [this, hs, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    have h1 : √(s i) ≠ 0 := (Real.sqrt_pos.2 (hs0 i)).ne'
    have h2 := Real.mul_self_sqrt (hs0 i).le
    field_simp
    nlinarith
  have hEP : (Pᵀ * E * P).IsHermitian := by
    have := isHermitian_conjTranspose_mul_mul P hE
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨V, a, hV, ha⟩ := exists_orthogonal_diagonalization hEP
  refine ⟨P * V, a, ?_, ?_⟩
  · calc (P * V)ᵀ * S * (P * V) = Vᵀ * (Pᵀ * S * P) * V := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPS, Matrix.mul_one, hV]
  · calc (P * V)ᵀ * E * (P * V) = Vᵀ * (Pᵀ * E * P) * V := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = diagonal a := ha

section Basis

variable {S E L : Matrix ι ι ℝ} {a : ι → ℝ}

theorem isUnit_of_diagonalization (hS : Lᵀ * S * L = 1) : IsUnit L :=
  (Matrix.isUnit_iff_isUnit_det L).2 (isUnit_det_of_left_inverse hS)

/-- A matrix that is the identity in the basis `L` has the inverse `L Lᵀ`. More generally, one that
is diagonal in this basis is inverted on the diagonal. -/
theorem inv_eq_of_conj (hL : IsUnit L) {M : Matrix ι ι ℝ} {c : ι → ℝ} (hc : ∀ i, c i ≠ 0)
    (hM : Lᵀ * M * L = diagonal c) : M⁻¹ = L * diagonal (fun i => (c i)⁻¹) * Lᵀ := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).1 hL
  have hdet' : IsUnit Lᵀ.det := by rwa [det_transpose]
  have hMe : M = Lᵀ⁻¹ * diagonal c * L⁻¹ := by
    rw [← hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet', Matrix.one_mul,
      Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
  refine inv_eq_right_inv ?_
  calc M * (L * diagonal (fun i => (c i)⁻¹) * Lᵀ)
      = Lᵀ⁻¹ * (diagonal c * (L⁻¹ * L) * diagonal fun i => (c i)⁻¹) * Lᵀ := by
        rw [hMe]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [nonsing_inv_mul _ hdet, Matrix.mul_one, diagonal_mul_diagonal]
        have : (fun i => c i * (c i)⁻¹) = fun _ => (1 : ℝ) := funext fun i => mul_inv_cancel₀ (hc i)
        rw [this, diagonal_one, Matrix.mul_one, nonsing_inv_mul _ hdet']

theorem inv_eq (hS : Lᵀ * S * L = 1) : S⁻¹ = L * Lᵀ := by
  have := inv_eq_of_conj (isUnit_of_diagonalization hS) (c := fun _ => 1) (fun _ => one_ne_zero)
    (by rw [hS, diagonal_one])
  simpa using this

theorem conj_add (hS : Lᵀ * S * L = 1) (hE : Lᵀ * E * L = diagonal a) :
    Lᵀ * (S + E) * L = diagonal fun i => 1 + a i := by
  rw [Matrix.mul_add, Matrix.add_mul, hS, hE, ← diagonal_one, diagonal_add]

/-- The inverse of `S + E` in the common basis. -/
theorem inv_add_eq (hS : Lᵀ * S * L = 1) (hE : Lᵀ * E * L = diagonal a) (ha : ∀ i, 0 < 1 + a i) :
    (S + E)⁻¹ = L * diagonal (fun i => (1 + a i)⁻¹) * Lᵀ :=
  inv_eq_of_conj (isUnit_of_diagonalization hS) (fun i => (ha i).ne') (conj_add hS hE)

/-- `S + E` is positive definite when its diagonal entries in the common basis are positive. -/
theorem posDef_add (hS : Lᵀ * S * L = 1) (hE : Lᵀ * E * L = diagonal a) (ha : ∀ i, 0 < 1 + a i) :
    (S + E).PosDef := by
  have h : (star L * (S + E) * L).PosDef := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, conj_add hS hE]
    exact posDef_diagonal_iff.2 ha
  exact (isUnit_of_diagonalization hS).posDef_star_left_conjugate_iff.1 h

end Basis

section Forms

variable (L : Matrix ι ι ℝ) (c : ι → ℝ) (z : ι → ℝ)

theorem conj_diagonal_apply (k l : ι) :
    (Lᵀ * diagonal z * L) k l = ∑ i, z i * (L i k * L i l) := by
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, transpose_apply]
  ring

theorem mul_diagonal_mul_transpose_apply (i j : ι) :
    (L * diagonal c * Lᵀ) i j = ∑ k, c k * (L i k * L j k) := by
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_diagonal, transpose_apply]
  ring

/-- The diagonal of `L diag(c) Lᵀ` against `z`, in the basis `L`. -/
theorem sum_mul_conj :
    ∑ i, z i * (L * diagonal c * Lᵀ) i i = ∑ k, c k * (Lᵀ * diagonal z * L) k k := by
  simp only [mul_diagonal_mul_transpose_apply, conj_diagonal_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  ring

/-- The quadratic form of the entrywise square of `L diag(c) Lᵀ`, in the basis `L`. -/
theorem sqForm_conj :
    sqForm (L * diagonal c * Lᵀ) z =
      ∑ k, ∑ l, c k * c l * (Lᵀ * diagonal z * L) k l ^ 2 := by
  simp only [sqForm, mul_diagonal_mul_transpose_apply, conj_diagonal_apply, sq, sum_mul_sum]
  simp only [mul_sum]
  calc ∑ i, ∑ j, ∑ k, ∑ l, z i * z j * (c k * (L i k * L j k) * (c l * (L i l * L j l)))
      = ∑ i, ∑ k, ∑ j, ∑ l, z i * z j * (c k * (L i k * L j k) * (c l * (L i l * L j l))) :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ i, ∑ k, ∑ l, ∑ j, z i * z j * (c k * (L i k * L j k) * (c l * (L i l * L j l))) :=
        sum_congr rfl fun i _ => sum_congr rfl fun k _ => sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, z i * z j * (c k * (L i k * L j k) * (c l * (L i l * L j l))) :=
        sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, z i * z j * (c k * (L i k * L j k) * (c l * (L i l * L j l))) :=
        sum_congr rfl fun k _ => sum_comm
    _ = _ := sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun i _ =>
        sum_congr rfl fun j _ => by ring

theorem sum_mul_inv {S L : Matrix ι ι ℝ} (hS : Lᵀ * S * L = 1) (z : ι → ℝ) :
    ∑ i, z i * S⁻¹ i i = ∑ k, (Lᵀ * diagonal z * L) k k := by
  have := sum_mul_conj L (fun _ => 1) z
  simpa [inv_eq hS] using this

theorem sqForm_inv {S L : Matrix ι ι ℝ} (hS : Lᵀ * S * L = 1) (z : ι → ℝ) :
    sqForm S⁻¹ z = ∑ k, ∑ l, (Lᵀ * diagonal z * L) k l ^ 2 := by
  have := sqForm_conj L (fun _ => 1) z
  simpa [inv_eq hS] using this

end Forms

end ElliptopeSDP
