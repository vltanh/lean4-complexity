module

public import Complexity.ElliptopeSDP.PathFollowing
public import Complexity.ElliptopeSDP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# The elliptope program is approximated in polynomial time

For a symmetric integer matrix `B` and a number `k ≥ 1`, a rational matrix of the elliptope whose
value `tr (B X)` is within `1 / k` of the maximum is computed in time polynomial in the length of
`B`, with entries in signed binary, and in the length of `k`, in binary. The running time is in
particular polynomial in `k` itself.

The algorithm `ElliptopeSDP.approx` is a logarithmic barrier method for the dual program: path
following in the manner of Y. Nesterov and A. Nemirovskii (*Interior-point polynomial algorithms in
convex programming*, SIAM 1994, Section 3.2), with one Newton step for each increase of the
parameter. The parameter grows by the factor `1 + 1 / (8 n)`, where theirs is `1 + O(1 / √n)`, so
the number of rounds is of order `n log` instead of `√n log`. They treat a bounded domain and find a
first point near the path by a preliminary stage; the dual program has an unbounded domain, and the
path starts at an explicit point. The matrix of the Newton step, whose entries are the squares of
those of the inverse of the slack, and the primal solution are those of the dual scaling of S. J.
Benson, Y. Ye and X. Zhang (*Solving large-scale sparse semidefinite programs for combinatorial
optimization*, SIAM J. Optim. 10 (2000) 443–461), whose steps are controlled by a potential
function. The arithmetic is that of integers: linear systems are solved exactly, and the points are
rounded to a fixed denominator.

## Main results

* `ElliptopeSDP.approx_mem_elliptope`, `ElliptopeSDP.trace_le_approx`: the output of the algorithm
  belongs to the elliptope and maximizes `tr (B X)` up to `1 / k`.
* `ElliptopeSDP.approx_snd_pos`, `ElliptopeSDP.length_approx`: the shape of the output.
* `ElliptopeSDP.exists_polyTime_approx_binary`: **the program is approximated to error `1 / k` in
  time polynomial in the lengths of `B` and of `k`, in binary**.
* `ElliptopeSDP.exists_polyTime_approx`: in particular, in time polynomial in the length of `B` and
  in `k` itself.
* `ElliptopeSDP.approx_add_transpose`: the program of a matrix `B` that is not symmetric is solved
  by the algorithm for `B + Bᵀ`.
-/

@[expose] public section

namespace ElliptopeSDP

open Matrix Finset Cslib Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### The input -/

section Input

variable {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (k : ℕ)

theorem size_rows : size (rows B, k) = n := by simp [size, rows]

theorem ent_rows (i j : Fin n) : ent (rows B) i j = B i j := by
  have h : (rows B).getD i [] = List.ofFn (B i) := by
    rw [rows, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rw [ent, h, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem matB_rows : matB n (rows B, k) = B.map (Int.cast : ℤ → ℝ) := by
  ext i j
  rw [matB, realMat_apply, ent_rows, map_apply]

theorem isHermitian_matB_rows {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.IsSymm) :
    (matB n (rows B, k)).IsHermitian := by
  rw [matB_rows]
  ext i j
  rw [conjTranspose_apply, map_apply, map_apply, star_trivial, hB.apply]

end Input

/-! ### The output -/

/-- The denominator of the output is positive. -/
theorem approx_snd_pos (x : Input) : 0 < (approx x).2 := by
  rw [approx, primalL]
  simp only
  split_ifs with h
  · exact Nat.one_pos
  · exact Int.natAbs_pos.2 h

/-- The output has as many rows as the input. -/
theorem length_approx (x : Input) : (approx x).1.length = x.1.length := by
  simp [approx, primalL, tab, size]

/-- The rows of the output have as many entries as the input has rows. -/
theorem length_of_mem_approx {x : Input} {r : List ℤ} (hr : r ∈ (approx x).1) :
    r.length = x.1.length := by
  simp only [approx, primalL, tab, size, List.mem_map] at hr
  obtain ⟨i, -, rfl⟩ := hr
  simp

section Correctness

variable {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}

/-- The output of the algorithm is the primal prediction at the end of the path. -/
theorem ratMat_approx (hB : B.IsSymm) {k : ℕ} (hk : 0 < k) (hn : 0 < n) :
    (ratMat n (approx (rows B, k))).map (Rat.cast : ℚ → ℝ) =
      primal (slack n (rows B, k) (run (rows B, k)).2) (2 * n * k)
        (newtonDir n (rows B, k) (run (rows B, k)).1 (run (rows B, k)).2) := by
  set x : Input := (rows B, k) with hx
  have hsize : size x = n := size_rows B k
  have hQ : den x ≠ 0 := (den_pos hsize hn hk).ne'
  obtain ⟨hm, hS⟩ := run_spec hsize (isHermitian_matB_rows k hB) hn hk
  have hm0 : (run x).1 ≠ 0 := by
    have := start_le_goal hsize hn hk
    rw [hm]
    omega
  have ht : ((run x).1 : ℝ) / den x = 2 * n * k := by
    have hQ' : (den x : ℝ) ≠ 0 := by exact_mod_cast hQ
    rw [hm, goal, hsize]
    push_cast
    field_simp
    rw [hx]
  ext i j
  have h := primalL_eq hsize hQ hm0 hS.posDef i j
  rw [ht] at h
  rw [← h, map_apply, ratMat, of_apply]
  push_cast
  rfl

theorem two_mul_pos {n k : ℕ} (hn : 0 < n) (hk : 0 < k) : (0 : ℝ) < 2 * n * k := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

/-- The Newton step at the end of the path. -/
theorem run_newtonDir_spec (hB : B.IsSymm) {k : ℕ} (hk : 0 < k) (hn : 0 < n) (i : Fin n) :
    ∑ j, (slack n (rows B, k) (run (rows B, k)).2)⁻¹ i j ^ 2 *
        newtonDir n (rows B, k) (run (rows B, k)).1 (run (rows B, k)).2 j =
      (slack n (rows B, k) (run (rows B, k)).2)⁻¹ i i - 2 * n * k := by
  set x : Input := (rows B, k) with hx
  have hsize : size x = n := size_rows B k
  have hQ : den x ≠ 0 := (den_pos hsize hn hk).ne'
  obtain ⟨hm, hS⟩ := run_spec hsize (isHermitian_matB_rows k hB) hn hk
  have h := (newtonDir_spec hsize hQ hS.posDef (run x).1).2 i
  have ht : ((run x).1 : ℝ) / den x = 2 * n * k := by
    have hQ' : (den x : ℝ) ≠ 0 := by exact_mod_cast hQ
    rw [hm, goal, hsize]
    push_cast
    field_simp
    rw [hx]
  rwa [ht] at h

/-- **The output of the algorithm belongs to the elliptope.** -/
theorem approx_mem_elliptope (hB : B.IsSymm) {k : ℕ} (hk : 0 < k) :
    (ratMat n (approx (rows B, k))).map (Rat.cast : ℚ → ℝ) ∈ elliptope n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨?_, fun i => i.elim0⟩
    rw [Subsingleton.elim ((ratMat 0 _).map _) 0]
    exact PosSemidef.zero
  · obtain ⟨-, hS⟩ := run_spec (size_rows B k) (isHermitian_matB_rows k hB) hn hk
    rw [ratMat_approx hB hk hn]
    exact hS.primal_mem_elliptope (by norm_num) (by norm_num) (two_mul_pos hn hk)
      (run_newtonDir_spec hB hk hn)

/-- **The output of the algorithm is optimal up to `1 / k`.** -/
theorem trace_le_approx (hB : B.IsSymm) {k : ℕ} (hk : 0 < k) {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y ∈ elliptope n) :
    trace (B.map (Int.cast : ℤ → ℝ) * Y) ≤
      trace (B.map (Int.cast : ℤ → ℝ) *
        (ratMat n (approx (rows B, k))).map (Rat.cast : ℚ → ℝ)) + 1 / k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [trace]
  · obtain ⟨-, hS⟩ := run_spec (size_rows B k) (isHermitian_matB_rows k hB) hn hk
    have h := hS.trace_le (by norm_num) (by norm_num) (two_mul_pos hn hk)
      (run_newtonDir_spec hB hk hn) hY
    rw [ratMat_approx hB hk hn, ← matB_rows B k]
    refine h.trans (le_of_eq ?_)
    have h1 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have h2 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    congr 1
    field_simp

end Correctness

/-- **Matrices that are not symmetric.** On the elliptope `tr ((B + Bᵀ) X) = 2 tr (B X)`, so the
output for the symmetric matrix `B + Bᵀ` is optimal up to `1 / k` for `B` too. -/
theorem approx_add_transpose {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) {k : ℕ} (hk : 0 < k) :
    let X : Matrix (Fin n) (Fin n) ℝ :=
      (ratMat n (approx (rows (B + Bᵀ), k))).map (Rat.cast : ℚ → ℝ)
    X ∈ elliptope n ∧ ∀ Y ∈ elliptope n,
      trace (B.map (Int.cast : ℤ → ℝ) * Y) ≤ trace (B.map (Int.cast : ℤ → ℝ) * X) + 1 / k := by
  have hs : (B + Bᵀ).IsSymm := by rw [Matrix.IsSymm, transpose_add, transpose_transpose, add_comm]
  have key : ∀ X ∈ elliptope n, trace ((B + Bᵀ).map (Int.cast : ℤ → ℝ) * X) =
      2 * trace (B.map (Int.cast : ℤ → ℝ) * X) := fun X hX => by
    have hX' : Xᵀ = X := by simpa using hX.1.isHermitian.eq
    have e : (B + Bᵀ).map (Int.cast : ℤ → ℝ) =
        B.map (Int.cast : ℤ → ℝ) + (B.map (Int.cast : ℤ → ℝ))ᵀ := by ext; simp
    rw [e, Matrix.add_mul, trace_add, ← trace_transpose ((B.map _)ᵀ * X), transpose_mul,
      transpose_transpose, hX', trace_mul_comm X]
    ring
  intro X
  have hX : X ∈ elliptope n := approx_mem_elliptope hs hk
  refine ⟨hX, fun Y hY => ?_⟩
  have h := trace_le_approx hs hk hY
  rw [key Y hY, key _ hX] at h
  have : (0 : ℝ) ≤ 1 / k := by positivity
  linarith

/-! ### Polynomial time -/

/-- The algorithm runs in polynomial time also for `k` in unary. -/
theorem computableInPolyTime_approx_unary :
    ComputableInPolyTime approx (encProd (encList (encList encIntBin)) encUnary)
      (encProd (encList (encList encIntBin)) encNat) :=
  computableInPolyTime_approx.comp ((fst _ _).prod (unary_to_binary.comp (snd _ _)))

/-- The program is approximated to error `1 / k` in time polynomial in the length of the rows of `B`
and in `k`: the case of `exists_polyTime_approx_binary` where `k` is given in unary. -/
theorem exists_polyTime_approx : ∃ f : List (List ℤ) × ℕ → List (List ℤ) × ℕ,
    ComputableInPolyTime f (encProd (encList (encList encIntBin)) encUnary)
      (encProd (encList (encList encIntBin)) encNat) ∧
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ), B.IsSymm → ∀ k, 0 < k →
      let X : Matrix (Fin n) (Fin n) ℝ := (ratMat n (f (rows B, k))).map (Rat.cast : ℚ → ℝ)
      X ∈ elliptope n ∧ ∀ Y ∈ elliptope n,
        trace (B.map (Int.cast : ℤ → ℝ) * Y) ≤ trace (B.map (Int.cast : ℤ → ℝ) * X) + 1 / k :=
  ⟨approx, computableInPolyTime_approx_unary, fun _ _ hB _ hk =>
    ⟨approx_mem_elliptope hB hk, fun _ hY => trace_le_approx hB hk hY⟩⟩

/-- **The semidefinite program over the elliptope is approximated in polynomial time.** For a
symmetric integer matrix `B` and `k ≥ 1`, a rational matrix of the elliptope that maximizes
`tr (B X)` up to `1 / k` is computed in time polynomial in the length of the rows of `B`, in signed
binary, and in the length of `k`, in binary, so the error may be exponentially small in the length
of the input. The output is the list of the rows of an integer matrix and a denominator. The
symmetry of `B` is no restriction: the general case is that of `B + Bᵀ` (`approx_add_transpose`). -/
theorem exists_polyTime_approx_binary : ∃ f : List (List ℤ) × ℕ → List (List ℤ) × ℕ,
    ComputableInPolyTime f (encProd (encList (encList encIntBin)) encNat)
      (encProd (encList (encList encIntBin)) encNat) ∧
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ), B.IsSymm → ∀ k, 0 < k →
      let X : Matrix (Fin n) (Fin n) ℝ := (ratMat n (f (rows B, k))).map (Rat.cast : ℚ → ℝ)
      X ∈ elliptope n ∧ ∀ Y ∈ elliptope n,
        trace (B.map (Int.cast : ℤ → ℝ) * Y) ≤ trace (B.map (Int.cast : ℤ → ℝ) * X) + 1 / k :=
  ⟨approx, computableInPolyTime_approx, fun _ _ hB _ hk =>
    ⟨approx_mem_elliptope hB hk, fun _ hY => trace_le_approx hB hk hY⟩⟩

end ElliptopeSDP
