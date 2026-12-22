module

public import Complexity.ElliptopeSDP.NewtonStep
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# The path of the algorithm

The points of the path stay near the central path: the Newton decrement of the slack is at most
`1 / 4` for the current parameter. Increasing the parameter by a factor `1 + 1 / (8 n)` makes it at
most `13 / 32`, the Newton step squares it, and the rounding of the step adds at most `1 / 16`, up
to a factor `17 / 16`. The parameter reaches `t = 2 n k`, where the duality gap of the primal
prediction is at most `1 / k`.

## Main results

* `ElliptopeSDP.centered_start`: the first point.
* `ElliptopeSDP.centered_step`: a round.
* `ElliptopeSDP.run_spec`: the end of the path.
-/

@[expose] public section

namespace ElliptopeSDP

open Matrix Finset

/-! ### The constants -/

/-- The first values of a function on a list sum to at most the sum over the list. -/
theorem sum_range_getD_le {α : Type*} (l : List α) (d : α) (g : α → ℕ) (hd : g d = 0) (m : ℕ) :
    ∑ i ∈ range m, g (l.getD i d) ≤ (l.map g).sum := by
  induction l generalizing m with
  | nil => simp [hd]
  | cons a l ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [sum_range_succ', List.map_cons, List.sum_cons, add_comm]
      exact Nat.add_le_add_left (by simpa using ih m) _

theorem sum_natAbs_le (n : ℕ) (x : Input) :
    ∑ i : Fin n, ∑ j : Fin n, (ent x.1 i j).natAbs ≤ absSum x := by
  have h1 : ∀ r : List ℤ, ∑ j : Fin n, (r.getD j 0).natAbs ≤ (r.map Int.natAbs).sum := fun r => by
    rw [Fin.sum_univ_eq_sum_range (fun j => (r.getD j 0).natAbs) n]
    exact sum_range_getD_le r 0 Int.natAbs rfl n
  calc ∑ i : Fin n, ∑ j : Fin n, (ent x.1 i j).natAbs
      ≤ ∑ i : Fin n, ((x.1.getD i []).map Int.natAbs).sum := sum_le_sum fun i _ => h1 _
    _ = ∑ i ∈ range n, ((x.1.getD i []).map Int.natAbs).sum :=
        Fin.sum_univ_eq_sum_range (fun i => ((x.1.getD i []).map Int.natAbs).sum) n
    _ ≤ _ := sum_range_getD_le x.1 [] (fun r => (r.map Int.natAbs).sum) rfl n

theorem sum_abs_matB_le (n : ℕ) (x : Input) :
    ∑ i, ∑ j, |matB n x i j| ≤ absSum x := by
  have h := sum_natAbs_le n x
  have h' : ((∑ i : Fin n, ∑ j : Fin n, (ent x.1 i j).natAbs : ℕ) : ℝ) ≤ absSum x := by
    exact_mod_cast h
  refine le_trans (le_of_eq ?_) h'
  push_cast
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [matB, realMat_apply, Nat.cast_natAbs, Int.cast_abs]

section Path

variable {n : ℕ} {x : Input}

theorem scale_pos (hn : size x = n) (hn0 : 0 < n) (hk : 0 < x.2) : 0 < scale x := by
  rw [scale, hn]
  have := Nat.mul_pos hn0 hk
  nlinarith

theorem den_pos (hn : size x = n) (hn0 : 0 < n) (hk : 0 < x.2) : 0 < den x := by
  rw [den, hn]
  have := scale_pos hn hn0 hk
  positivity

/-! ### The first point -/

/-- The first point `z = q` is near the central path for the parameter `1 / q`. -/
theorem centered_start (hn : size x = n) (hB : (matB n x).IsHermitian) (hn0 : 0 < n)
    (hk : 0 < x.2) :
    Centered (slack n x (start x).2) (((start x).1 : ℝ) / den x) (1 / 4) := by
  have hq := scale_pos hn hn0 hk
  have hQ := den_pos hn hn0 hk
  have hq' : (0 : ℝ) < scale x := by exact_mod_cast hq
  have hQ' : (0 : ℝ) < den x := by exact_mod_cast hQ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have ht : ((start x).1 : ℝ) / den x = (scale x : ℝ)⁻¹ := by
    rw [start, den, hn]
    push_cast
    field_simp
  have hS : slack n x (start x).2 = diagonal (fun _ => (scale x : ℝ)) + -matB n x := by
    rw [slack, sub_eq_add_neg]
    congr 2
    funext i
    rw [point, start, hn, getD_map_range i.isLt]
    push_cast
    field_simp
  have hinv : (diagonal fun _ : Fin n => (scale x : ℝ))⁻¹ = diagonal fun _ => (scale x : ℝ)⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, mul_inv_cancel₀ hq'.ne', diagonal_one]
  have h0 : Centered (diagonal fun _ : Fin n => (scale x : ℝ)) (scale x : ℝ)⁻¹ 0 := by
    refine ⟨posDef_diagonal_iff.2 fun _ => hq', fun z => ?_⟩
    rw [hinv]
    simp
  rw [ht, hS]
  have h := h0.perturb (E := -matB n x) (ρ := 1 / 4) le_rfl hB.neg (by norm_num) (by norm_num) ?_
  · simpa using h
  · rw [hinv]
    set c := (scale x : ℝ)⁻¹ with hc
    have hc0 : 0 < c := inv_pos.2 hq'
    have e : trace (diagonal (fun _ : Fin n => c) * -matB n x *
        (diagonal (fun _ : Fin n => c) * -matB n x)) =
        ∑ i, ∑ j, (c * |matB n x i j|) ^ 2 := by
      rw [trace]
      refine sum_congr rfl fun i _ => ?_
      rw [diag_apply, Matrix.mul_apply]
      refine sum_congr rfl fun j _ => ?_
      have hs : matB n x j i = matB n x i j := by simpa using hB.apply i j
      rw [diagonal_mul, diagonal_mul, Matrix.neg_apply, Matrix.neg_apply, hs, mul_pow, sq_abs]
      ring
    have hb : c * ∑ i, ∑ j, |matB n x i j| ≤ 1 / 4 := by
      have h1 := sum_abs_matB_le n x
      have h2 : (4 * absSum x : ℝ) ≤ scale x := by
        rw [scale]; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (size x))
          (Nat.cast_nonneg (α := ℝ) x.2)]
      rw [hc, inv_mul_le_iff₀ hq']
      linarith
    rw [e]
    calc ∑ i, ∑ j, (c * |matB n x i j|) ^ 2
        ≤ ∑ i, (∑ j, c * |matB n x i j|) ^ 2 := sum_le_sum fun i _ =>
          sum_sq_le_sq_sum_of_nonneg fun j _ => mul_nonneg hc0.le (abs_nonneg _)
      _ ≤ (∑ i, ∑ j, c * |matB n x i j|) ^ 2 :=
          sum_sq_le_sq_sum_of_nonneg fun i _ =>
            sum_nonneg fun j _ => mul_nonneg hc0.le (abs_nonneg _)
      _ ≤ (1 / 4) ^ 2 := by
          refine pow_le_pow_left₀ (sum_nonneg fun i _ =>
            sum_nonneg fun j _ => mul_nonneg hc0.le (abs_nonneg _)) ?_ 2
          simpa only [mul_sum] using hb

/-! ### The coordinates of the points -/

/-- The diagonal of the inverse of a centered matrix, for a decrement below `1 / 2`. -/
theorem Centered.diag_bounds {S : Matrix (Fin n) (Fin n) ℝ} {t lam : ℝ} (h : Centered S t lam)
    (hlam : lam ≤ 1 / 2) (i : Fin n) : 0 < S⁻¹ i i ∧ S⁻¹ i i ≤ 2 * t ∧ t ≤ 3 / 2 * S⁻¹ i i := by
  have h1 := abs_le.1 (h.abs_diag_sub_le i)
  have h2 : 0 < S⁻¹ i i := h.posDef.inv.diag_pos
  have h3 : lam * S⁻¹ i i ≤ 1 / 2 * S⁻¹ i i := mul_le_mul_of_nonneg_right hlam h2.le
  exact ⟨h2, by linarith, by linarith⟩

/-- The entries of the inverse of a centered matrix. -/
theorem Centered.abs_inv_apply_le {S : Matrix (Fin n) (Fin n) ℝ} {t lam : ℝ}
    (h : Centered S t lam) (hlam : lam ≤ 1 / 2) (i j : Fin n) : |S⁻¹ i j| ≤ 2 * t := by
  obtain ⟨hi, hi', -⟩ := h.diag_bounds hlam i
  obtain ⟨hj, hj', -⟩ := h.diag_bounds hlam j
  refine abs_le_of_sq_le_sq ?_ (hi.le.trans hi')
  calc S⁻¹ i j ^ 2 ≤ S⁻¹ i i * S⁻¹ j j := sq_le_diag_mul_diag h.posDef.inv.posSemidef i j
    _ ≤ 2 * t * (2 * t) := mul_le_mul hi' hj' hj.le (hi.le.trans hi')
    _ = _ := by ring

/-- The coordinates of a point near the central path. -/
theorem Centered.abs_point_le {B : Matrix (Fin n) (Fin n) ℝ} {z : Fin n → ℝ} {t lam b : ℝ}
    (h : Centered (diagonal z - B) t lam) (hlam : lam ≤ 1 / 2) (ht : 0 < t)
    (hb : ∑ i, ∑ j, |B i j| ≤ b) (i : Fin n) : |z i| ≤ 3 / 2 * n / t + 6 * b := by
  set W := (diagonal z - B)⁻¹ with hW
  have hrow : ∀ i, |B i i| ≤ ∑ j, |B i j| := fun i =>
    single_le_sum (f := fun j => |B i j|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have hdiag : ∑ i, |B i i| ≤ b := (sum_le_sum fun i _ => hrow i).trans hb
  have hbi : |B i i| ≤ b :=
    (single_le_sum (f := fun i => |B i i|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans hdiag
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hbi
  -- the lower bound, from the diagonal of the slack
  have hlow : ∀ j, -|B j j| ≤ z j := fun j => by
    have h1 := h.posDef.diag_pos (i := j)
    rw [Matrix.sub_apply, diagonal_apply_eq] at h1
    linarith [neg_abs_le (B j j)]
  -- the trace of the slack times its inverse
  have htr : ∑ j, z j * W j j - ∑ j, ∑ l, B j l * W l j = n := by
    have h1 : trace ((diagonal z - B) * W) = n := by
      rw [hW, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h.posDef.isUnit), trace_one,
        Fintype.card_fin]
    have h2 : trace (diagonal z * W) = ∑ j, z j * W j j := by
      rw [trace]
      exact sum_congr rfl fun j _ => by rw [diag_apply, diagonal_mul]
    have h3 : trace (B * W) = ∑ j, ∑ l, B j l * W l j := by
      rw [trace]
      exact sum_congr rfl fun j _ => by rw [diag_apply, Matrix.mul_apply]
    rwa [Matrix.sub_mul, trace_sub, h2, h3] at h1
  have hBW : ∑ j, ∑ l, B j l * W l j ≤ 2 * t * b := by
    calc ∑ j, ∑ l, B j l * W l j ≤ ∑ j, ∑ l, 2 * t * |B j l| :=
          sum_le_sum fun j _ => sum_le_sum fun l _ => by
            refine (le_abs_self _).trans ?_
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (h.abs_inv_apply_le hlam l j) (abs_nonneg _)
      _ = 2 * t * ∑ j, ∑ l, |B j l| := by simp only [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by linarith)
  have hrest : -(2 * t * b) ≤ ∑ j ∈ univ.erase i, z j * W j j := by
    have h1 : ∑ j ∈ univ.erase i, -(2 * t * |B j j|) ≤ ∑ j ∈ univ.erase i, z j * W j j := by
      refine sum_le_sum fun j _ => ?_
      obtain ⟨h1, h2, -⟩ := h.diag_bounds hlam j
      have h3 := mul_le_mul_of_nonneg_right (hlow j) h1.le
      have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (B j j))
      linarith
    have h2 : ∑ j ∈ univ.erase i, |B j j| ≤ b :=
      (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => abs_nonneg _).trans hdiag
    rw [sum_neg_distrib, ← mul_sum] at h1
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * t)
    linarith
  have hsplit := add_sum_erase univ (fun j => z j * W j j) (mem_univ i)
  have hzi : z i * W i i ≤ n + 4 * t * b := by linarith
  obtain ⟨hW0, -, hWt⟩ := h.diag_bounds hlam i
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_le]
  constructor
  · have h1 := hlow i
    have h2 : 0 ≤ 3 / 2 * n / t := by positivity
    linarith
  · rw [← sub_le_iff_le_add, le_div_iff₀ ht]
    by_cases hz : z i ≤ 0
    · nlinarith [mul_nonneg hb0 ht.le]
    · have h1 : z i * t ≤ 3 / 2 * (z i * W i i) := by
        nlinarith [mul_le_mul_of_nonneg_left hWt (not_le.1 hz).le]
      nlinarith

/-! ### A round -/

/-- The integer quotient is within one of the quotient. -/
theorem abs_tdiv_sub_div_le (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    |((a.tdiv b : ℤ) : ℝ) - (a : ℝ) / b| ≤ 1 := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have h : (a : ℝ) = b * (a.tdiv b : ℤ) + (a.tmod b : ℤ) := by
    exact_mod_cast (Int.mul_tdiv_add_tmod a b).symm
  have e : ((a.tdiv b : ℤ) : ℝ) - (a : ℝ) / b = -((a.tmod b : ℤ) : ℝ) / b := by
    rw [eq_div_iff hb', sub_mul, div_mul_cancel₀ _ hb', h]
    ring
  rw [e, abs_div, abs_neg, div_le_one (abs_pos.2 hb')]
  have h1 : |a.tmod b| ≤ |b| := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.natAbs_tmod]
    exact_mod_cast (Nat.mod_lt _ (Int.natAbs_pos.2 hb)).le
  exact_mod_cast h1

/-- The Newton step with rounded coordinates, near the central path for the new parameter. -/
theorem centered_nextPoint (hn : size x = n) (hn0 : 0 < n)
    (hk : 0 < x.2) {m : ℕ} (hm : 8 * n ≤ m) (hmG : m ≤ goal x) {Z : List ℤ}
    (h : Centered (slack n x Z) ((m : ℝ) / den x) (13 / 32)) :
    Centered (slack n x (nextPoint x m Z)) ((m : ℝ) / den x) (1 / 4) := by
  have hq := scale_pos hn hn0 hk
  have hQ := den_pos hn hn0 hk
  have hq' : (0 : ℝ) < scale x := by exact_mod_cast hq
  have hQ' : (0 : ℝ) < den x := by exact_mod_cast hQ
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hk' : (0 : ℝ) < x.2 := by exact_mod_cast hk
  have hQe : (den x : ℝ) = 8 * n * scale x := by rw [den, hn]; push_cast; ring
  have hqk : (8 * n * x.2 + 4 * absSum x : ℝ) = scale x := by rw [scale, hn]; push_cast; ring
  have habs0 : (0 : ℝ) ≤ absSum x := Nat.cast_nonneg _
  set t : ℝ := (m : ℝ) / den x with ht
  have htlow : (scale x : ℝ)⁻¹ ≤ t := by
    have : (8 * n : ℝ) ≤ m := by exact_mod_cast hm
    rw [ht, le_div_iff₀ hQ', hQe]
    field_simp
    linarith
  have ht0 : 0 < t := (inv_pos.2 hq').trans_le htlow
  have hthigh : t ≤ 2 * n * x.2 := by
    have h1 : (m : ℝ) ≤ goal x := by exact_mod_cast hmG
    rw [goal, hn] at h1
    push_cast at h1
    rw [ht, div_le_iff₀ hQ']
    linarith
  obtain ⟨hD, -⟩ := slack_inv hn hQ.ne' h.posDef m
  obtain ⟨hD2, hd⟩ := newtonDir_spec hn hQ.ne' h.posDef m
  have hD2' : ((newtonL x m Z).2.1 : ℝ) ≠ 0 := by exact_mod_cast hD2
  -- the exact step
  have h1 := h.newton (by norm_num) (by norm_num) hd
  -- the rounded quotients
  let r : Fin n → ℤ := fun i => ((newtonL x m Z).1.2 * (newtonL x m Z).2.2.getD i 0).tdiv
    ((den x : ℤ) * den x * (newtonL x m Z).2.1)
  let e : Fin n → ℝ := fun i => (r i : ℝ) / den x - newtonDir n x m Z i
  have he : ∀ i, |e i| ≤ (den x : ℝ)⁻¹ := fun i => by
    have h2 := abs_tdiv_sub_div_le ((newtonL x m Z).1.2 * (newtonL x m Z).2.2.getD i 0)
      (b := (den x : ℤ) * den x * (newtonL x m Z).2.1)
      (mul_ne_zero (mul_ne_zero (by exact_mod_cast hQ.ne') (by exact_mod_cast hQ.ne')) hD2)
    have h3 : e i = (den x : ℝ)⁻¹ * ((r i : ℝ) -
        (((newtonL x m Z).1.2 * (newtonL x m Z).2.2.getD i 0 : ℤ) : ℝ) /
          (((den x : ℤ) * den x * (newtonL x m Z).2.1 : ℤ) : ℝ)) := by
      simp only [e, newtonDir]
      push_cast
      field_simp
    rw [h3, abs_mul, abs_of_pos (inv_pos.2 hQ')]
    exact mul_le_of_le_one_right (inv_pos.2 hQ').le h2
  -- the point without the bound
  let z' : Fin n → ℝ := fun i => ((Z.getD i 0 + r i : ℤ) : ℝ) / den x
  have hz' : diagonal z' - matB n x =
      slack n x Z + diagonal (newtonDir n x m Z) + diagonal e := by
    rw [slack, add_assoc, diagonal_add, sub_add_eq_add_sub, diagonal_add]
    congr 2
    funext i
    simp only [z', e, point]
    push_cast
    ring
  have h2 : Centered (diagonal z' - matB n x) t (1 / 4) := by
    rw [hz']
    refine (h1.perturb (E := diagonal e) (ρ := 1 / 16) (sq_nonneg _) (isHermitian_diagonal e)
      (by norm_num) (by norm_num) ?_).mono (by norm_num)
    set W := (slack n x Z + diagonal (newtonDir n x m Z))⁻¹ with hW
    have hWs : ∀ i j, W j i = W i j := fun i j => by
      simpa using h1.posDef.inv.isHermitian.apply i j
    have h3 : trace (W * diagonal e * (W * diagonal e)) = ∑ i, ∑ j, W i j ^ 2 * (e i * e j) := by
      rw [trace]
      refine sum_congr rfl fun i _ => ?_
      rw [diag_apply, Matrix.mul_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_diagonal, mul_diagonal, hWs i j]
      ring
    have h4 : ∀ i j, W i j ^ 2 * (e i * e j) ≤ (2 * t * (den x : ℝ)⁻¹) ^ 2 := fun i j => by
      have h5 : W i j ^ 2 ≤ (2 * t) ^ 2 :=
        sq_le_sq' (abs_le.1 (h1.abs_inv_apply_le (by norm_num) i j)).1
          (abs_le.1 (h1.abs_inv_apply_le (by norm_num) i j)).2
      have h6 : e i * e j ≤ (den x : ℝ)⁻¹ * (den x : ℝ)⁻¹ := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (he i) (he j) (abs_nonneg _) (inv_pos.2 hQ').le
      calc _ ≤ W i j ^ 2 * ((den x : ℝ)⁻¹ * (den x : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
        _ ≤ (2 * t) ^ 2 * ((den x : ℝ)⁻¹ * (den x : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = _ := by ring
    rw [h3]
    calc ∑ i, ∑ j, W i j ^ 2 * (e i * e j)
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * t * (den x : ℝ)⁻¹) ^ 2 :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => h4 i j
      _ = (n * (2 * t * (den x : ℝ)⁻¹)) ^ 2 := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (1 / 16) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hQ', hQe]
          nlinarith [mul_le_mul_of_nonneg_left hthigh (by linarith : (0 : ℝ) ≤ n),
            mul_nonneg (by linarith : (0 : ℝ) ≤ n) habs0]
  -- the bound is not reached
  have h3 : slack n x (nextPoint x m Z) = diagonal z' - matB n x := by
    rw [slack]
    congr 2
    funext i
    have h4 := h2.abs_point_le (by norm_num) ht0 (sum_abs_matB_le n x) i
    have h5 : (3 / 2 * n / t + 6 * absSum x : ℝ) ≤ 4 * n * scale x := by
      have h6 : (3 / 2 * n / t : ℝ) ≤ 3 / 2 * n * scale x := by
        rw [div_le_iff₀ ht0]
        have := mul_le_mul_of_nonneg_left htlow hq'.le
        rw [mul_inv_cancel₀ hq'.ne'] at this
        nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) hk'.le]
    have h7 : (Z.getD i 0 + r i).natAbs ≤ bound x := by
      have h8 : |((Z.getD i 0 + r i : ℤ) : ℝ)| ≤ bound x := by
        have h9 := h4.trans h5
        rw [abs_div, abs_of_pos hQ', div_le_iff₀ hQ'] at h9
        refine h9.trans (le_of_eq ?_)
        rw [bound, hn]
        push_cast
        ring
      rw [← Int.cast_abs, ← Nat.cast_natAbs] at h8
      exact_mod_cast h8
    rw [point, nextPoint, hn, getD_map_range i.isLt]
    have h10 : clamp x (Z.getD i 0 + r i) = Z.getD i 0 + r i := by rw [clamp, ite_eq_left h7]
    exact congrArg (fun v : ℤ => (v : ℝ) / den x) h10
  rw [h3]
  exact h2

/-- The next parameter is at most `goal x`, and larger by a factor at most `1 + 1 / (8 n)`. -/
theorem nextParam_bounds (hn : size x = n) {m : ℕ} (hmG : m ≤ goal x) :
    m ≤ nextParam x m ∧ nextParam x m ≤ goal x ∧ nextParam x m - m ≤ m / (8 * n) := by
  unfold nextParam
  rw [hn]
  generalize m / (8 * n) = c
  split_ifs with h <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **A round of the algorithm** stays near the central path. -/
theorem centered_step (hn : size x = n) (hn0 : 0 < n) (hk : 0 < x.2) {s : ℕ × List ℤ}
    (hm : 8 * n ≤ s.1) (hmG : s.1 ≤ goal x)
    (h : Centered (slack n x s.2) ((s.1 : ℝ) / den x) (1 / 4)) :
    8 * n ≤ (step x s).1 ∧ (step x s).1 ≤ goal x ∧
      Centered (slack n x (step x s).2) (((step x s).1 : ℝ) / den x) (1 / 4) := by
  obtain ⟨h1, h2, h3⟩ := nextParam_bounds hn hmG
  have h4 : 8 * n ≤ nextParam x s.1 := hm.trans h1
  refine ⟨h4, h2, centered_nextPoint hn hn0 hk h4 h2 ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hQ' : (0 : ℝ) < den x := by exact_mod_cast den_pos hn hn0 hk
  have hm' : (0 : ℝ) < s.1 := by
    have : 0 < s.1 := by omega
    exact_mod_cast this
  have h5 : |(nextParam x s.1 : ℝ) / den x - (s.1 : ℝ) / den x| ≤
      (8 * n : ℝ)⁻¹ * ((s.1 : ℝ) / den x) := by
    have h6 : (nextParam x s.1 : ℝ) - s.1 ≤ (s.1 : ℝ) / (8 * n) := by
      have h7 : ((nextParam x s.1 - s.1 : ℕ) : ℝ) ≤ ((s.1 / (8 * n) : ℕ) : ℝ) := by
        exact_mod_cast h3
      rw [Nat.cast_sub h1] at h7
      refine h7.trans (Nat.cast_div_le.trans (le_of_eq ?_))
      push_cast
      rfl
    have h8 : (0 : ℝ) ≤ (nextParam x s.1 : ℝ) - s.1 := sub_nonneg.2 (by exact_mod_cast h1)
    rw [← sub_div, abs_of_nonneg (div_nonneg h8 hQ'.le), ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (h6.trans (le_of_eq ?_)) hQ'.le
    rw [div_eq_inv_mul]
  refine (h.retarget (div_pos hm' hQ') h5).mono ?_
  rw [Fintype.card_fin]
  have h6 : √(n : ℝ) ≤ n := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h7 : (8 * n : ℝ)⁻¹ * (√(n : ℝ) + 1 / 4) ≤ 5 / 32 := by
    rw [inv_mul_le_iff₀ (by linarith)]
    linarith
  linarith

/-- A round multiplies a lower bound `r` of the parameter by `1 + 1 / (16 n)`, until the last
parameter is reached. -/
theorem le_param_step (hn : size x = n) (hn0 : 0 < n) {m : ℕ} (hm : 8 * n ≤ m) {r : ℝ}
    (h : min (goal x : ℝ) r ≤ m) :
    min (goal x : ℝ) (r * (1 + (16 * n : ℝ)⁻¹)) ≤ nextParam x m := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hinv : (0 : ℝ) < (16 * n : ℝ)⁻¹ := inv_pos.2 (by linarith)
  unfold nextParam
  rw [hn]
  split_ifs with hc
  · exact min_le_left _ _
  · have h1 : (m : ℝ) < goal x := by
      have : m < goal x := (Nat.le_add_right _ _).trans_lt (not_le.1 hc)
      exact_mod_cast this
    have h2 : r ≤ m := by
      rcases min_le_iff.1 h with h' | h'
      · exact absurd h' (not_le.2 h1)
      · exact h'
    refine (min_le_right _ _).trans ?_
    -- the quotient is at least half of `m / (8 n)`
    have h3 : m ≤ 16 * n * (m / (8 * n)) := by
      have h4 := Nat.div_add_mod m (8 * n)
      have h5 := Nat.mod_lt m (by omega : 0 < 8 * n)
      have h6 : 1 ≤ m / (8 * n) := (Nat.one_le_div_iff (by omega)).2 hm
      nlinarith
    have h4 : (m : ℝ) ≤ 16 * n * ((m / (8 * n) : ℕ) : ℝ) := by exact_mod_cast h3
    have h5 : (m : ℝ) * (16 * n : ℝ)⁻¹ ≤ ((m / (8 * n) : ℕ) : ℝ) := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      linarith
    calc r * (1 + (16 * n : ℝ)⁻¹) ≤ m * (1 + (16 * n : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = m + m * (16 * n : ℝ)⁻¹ := by ring
      _ ≤ m + ((m / (8 * n) : ℕ) : ℝ) := by linarith
      _ = _ := by push_cast; rfl

theorem start_le_goal (hn : size x = n) (hn0 : 0 < n) (hk : 0 < x.2) :
    8 * n ≤ goal x := by
  have hq := scale_pos hn hn0 hk
  rw [goal, den, hn]
  have h1 : 1 ≤ 2 * n * x.2 * scale x := Nat.succ_le_of_lt (by positivity)
  calc 8 * n = 8 * n * 1 := (Nat.mul_one _).symm
    _ ≤ 8 * n * (2 * n * x.2 * scale x) := Nat.mul_le_mul_left _ h1
    _ = _ := by ring

/-- The points of the path. -/
theorem iterate_step_spec (hn : size x = n) (hB : (matB n x).IsHermitian) (hn0 : 0 < n)
    (hk : 0 < x.2) (j : ℕ) :
    8 * n ≤ ((step x)^[j] (start x)).1 ∧ ((step x)^[j] (start x)).1 ≤ goal x ∧
      Centered (slack n x ((step x)^[j] (start x)).2)
        ((((step x)^[j] (start x)).1 : ℝ) / den x) (1 / 4) ∧
      min (goal x : ℝ) (8 * n * (1 + (16 * n : ℝ)⁻¹) ^ j) ≤ ((step x)^[j] (start x)).1 := by
  induction j with
  | zero =>
    rw [Function.iterate_zero, id]
    have h1 : (start x).1 = 8 * n := by rw [start, hn]
    refine ⟨h1.ge, h1.le.trans (start_le_goal hn hn0 hk), centered_start hn hB hn0 hk, ?_⟩
    rw [h1, pow_zero, mul_one]
    refine (min_le_right _ _).trans (le_of_eq ?_)
    push_cast
    rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨h5, h6, h7⟩ := centered_step hn hn0 hk h1 h2 h3
    refine ⟨h5, h6, h7, ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact le_param_step hn hn0 h1 h4

/-- **The end of the path**: the parameter is `2 n k`, and the point is near the central path. -/
theorem run_spec (hn : size x = n) (hB : (matB n x).IsHermitian) (hn0 : 0 < n) (hk : 0 < x.2) :
    (run x).1 = goal x ∧ ((run x).1 : ℝ) / den x = 2 * n * x.2 ∧
      Centered (slack n x (run x).2) (2 * n * x.2) (1 / 4) := by
  obtain ⟨-, h2, h3, h4⟩ := iterate_step_spec hn hB hn0 hk (rounds x)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hQ' : (0 : ℝ) < den x := by exact_mod_cast den_pos hn hn0 hk
  set N : ℕ := 2 * n * x.2 * scale x with hN
  have hgoal : (goal x : ℝ) = 8 * n * N := by
    rw [hN, goal, den, hn]
    push_cast
    ring
  have hgrow : (N : ℝ) ≤ (1 + (16 * n : ℝ)⁻¹) ^ rounds x := by
    have h5 : (2 : ℝ) ≤ (1 + (16 * n : ℝ)⁻¹) ^ (16 * n) := by
      have h6 := one_add_mul_le_pow (a := (16 * n : ℝ)⁻¹)
        (by have := inv_pos.2 (by linarith : (0 : ℝ) < 16 * n); linarith) (16 * n)
      refine le_trans (le_of_eq ?_) h6
      push_cast
      rw [mul_inv_cancel₀ (by linarith)]
      norm_num
    have h7 : (N : ℝ) ≤ 2 ^ N.size := by exact_mod_cast (Nat.lt_size_self N).le
    rw [rounds, hn, pow_mul]
    exact h7.trans (pow_le_pow_left₀ (by norm_num) h5 _)
  have h5 : (goal x : ℝ) ≤ (run x).1 := by
    refine le_trans (le_min le_rfl ?_) h4
    rw [hgoal]
    exact mul_le_mul_of_nonneg_left hgrow (by linarith)
  have h6 : (run x).1 = goal x := le_antisymm h2 (by exact_mod_cast h5)
  have h7 : ((run x).1 : ℝ) / den x = 2 * n * x.2 := by
    rw [h6, goal, hn]
    push_cast
    field_simp
  exact ⟨h6, h7, h7 ▸ h3⟩

end Path

end ElliptopeSDP
