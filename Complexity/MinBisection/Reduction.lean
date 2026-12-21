module

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Garey, Johnson and Stockmeyer's reduction from Simple Max Cut to Minimum Bisection

M. R. Garey, D. S. Johnson, L. Stockmeyer, *Some simplified NP-complete graph problems*, Theor.
Comput. Sci. 1 (1976) 237–267, Theorem 1.3. A graph `G` on `n` vertices is given `n` further
vertices `u₁, …, uₙ`, without edges, and the result is complemented: two distinct vertices are
adjacent in `G'` (`MinBisection.paddedCompl`) unless they are joined by an edge of `G`. A set of
`n` of the `2n` vertices of `G'` has `n²` pairs with its complement, and those that are not edges of
`G'` are the edges of `G` between the two sides. Every set of vertices of `G` extends to `n`
vertices of `G'` by some of the `uᵢ`. So `G` has a cut of at least `W ≤ n²` edges exactly when `G'`
has a bisection of at most `n² - W` edges.

The problem of the source, Minimum Cut into Equal-Sized Subsets, has moreover two distinguished
vertices that the two sides must separate, `u₁` and `uₙ` for `G'`. For `W ≥ 1`, both sides of a cut
of `W` edges are nonempty, so the `uᵢ` can be shared out in this way
(`MinBisection.exists_cut_iff_separating`). Minimum Bisection has no distinguished vertices, and the
same argument proves `MinBisection.exists_cut_iff`, also for `W = 0`.

## Main definitions

* `MinBisection.paddedCompl G U`: the complement of `G` together with the isolated vertices `U`.

## Main results

* `MinBisection.card_interedges_paddedCompl_add`: the edges of `G'` between a set and its
  complement, with those of `G`, are as many as the pairs.
* `MinBisection.exists_cut_iff`: `G` has a cut of at least `W` edges exactly when `G'` has a
  bisection of at most `n² - W` edges.
* `MinBisection.exists_cut_iff_separating`: the same for the bisections that separate two given
  further vertices, as in the source.
-/

@[expose] public section

namespace MinBisection

open Finset SimpleGraph

variable {V : Type*}

/-- The graph `G'` of the reduction: the complement of `G` together with the isolated vertices
`U`. -/
def paddedCompl (G : SimpleGraph V) (U : Type*) : SimpleGraph (V ⊕ U) :=
  (G ⊕g (⊥ : SimpleGraph U))ᶜ

variable {U : Type*} {G : SimpleGraph V}

/-- Vertices of `G` are adjacent in `G'` when they are distinct and not adjacent in `G`. -/
@[simp]
theorem paddedCompl_adj_inl_inl {u v : V} :
    (paddedCompl G U).Adj (.inl u) (.inl v) ↔ u ≠ v ∧ ¬G.Adj u v := by
  simp [paddedCompl]

/-- A vertex of `G` is adjacent in `G'` to every further vertex. -/
@[simp]
theorem paddedCompl_adj_inl_inr {u : V} {v : U} : (paddedCompl G U).Adj (.inl u) (.inr v) := by
  simp [paddedCompl]

/-- A further vertex is adjacent in `G'` to every vertex of `G`. -/
@[simp]
theorem paddedCompl_adj_inr_inl {u : U} {v : V} : (paddedCompl G U).Adj (.inr u) (.inl v) := by
  simp [paddedCompl]

/-- The further vertices are adjacent in `G'` to each other. -/
@[simp]
theorem paddedCompl_adj_inr_inr {u v : U} :
    (paddedCompl G U).Adj (.inr u) (.inr v) ↔ u ≠ v := by
  simp [paddedCompl]

variable [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [DecidableRel G.Adj]
  [DecidableRel (paddedCompl G U).Adj]

/-- The pairs between a set of vertices of `G'` and its complement are the edges of `G'` between
them and the edges of `G` between their traces on the vertices of `G`. -/
theorem card_interedges_paddedCompl_add (S : Finset (V ⊕ U)) :
    #((paddedCompl G U).interedges S Sᶜ) + #(G.interedges S.toLeft S.toLeftᶜ) = #S * #Sᶜ := by
  classical
  have h := card_interedges_add_card_interedges_compl (G ⊕g (⊥ : SimpleGraph U))
    (disjoint_compl_right (a := S))
  have hG : #((G ⊕g (⊥ : SimpleGraph U)).interedges S Sᶜ) =
      #(G.interedges S.toLeft S.toLeftᶜ) := by
    let e : V × V ↪ (V ⊕ U) × (V ⊕ U) := Function.Embedding.inl.prodMap Function.Embedding.inl
    rw [← card_map e]
    congr 1
    ext ⟨a, b⟩
    simp only [mem_interedges_iff, mem_map, mem_compl, mem_toLeft, Prod.exists]
    constructor
    · rcases a with a | a <;> rcases b with b | b <;> rintro ⟨ha, hb, hab⟩ <;> simp at hab
      exact ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
    · rintro ⟨u, v, ⟨hu, hv, huv⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨hu, hv, by simpa using huv⟩
  rw [← h, ← hG, add_comm]
  congr!

omit [DecidableEq V] [DecidableEq U] in
/-- Every set of vertices of `G` is the trace of half of the vertices of `G'`, when the further
vertices are as many as those of `G`. -/
theorem exists_toLeft_eq (hU : Fintype.card U = Fintype.card V) (S : Finset V) :
    ∃ S' : Finset (V ⊕ U), S'.toLeft = S ∧ #S' = Fintype.card V := by
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset U)) (n := Fintype.card V - #S)
    (by rw [card_univ, hU]; omega)
  exact ⟨S.disjSum T, toLeft_disjSum, by rw [card_disjSum, hT]; have := card_le_univ S; omega⟩

/-- **The equivalence for bisections without distinguished vertices** (`gjs-cut`), by the argument
of Garey, Johnson and Stockmeyer (1976, Theorem 1.3), whose problem has two distinguished vertices:
a graph `G` on `n` vertices has a cut of at least `W ≤ n²` edges exactly when `G'` has a bisection
of at most `n² - W` edges. -/
theorem exists_cut_iff (hU : Fintype.card U = Fintype.card V) {W : ℕ}
    (hW : W ≤ Fintype.card V * Fintype.card V) :
    (∃ S : Finset V, W ≤ #(G.interedges S Sᶜ)) ↔
      ∃ S : Finset (V ⊕ U), 2 * #S = Fintype.card (V ⊕ U) ∧
        #((paddedCompl G U).interedges S Sᶜ) ≤ Fintype.card V * Fintype.card V - W := by
  have key (S : Finset (V ⊕ U)) (hS : #S = Fintype.card V) :
      #((paddedCompl G U).interedges S Sᶜ) + #(G.interedges S.toLeft S.toLeftᶜ) =
        Fintype.card V * Fintype.card V := by
    rw [card_interedges_paddedCompl_add, card_compl, hS, Fintype.card_sum, hU, Nat.add_sub_cancel]
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨S', rfl, hS'⟩ := exists_toLeft_eq hU S
    exact ⟨S', by rw [Fintype.card_sum, hU, hS']; omega, by have := key S' hS'; omega⟩
  · rintro ⟨S, hS, hcut⟩
    rw [Fintype.card_sum, hU] at hS
    exact ⟨S.toLeft, by have := key S (by omega); omega⟩

/-- **The equivalence of Theorem 1.3** (`gjs-cut`, Garey, Johnson, Stockmeyer 1976), with the
distinguished vertices of the source: for `1 ≤ W ≤ n²`, a graph `G` on `n` vertices has a cut of at
least `W` edges exactly when `G'` has a bisection of at most `n² - W` edges that separates two given
further vertices `a` and `b`. -/
theorem exists_cut_iff_separating (hU : Fintype.card U = Fintype.card V) {W : ℕ} (hW0 : 0 < W)
    (hW : W ≤ Fintype.card V * Fintype.card V) {a b : U} (hab : a ≠ b) :
    (∃ S : Finset V, W ≤ #(G.interedges S Sᶜ)) ↔
      ∃ S : Finset (V ⊕ U), .inr a ∈ S ∧ .inr b ∉ S ∧ 2 * #S = Fintype.card (V ⊕ U) ∧
        #((paddedCompl G U).interedges S Sᶜ) ≤ Fintype.card V * Fintype.card V - W := by
  constructor
  · rintro ⟨S, hS⟩
    -- both sides of the cut are nonempty, so `a` and `b` can be put on different sides
    have h0 : 0 < #S * #Sᶜ := (hW0.trans_le hS).trans_le (G.card_interedges_le_mul S Sᶜ)
    have h1 : 0 < #S := Nat.pos_of_mul_pos_right h0
    have h2 : 0 < #Sᶜ := Nat.pos_of_mul_pos_left h0
    have h3 := card_add_card_compl S
    obtain ⟨T, haT, hTb, hT⟩ := exists_subsuperset_card_eq (s := {a}) (t := univ.erase b)
      (n := Fintype.card V - #S) (by simpa using hab) (by simp; omega)
      (by rw [card_erase_of_mem (mem_univ b), card_univ, hU]; omega)
    refine ⟨S.disjSum T, by simpa using haT (mem_singleton_self a), fun h => ?_, ?_, ?_⟩
    · exact (mem_erase.1 (hTb (inr_mem_disjSum.1 h))).1 rfl
    · rw [card_disjSum, hT, Fintype.card_sum, hU]; omega
    · have h := card_interedges_paddedCompl_add (G := G) (S.disjSum T)
      rw [toLeft_disjSum, card_compl (S.disjSum T), card_disjSum, hT, Fintype.card_sum, hU,
        show #S + (Fintype.card V - #S) = Fintype.card V by omega, Nat.add_sub_cancel] at h
      omega
  · rintro ⟨S, -, -, h⟩
    exact (exists_cut_iff hU hW).2 ⟨S, h⟩

/-- A cut of a graph on `n` vertices has at most `n²` edges. -/
theorem card_interedges_compl_le (S : Finset V) :
    #(G.interedges S Sᶜ) ≤ Fintype.card V * Fintype.card V :=
  (card_interedges_le_mul G S Sᶜ).trans (Nat.mul_le_mul (card_le_univ _) (card_le_univ _))

end MinBisection
