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
vertices that the two sides must separate, `u₁` and `uₙ` for `G'`. Minimum Bisection has none, and
the two directions of the source's proof are those of `MinBisection.exists_cut_iff`.

## Main definitions

* `MinBisection.paddedCompl G U`: the complement of `G` together with the isolated vertices `U`.

## Main results

* `MinBisection.card_interedges_paddedCompl_add`: the edges of `G'` between a set and its
  complement, with those of `G`, are as many as the pairs.
* `MinBisection.exists_cut_iff`: `G` has a cut of at least `W` edges exactly when `G'` has a
  bisection of at most `n² - W` edges.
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

/-- **Theorem 1.3** (Garey, Johnson, Stockmeyer 1976), without distinguished vertices: a graph `G`
on `n` vertices has a cut of at least `W ≤ n²` edges exactly when `G'` has a bisection of at most
`n² - W` edges. -/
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

/-- A cut of a graph on `n` vertices has at most `n²` edges. -/
theorem card_interedges_compl_le (S : Finset V) :
    #(G.interedges S Sᶜ) ≤ Fintype.card V * Fintype.card V :=
  (card_interedges_le_mul G S Sᶜ).trans (Nat.mul_le_mul (card_le_univ _) (card_le_univ _))

end MinBisection
