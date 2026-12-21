module

public import Complexity.MinBisection.Problem
public import Complexity.MinBisection.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Minimum Bisection is NP-complete

The reduction of M. R. Garey, D. S. Johnson and L. Stockmeyer (*Some simplified NP-complete graph
problems*, Theor. Comput. Sci. 1 (1976) 237–267, Theorem 1.3) from Simple Max Cut, on encoded
instances, for bisections without distinguished vertices. The source proves that Simple Max Cut is
NP-hard by its Theorems 1.1 and 1.2, through the maximum satisfiability of clauses of two literals.
Here this is `Cslib.Complexity.SimpleMaxCut_npHard` of the CSLib frontier library, which reduces
from not-all-equal satisfiability with three literals per clause, through a multigraph whose edges
are subdivided.

For a graph `G` with `n` distinct declared vertices and a bound `W`, the vertices of `G'`
(`MinBisection.paddedCompl`) are numbered `0, …, 2n - 1`: first those of `G`, in the order of
their first declarations, and then the `n` further ones. The bound is `n² - W`. The source does not
treat the case `W > n²`: no cut of `G` has `W` edges, and the output is a single edge with the bound
`0`, which has no bisection. Bounds are positive in the source and may be zero here.

Every output is the instance of a simple graph on `Fin (2 * m)`, so Minimum Bisection is hard on
these graphs (`MinBisection_npHard_simpleGraph`).

## Main definitions

* `MinBisection.numberedCompl G`: the graph `G'` on `Fin (2 * n)`.
* `MinBisection.ofMaxCut`: the reduction.

## Main results

* `MinBisection.ofMaxCut_mem_iff`: correctness of the reduction.
* `MinBisection.computableInPolyTime_ofMaxCut`: the reduction is computable in polynomial time.
* `MinBisection_npHard`, `MinBisection_npComplete`: **Minimum Bisection is NP-complete**, by the
  argument of Garey, Johnson and Stockmeyer.
* `MinBisection_npHard_simpleGraph`: every problem of `NP` reduces in polynomial time to the
  question whether a simple graph on `Fin (2 * m)` has a set of `m` vertices with at most `K` edges
  to its complement.
-/

@[expose] public section

open Cslib Cslib.Complexity Turing.MultiTapeTM

namespace MinBisection

open Finset

/-! ### The graph of the reduction, numbered -/

/-- Adjacency in `G'` of two distinct numbers below `2 * n`, for the `n` distinct vertices of `G`:
they are adjacent unless both are below `n` and number adjacent vertices of `G`. -/
def numberedAdj (G : Graph) (i j : ℕ) : Bool :=
  !(decide (i < G.distinctVertices.length) && decide (j < G.distinctVertices.length) &&
    G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0))

theorem numberedAdj_comm (G : Graph) (i j : ℕ) : numberedAdj G i j = numberedAdj G j i := by
  have h : ∀ u v, G.adjBool u v = G.adjBool v u := fun u v => by
    rw [Bool.eq_iff_iff, Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff,
      SimpleGraph.adj_comm]
  rw [numberedAdj, numberedAdj, h, Bool.and_comm (decide (i < _))]

/-- The graph `G'` of the reduction, on `Fin (2 * n)` for a graph `G` with `n` distinct vertices:
the vertices of `G` come first, and the `n` further ones follow. -/
def numberedCompl (G : Graph) : SimpleGraph (Fin (2 * G.distinctVertices.length)) where
  Adj i j := i ≠ j ∧ numberedAdj G i j = true
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [numberedAdj_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (G : Graph) : DecidableRel (numberedCompl G).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ numberedAdj G i j = true))

/-- The numbering of the vertices of `G'`. -/
def numbering (G : Graph) : {v // v ∈ G.vertices} ⊕ Fin G.distinctVertices.length ≃
    Fin (2 * G.distinctVertices.length) :=
  ((G.vertexEquiv.symm.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (two_mul _).symm)

theorem numbering_inl (G : Graph) (i : Fin G.distinctVertices.length) :
    (numbering G (.inl (G.vertexEquiv i))).val = i := by
  simp [numbering]

theorem numbering_inr (G : Graph) (i : Fin G.distinctVertices.length) :
    (numbering G (.inr i)).val = i + G.distinctVertices.length := by
  simp [numbering]

/-- The numbered graph is the graph `G'` of the reduction. -/
def numberedComplIso (G : Graph) :
    paddedCompl G.induced (Fin G.distinctVertices.length) ≃g numberedCompl G where
  toEquiv := numbering G
  map_rel_iff' := by
    intro a b
    change (numbering G a ≠ numbering G b ∧ _) ↔ _
    rw [(numbering G).injective.ne_iff]
    rcases a with a | a <;> rcases b with b | b
    · obtain ⟨i, rfl⟩ := G.vertexEquiv.surjective a
      obtain ⟨j, rfl⟩ := G.vertexEquiv.surjective b
      rw [numbering_inl, numbering_inl, paddedCompl_adj_inl_inl, Graph.induced_adj,
        Graph.vertexEquiv_apply, Graph.vertexEquiv_apply, ← Graph.adjBool_eq_true_iff]
      simp [numberedAdj]
    · obtain ⟨i, rfl⟩ := G.vertexEquiv.surjective a
      rw [numbering_inl, numbering_inr]
      simp [numberedAdj]
    · obtain ⟨j, rfl⟩ := G.vertexEquiv.surjective b
      rw [numbering_inl, numbering_inr]
      simp [numberedAdj]
    · rw [numbering_inr, numbering_inr]
      simp [numberedAdj]

/-! ### The reduction on encoded instances -/

/-- **The reduction** from Simple Max Cut to Minimum Bisection: the graph `G'` with the bound
`n² - W`, for a graph `G` with `n` distinct vertices and a bound `W ≤ n²`; a single edge with the
bound `0` when `W > n²`. -/
def ofMaxCut (x : SimpleMaxCutInstance) : MinBisectionInstance :=
  if x.bound ≤ x.graph.distinctVertices.length * x.graph.distinctVertices.length then
    ofSimpleGraph (numberedCompl x.graph)
      (x.graph.distinctVertices.length * x.graph.distinctVertices.length - x.bound)
  else ofSimpleGraph (⊤ : SimpleGraph (Fin (2 * 1))) 0

/-- A single edge has no bisection without edges between the two sides. -/
theorem ofSimpleGraph_top_not_mem :
    ofSimpleGraph (⊤ : SimpleGraph (Fin (2 * 1))) 0 ∉ MinBisection := by
  rw [ofSimpleGraph_mem_iff]
  decide

/-- **Correctness of the reduction.** -/
theorem ofMaxCut_mem_iff (x : SimpleMaxCutInstance) :
    ofMaxCut x ∈ MinBisection ↔ x ∈ SimpleMaxCut := by
  classical
  have hcard : Fintype.card {v // v ∈ x.graph.vertices} = x.graph.distinctVertices.length := by
    rw [Graph.card_vertexSubtype, Graph.length_distinctVertices]
  have hU : Fintype.card (Fin x.graph.distinctVertices.length) =
      Fintype.card {v // v ∈ x.graph.vertices} := by rw [hcard, Fintype.card_fin]
  unfold ofMaxCut
  split_ifs with h
  · have h1 := exists_cut_iff (G := x.graph.induced) hU (W := x.bound) (by rwa [hcard])
    have h2 := exists_bisection_iff_of_iso (numberedComplIso x.graph)
      (x.graph.distinctVertices.length * x.graph.distinctVertices.length - x.bound)
    rw [hcard] at h1
    rw [ofSimpleGraph_mem_iff]
    refine Iff.trans ?_ h1.symm
    simpa only [Fintype.card_fin] using h2.symm
  · refine ⟨fun hx => absurd hx ofSimpleGraph_top_not_mem, fun ⟨S, hS⟩ => absurd ?_ h⟩
    rw [← hcard]
    exact hS.trans (card_interedges_compl_le S)

/-- The vertices of `G'` are listed in polynomial time. -/
theorem computableInPolyTime_numberedVertices :
    ComputableInPolyTime (fun G : Graph => List.range (2 * G.distinctVertices.length)) encGraph
      (encList encNat) := by
  have hn : ComputableInPolyTime (fun G : Graph => 2 * G.distinctVertices.length) encGraph
      encUnary := .unary_mul' (.const 2) (by fun_prop)
  exact ComputableInPolyTime.range_binary.comp hn

/-- The edges of `G'` are listed in polynomial time. -/
theorem computableInPolyTime_edgeList_numberedCompl :
    ComputableInPolyTime (fun G : Graph => edgeList (numberedCompl G)) encGraph encEdgeList := by
  have hn : ComputableInPolyTime (fun G : Graph => 2 * G.distinctVertices.length) encGraph
      encUnary := .unary_mul' (.const 2) (by fun_prop)
  have hedges : ComputableInPolyTime (fun p : Graph × ℕ => (List.range p.2).flatMap fun i =>
      ((List.range p.2).filter fun j => decide (i < j) && numberedAdj p.1 i j).map fun j => (i, j))
      (encProd encGraph encUnary) encEdgeList := by
    unfold numberedAdj
    fun_prop
  have hpair : ComputableInPolyTime (fun G : Graph => (G, 2 * G.distinctVertices.length)) encGraph
    (encProd encGraph encUnary) := ComputableInPolyTime.id'.prod hn
  have h := hedges.comp hpair
  simp only [Function.comp_def] at h
  convert h using 2 with G
  exact edgeList_eq fun _ _ hij => (and_iff_right hij.ne).symm

/-- The reduction is computable in polynomial time (`gjs-poly`, which Garey, Johnson and Stockmeyer
leave to the reader). -/
theorem computableInPolyTime_ofMaxCut :
    ComputableInPolyTime ofMaxCut encSimpleMaxCut encMinBisection := by
  have key (R : Graph → List ℕ) (E : Graph → List (ℕ × ℕ)) (y : MinBisectionInstance)
      (hR : ComputableInPolyTime R encGraph (encList encNat))
      (hE : ComputableInPolyTime E encGraph encEdgeList) :
      ComputableInPolyTime (fun x : SimpleMaxCutInstance =>
        if x.bound ≤ x.graph.distinctVertices.length * x.graph.distinctVertices.length then
          (⟨⟨R x.graph, E x.graph⟩, x.graph.distinctVertices.length *
            x.graph.distinctVertices.length - x.bound⟩ : MinBisectionInstance)
        else y) encSimpleMaxCut encMinBisection := by
    fun_prop
  exact key _ _ _ computableInPolyTime_numberedVertices computableInPolyTime_edgeList_numberedCompl

/-- `SimpleMaxCut` reduces to `MinBisection` in polynomial time (`gjs-thm1.3`), by the argument of
Garey, Johnson and Stockmeyer (1976, Theorem 1.3), whose problem has two distinguished vertices. -/
theorem polyTimeReducible_SimpleMaxCut :
    PolyTimeReducible encSimpleMaxCut encMinBisection SimpleMaxCut MinBisection :=
  ⟨ofMaxCut, computableInPolyTime_ofMaxCut, fun x => (ofMaxCut_mem_iff x).symm⟩

/-- Every output of the reduction is the instance of a simple graph on `Fin (2 * m)`. -/
theorem exists_ofMaxCut_eq (x : SimpleMaxCutInstance) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin (2 * m))) (_ : DecidableRel G.Adj) (K : ℕ),
      ofMaxCut x = ofSimpleGraph G K := by
  unfold ofMaxCut
  split_ifs
  exacts [⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩]

end MinBisection

/-! ### NP-completeness -/

/-- **Minimum Bisection is NP-hard**, by the reduction of Garey, Johnson and Stockmeyer (1976,
Theorem 1.3) from Simple Max Cut, without their distinguished vertices. -/
theorem MinBisection_npHard : NPHard encMinBisection MinBisection :=
  SimpleMaxCut_npHard.trans MinBisection.polyTimeReducible_SimpleMaxCut

/-- **Minimum Bisection is NP-complete** (`gjs-complete`), by the argument of Garey, Johnson and
Stockmeyer (1976, Theorem 1.3), whose problem has two distinguished vertices: given a simple graph
and a number `K` in binary, deciding whether some set of half of the vertices has at most `K` edges
to its complement is NP-complete. -/
theorem MinBisection_npComplete : NPComplete encMinBisection MinBisection :=
  ⟨MinBisection.mem_NP, MinBisection_npHard⟩

open Finset in
/-- **Minimum Bisection is NP-hard on simple graphs with the vertices `Fin (2 * m)`.** Every problem
`A` of `NP` has a map `f`, computable in polynomial time, whose value at each `a` is the instance of
a graph `G` on `Fin (2 * m)` and a bound `K` (the numbers `0, …, 2 * m - 1`, the edge list of `G`
and `K`) such that `a ∈ A` exactly when some set of `m` vertices of `G` has at most `K` edges to its
complement. -/
theorem MinBisection_npHard_simpleGraph {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ NP enc) :
    ∃ f : α → MinBisectionInstance, ComputableInPolyTime f enc encMinBisection ∧
      ∀ a, ∃ (m : ℕ) (G : SimpleGraph (Fin (2 * m))) (_ : DecidableRel G.Adj) (K : ℕ),
        f a = MinBisection.ofSimpleGraph G K ∧
          (a ∈ A ↔ ∃ S : Finset (Fin (2 * m)), #S = m ∧ #(G.interedges S Sᶜ) ≤ K) := by
  obtain ⟨g, hg, h⟩ := SimpleMaxCut_npHard enc A hA
  refine ⟨MinBisection.ofMaxCut ∘ g, MinBisection.computableInPolyTime_ofMaxCut.comp hg,
    fun a => ?_⟩
  obtain ⟨m, G, hG, K, heq⟩ := MinBisection.exists_ofMaxCut_eq (g a)
  refine ⟨m, G, hG, K, heq, ?_⟩
  rw [h a, ← MinBisection.ofMaxCut_mem_iff, heq, MinBisection.ofSimpleGraph_mem_iff]
  simp only [Nat.mul_left_cancel_iff two_pos]
