module

public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Minimum Bisection as a decision problem

An instance is a graph (`Cslib.Complexity.Graph`), read as the simple graph on its declared
vertices, and a bound `K` in binary. It belongs to the problem when some set of exactly half of the
vertices has at most `K` edges to its complement. The edges between a set `S` and its complement are
counted by Mathlib's `SimpleGraph.interedges S Sᶜ`: an edge `{u, v}` with `u ∈ S` and `v ∉ S` is
counted once, as the pair `(u, v)`. A graph with an odd number of vertices has no bisection, and the
graph without vertices has the empty one. The bound may be zero.

This is Minimum Cut into Equal-Sized Subsets (M. R. Garey, D. S. Johnson, L. Stockmeyer, *Some
simplified NP-complete graph problems*, Theor. Comput. Sci. 1 (1976) 237–267) without its two
distinguished vertices, which the two sides must separate. In M. R. Garey, D. S. Johnson, *Computers
and Intractability* (1979), it is Minimum Cut into Bounded Sets (ND17) with unit weights and sides
of at most half of the vertices, again without the distinguished vertices.

## Main definitions

* `MinBisectionInstance`, `encMinBisection`, `MinBisection`: instances, their binary encoding and
  the problem.
* `MinBisection.ofSimpleGraph G K`: the instance of a simple graph `G` on `Fin n`, with the vertices
  `0, …, n - 1` and the list of the edges of `G`.

## Main results

* `MinBisection.mem_iff_of_iso`: whether an instance belongs to the problem depends only on the
  isomorphism class of its graph.
* `MinBisection.ofSimpleGraph_mem_iff`: the instance of `G : SimpleGraph (Fin n)` belongs to the
  problem exactly when some `S : Finset (Fin n)` with `2 * #S = n` has at most `K` edges to its
  complement.
* `MinBisection.mem_NP`: the problem belongs to `NP`. A certificate marks one side, by a bit for
  each position of the list of vertices.
-/

@[expose] public section

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- An instance of **Minimum Bisection**: a graph and the number of edges allowed between the two
halves of its vertices. -/
structure MinBisectionInstance where
  /-- The graph, read as the simple graph `graph.induced` on its declared vertices. -/
  graph : Graph
  /-- The number of edges allowed between a set of half of the vertices and its complement. -/
  bound : ℕ
  deriving DecidableEq, Repr

namespace MinBisection

/-- Instances of `MinBisection` are encoded as the graph followed by the bound, in binary. -/
enc_structure _root_.encMinBisection : MinBisectionInstance where
  graph : encGraph, bound : encNat

attribute [fun_prop] encMinBisection_graph_polyTime encMinBisection_bound_polyTime
  encMinBisection_mk_polyTime

end MinBisection

/-- **Minimum Bisection**: some set `S` of half of the vertices of the simple graph
`x.graph.induced` has at most `x.bound` edges between `S` and its complement. -/
def MinBisection : Set MinBisectionInstance :=
  {x | ∃ S : Finset {v // v ∈ x.graph.vertices},
    2 * S.card = Fintype.card {v // v ∈ x.graph.vertices} ∧
      (x.graph.induced.interedges S Sᶜ).card ≤ x.bound}

namespace MinBisection

open Finset

/-! ### Graphs up to isomorphism -/

section Iso

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- An isomorphism of graphs keeps the number of edges between a set and its complement. -/
theorem card_interedges_map_iso (e : G ≃g H) (S : Finset V) :
    #(H.interedges (S.map e.toEquiv.toEmbedding) (S.map e.toEquiv.toEmbedding)ᶜ) =
      #(G.interedges S Sᶜ) := by
  rw [← card_map (e.toEquiv.toEmbedding.prodMap e.toEquiv.toEmbedding)]
  congr 1
  ext ⟨a, b⟩
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  have hS (v : V) : e v ∈ S.map e.toEquiv.toEmbedding ↔ v ∈ S := mem_map' e.toEquiv.toEmbedding
  refine Iff.trans ?_ (mem_map' (e.toEquiv.toEmbedding.prodMap e.toEquiv.toEmbedding)
    (a := (a, b))).symm
  rw [SimpleGraph.mk_mem_interedges_iff, SimpleGraph.mk_mem_interedges_iff, mem_compl, mem_compl,
    hS, hS, e.map_adj_iff]

/-- Isomorphic graphs have bisections of at most `K` edges alike. -/
theorem exists_bisection_iff_of_iso (e : G ≃g H) (K : ℕ) :
    (∃ S : Finset V, 2 * #S = Fintype.card V ∧ #(G.interedges S Sᶜ) ≤ K) ↔
      ∃ S : Finset W, 2 * #S = Fintype.card W ∧ #(H.interedges S Sᶜ) ≤ K := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  constructor
  · rintro ⟨S, hS, hK⟩
    exact ⟨S.map e.toEquiv.toEmbedding, by rw [card_map, hS, hcard],
      by rwa [card_interedges_map_iso e]⟩
  · rintro ⟨S, hS, hK⟩
    exact ⟨S.map e.symm.toEquiv.toEmbedding, by rw [card_map, hS, hcard],
      by rwa [card_interedges_map_iso e.symm]⟩

/-- An instance whose graph is isomorphic to `G` belongs to the problem exactly when `G` has a
bisection of at most as many edges as its bound. -/
theorem mem_iff_of_iso {x : MinBisectionInstance} (e : x.graph.induced ≃g G) :
    x ∈ MinBisection ↔
      ∃ S : Finset V, 2 * #S = Fintype.card V ∧ #(G.interedges S Sᶜ) ≤ x.bound :=
  exists_bisection_iff_of_iso e x.bound

end Iso

/-! ### Simple graphs on `Fin n` -/

section Fin

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- An instance with the vertices `0, …, n - 1` whose edges are those of a graph `G` on `Fin n`, in
some order and in either direction, belongs to the problem exactly when some set `S` with
`2 * #S = n` has at most as many edges to its complement in `G` as the bound. -/
theorem mem_iff_of_fin {x : MinBisectionInstance} (hV : ∀ v, v ∈ x.graph.vertices ↔ v < n)
    (hE : ∀ i j : Fin n, x.graph.toSimpleGraph.Adj i j ↔ G.Adj i j) :
    x ∈ MinBisection ↔ ∃ S : Finset (Fin n), 2 * #S = n ∧ #(G.interedges S Sᶜ) ≤ x.bound := by
  let e : x.graph.induced ≃g G :=
    { toFun := fun v => ⟨v, (hV v).1 v.2⟩
      invFun := fun i => ⟨i, (hV i).2 i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {u v} => (hE ⟨u, (hV u).1 u.2⟩ ⟨v, (hV v).1 v.2⟩).symm }
  simpa only [Fintype.card_fin] using mem_iff_of_iso e

/-- The edges of a graph on `Fin n`, each listed once, from its smaller to its larger vertex. -/
def edgeList : List (ℕ × ℕ) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i < j ∧ G.Adj i j)).map fun j => (i.val, j.val)

/-- The instance of a graph on `Fin n`: the vertices `0, …, n - 1`, the edges of the graph and the
bound `K`. -/
def ofSimpleGraph (K : ℕ) : MinBisectionInstance := ⟨⟨List.range n, edgeList G⟩, K⟩

variable {G}

theorem mem_edgeList {i j : Fin n} : (i.val, j.val) ∈ edgeList G ↔ i < j ∧ G.Adj i j := by
  simp only [edgeList, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, h, ha, hb⟩
    rwa [Fin.ext ha, Fin.ext hb] at h
  · exact fun h => ⟨i, j, h, rfl, rfl⟩

/-- The edge list of a graph on `Fin n` in terms of a Boolean test on numbers. -/
theorem edgeList_eq {r : ℕ → ℕ → Bool} (h : ∀ i j : Fin n, i < j → (r i j = true ↔ G.Adj i j)) :
    edgeList G = (List.range n).flatMap fun i =>
      ((List.range n).filter fun j => decide (i < j) && r i j).map fun j => (i, j) := by
  rw [edgeList, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  rw [List.filter_map, List.map_map]
  refine congrArg _ (List.filter_congr fun j _ => ?_)
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, Fin.val_fin_lt]
  exact and_congr_right fun hij => (h i j hij).symm

theorem ofSimpleGraph_adj_iff (K : ℕ) (i j : Fin n) :
    (ofSimpleGraph G K).graph.toSimpleGraph.Adj i j ↔ G.Adj i j := by
  rw [Graph.toSimpleGraph_adj, ofSimpleGraph, mem_edgeList, mem_edgeList]
  constructor
  · rintro ⟨-, h | h⟩
    exacts [h.2, h.2.symm]
  · intro h
    refine ⟨fun e => h.ne (Fin.ext e), ?_⟩
    rcases lt_or_gt_of_ne h.ne with hij | hij
    exacts [.inl ⟨hij, h⟩, .inr ⟨hij, h.symm⟩]

/-- **Minimum Bisection on simple graphs.** The instance of a graph `G` on `Fin n` with the bound
`K` belongs to the problem exactly when some set `S` of vertices with `2 * #S = n` has at most `K`
edges to its complement. -/
theorem ofSimpleGraph_mem_iff {K : ℕ} :
    ofSimpleGraph G K ∈ MinBisection ↔
      ∃ S : Finset (Fin n), 2 * #S = n ∧ #(G.interedges S Sᶜ) ≤ K :=
  mem_iff_of_fin G (fun _ => List.mem_range) (ofSimpleGraph_adj_iff K)

end Fin

/-! ### Membership in NP -/

/-- A side of a bisection may be given by a set of natural numbers among the declared vertices. -/
theorem mem_iff_exists_nat {x : MinBisectionInstance} :
    x ∈ MinBisection ↔ ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ x.graph.vertices) ∧
      2 * #S = x.graph.distinctVertices.length ∧
      #(x.graph.induced.interedges (S.subtype (· ∈ x.graph.vertices))
        (S.subtype (· ∈ x.graph.vertices))ᶜ) ≤ x.bound := by
  constructor
  · rintro ⟨T, hT, hK⟩
    have hT' : (T.map (Function.Embedding.subtype _)).subtype (· ∈ x.graph.vertices) = T := by
      ext u
      simp [u.property]
    refine ⟨T.map (Function.Embedding.subtype _), fun v hv => ?_, ?_, by rwa [hT']⟩
    · obtain ⟨u, -, rfl⟩ := mem_map.1 hv
      exact u.property
    · rw [card_map, hT, Graph.card_vertexSubtype, Graph.length_distinctVertices]
  · rintro ⟨S, hS, hcard, hK⟩
    refine ⟨S.subtype (· ∈ x.graph.vertices), ?_, hK⟩
    rw [card_subtype, filter_eq_self.2 hS, hcard, Graph.card_vertexSubtype,
      Graph.length_distinctVertices]

/-- The ordered pairs `(u, v)` of adjacent declared vertices with `u ∈ S` and `v ∉ S`. -/
def crossingPairs (G : Graph) (S : List ℕ) : List (ℕ × ℕ) :=
  (G.distinctVertices.flatMap fun u => G.distinctVertices.map fun v => (u, v)).filter
    fun p => G.adjBool p.1 p.2 && (decide (p.1 ∈ S) && !decide (p.2 ∈ S))

/-- The check of the list of vertices that a certificate marks: it has half of the vertices, and at
most `x.bound` crossing pairs. -/
def check (x : MinBisectionInstance × List ℕ) : Bool :=
  decide (2 * x.2.length = x.1.graph.distinctVertices.length) &&
    decide ((crossingPairs x.1.graph x.2).length ≤ x.1.bound)

/-- The check of a side of a bisection is polynomial-time. -/
theorem computableInPolyTime_check :
    ComputableInPolyTime check (encProd encMinBisection (encList encNat)) encBool := by
  unfold check crossingPairs
  fun_prop

/-- The crossing pairs of a list of vertices are the edges between it and its complement. -/
theorem length_crossingPairs (G : Graph) (l : List ℕ) :
    (crossingPairs G l).length = #(G.induced.interedges (l.toFinset.subtype (· ∈ G.vertices))
      (l.toFinset.subtype (· ∈ G.vertices))ᶜ) := by
  have hnd : (crossingPairs G l).Nodup :=
    (G.nodup_distinctVertices.product G.nodup_distinctVertices).filter _
  refine (SimpleMaxCut.card_interedges_eq_length G l.toFinset hnd fun p => ?_).symm
  simp only [crossingPairs, List.mem_filter, List.mem_flatMap, List.mem_map,
    Graph.mem_distinctVertices, Bool.and_eq_true, Graph.adjBool_eq_true_iff, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, List.mem_toFinset]
  constructor
  · rintro ⟨⟨u, hu, v, hv, rfl⟩, hadj, h1, h2⟩
    exact ⟨hu, hv, hadj, h1, h2⟩
  · rintro ⟨hu, hv, hadj, h1, h2⟩
    exact ⟨⟨p.1, hu, p.2, hv, rfl⟩, hadj, h1, h2⟩

/-- **Minimum Bisection is in NP** (`gjs-np`, which Garey, Johnson and Stockmeyer leave to the
reader): a certificate marks one side of a bisection, by a bit for each position of the list of
vertices. -/
theorem mem_NP : MinBisection ∈ NP encMinBisection := by
  have hset : MinBisection = {x | ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ x.graph.vertices) ∧
      2 * #S = x.graph.distinctVertices.length ∧
      #(x.graph.induced.interedges (S.subtype (· ∈ x.graph.vertices))
        (S.subtype (· ∈ x.graph.vertices))ᶜ) ≤ x.bound} :=
    Set.ext fun _ => mem_iff_exists_nat
  rw [hset]
  refine mem_NP_of_subsetWitness (encγ := encNat) (vs := fun x => x.graph.vertices)
    (P := fun x S => 2 * #S = x.graph.distinctVertices.length ∧
      #(x.graph.induced.interedges (S.subtype (· ∈ x.graph.vertices))
        (S.subtype (· ∈ x.graph.vertices))ᶜ) ≤ x.bound)
    (by fun_prop) computableInPolyTime_check fun x l hl _ => ?_
  rw [check, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, length_crossingPairs,
    List.toFinset_card_of_nodup hl]

end MinBisection
