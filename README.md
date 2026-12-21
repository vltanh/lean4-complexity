# Computational complexity in Lean

[![Lean Action CI](https://github.com/vltanh/lean4-complexity/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/vltanh/lean4-complexity/actions/workflows/lean_action_ci.yml)

Polynomial-time computation in Lean 4 with Mathlib: NP-completeness proofs, and an algorithm for a
semidefinite program with its proof of correctness and of polynomial running time. The machines are the
multi-tape Turing machines of [CSLib](https://github.com/leanprover/cslib), and polynomial-time
computation, NP and many-one reductions are those of the
[CSLib frontier library](https://github.com/cslib-community/cslib-frontier). The package proves:

- Cyclic Ordering is NP-complete, by the arguments of Z. Galil and N. Megiddo, *Cyclic ordering is
  NP-complete*, Theor. Comput. Sci. 5 (1977) 179–182,
  [doi:10.1016/0304-3975(77)90005-6](https://doi.org/10.1016/0304-3975(77)90005-6);
- Minimum Bisection is NP-complete, by the argument of M. R. Garey, D. S. Johnson and L. Stockmeyer,
  *Some simplified NP-complete graph problems*, Theor. Comput. Sci. 1 (1976) 237–267,
  [doi:10.1016/0304-3975(76)90059-1](https://doi.org/10.1016/0304-3975(76)90059-1);
- the semidefinite program that maximizes `tr (B X)` over the elliptope, the relaxation of maximum cut
  of M. X. Goemans and D. P. Williamson, is approximated to any additive error `1 / k` in time
  polynomial in the lengths of `B` and `k` in binary, by a path-following method in the manner of
  Yu. Nesterov and A. Nemirovskii.

Every declaration depends only on Lean's standard axioms ([`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice),
[`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound)), as the audit [`scripts/Audit.lean`](scripts/Audit.lean) checks.

## Cyclic Ordering

An instance is a list of triples of natural numbers, encoded in binary
([`CyclicOrdering.encInstance`](Complexity/CyclicOrdering/Problem.lean#L40)). It belongs to the problem when injective positions of the natural
numbers put every triple `(a, b, c)` in one of the cyclic orders `a b c`, `b c a`, `c a b`, that is,
when the triples are derived from one cyclic ordering of the elements ([`CyclicOrdering.problem`](Complexity/CyclicOrdering/Problem.lean#L44)):

```lean
theorem CyclicOrdering.problem_npComplete :
    Cslib.Complexity.NPComplete CyclicOrdering.encInstance CyclicOrdering.problem
```

- [`Complexity/CyclicOrdering/`](Complexity/CyclicOrdering): the source's definition on `Fin n`, by
  linear orderings ([`CyclicOrdering.Satisfiable`](Complexity/CyclicOrdering/Defs.lean#L34)); rotating an ordering keeps the triples it
  satisfies ([`CyclicOrdering.isCyclic_rotate`](Complexity/CyclicOrdering/Basic.lean#L70)), so this is the definition by cyclic orderings, as
  classes of linear orderings under rotation. Its link with the problem on natural numbers is
  [`CyclicOrdering.satisfiable_iff_mem_problem`](Complexity/CyclicOrdering/Problem.lean#L80). The problem is in NP
  ([`CyclicOrdering.problem_mem_NP`](Complexity/CyclicOrdering/Problem.lean#L234)): a certificate lists the elements, and is accepted when the
  positions of their first occurrences satisfy every triple.
- [`Complexity/CyclicOrdering/GalilMegiddo/`](Complexity/CyclicOrdering/GalilMegiddo): the
  reduction from satisfiability with three literals per clause, by the source's arguments. Lemma 1
  for the gadget of a clause ([`CyclicOrdering.GalilMegiddo.lemma1`](Complexity/CyclicOrdering/GalilMegiddo/Gadget.lean#L106): the source's table of
  orderings, checked by the kernel, and its chains of implications), Corollary 2
  ([`CyclicOrdering.GalilMegiddo.corollary2`](Complexity/CyclicOrdering/GalilMegiddo/Reduction.lean#L343)), and Theorem 3:

  ```lean
  theorem CyclicOrdering.GalilMegiddo.theorem3 {F : SAT.CNF3 r p} (hF : F.IsOrdered) :
      F.Satisfiable ↔ CyclicOrdering.Satisfiable (reduce F)
  ```

  The instance has `10p` triples ([`CyclicOrdering.GalilMegiddo.length_reduce`](Complexity/CyclicOrdering/GalilMegiddo/Reduction.lean#L83)). On formulas of the
  CSLib frontier library, whose clauses have three literals on distinct variables, the reduction
  is computed ([`CyclicOrdering.GalilMegiddo.toProblem`](Complexity/CyclicOrdering/GalilMegiddo/NPComplete.lean#L80)), proved polynomial-time
  ([`CyclicOrdering.GalilMegiddo.computableInPolyTime_toProblem`](Complexity/CyclicOrdering/GalilMegiddo/NPComplete.lean#L169)) and correct
  ([`CyclicOrdering.GalilMegiddo.mem_problem_toProblem_iff`](Complexity/CyclicOrdering/GalilMegiddo/NPComplete.lean#L363)), through Theorem 3.
- [`Complexity/SAT/`](Complexity/SAT): formulas with three literals per clause over the variables
  `Fin r`, the setting of the source.

### What the source does not prove

- The source assumes, "without loss of generality", that the three literals of each clause are on
  distinct variables, in increasing order ([`SAT.CNF3.IsOrdered`](Complexity/SAT/Defs.lean#L48)), and gives no argument. The
  reduction starts instead from the formulas whose clauses have three literals on distinct
  variables, `Cslib.Complexity.EUThreeSAT`, which the CSLib frontier library proves NP-complete
  (from its Cook–Levin theorem, through exact-one satisfiability), and sorts the literals of each
  clause by their variables.
- The NP-hardness of satisfiability with three literals per clause, which the source takes from
  S. A. Cook (STOC 1971, [doi:10.1145/800157.805047](https://doi.org/10.1145/800157.805047)) and
  R. M. Karp (1972, [doi:10.1007/978-1-4684-2001-2_9](https://doi.org/10.1007/978-1-4684-2001-2_9)):
  [`CyclicOrdering.euThreeSAT_npHard`](Complexity/CyclicOrdering/GalilMegiddo/NPComplete.lean#L389), the frontier library's `Cslib.Complexity.EUThreeSAT_npHard`.
- "Our problem is obviously in NP": proved, with the certificate above, no longer than the encoded
  instance.

## Minimum Bisection

An instance is a graph, as the list of its vertices and the list of its edges, and a bound `K`, with all
numbers in binary ([`MinBisectionInstance`](Complexity/MinBisection/Problem.lean#L51), `encMinBisection`). It is read as a simple graph on the listed
vertices, and belongs to the problem when some set `S` of exactly half of the vertices has at most `K`
edges to its complement, counted by Mathlib's `SimpleGraph.interedges S Sᶜ` ([`MinBisection`](Complexity/MinBisection/Problem.lean#L71)):

```lean
theorem MinBisection_npComplete :
    Cslib.Complexity.NPComplete encMinBisection MinBisection
```

- [`Complexity/MinBisection/Problem.lean`](Complexity/MinBisection/Problem.lean): the problem. For a
  graph `G : SimpleGraph (Fin n)`, the instance with the vertices `0, …, n - 1` and the edges of `G`
  belongs to it exactly when some `S : Finset (Fin n)` with `2 * #S = n` has at most `K` edges to its
  complement ([`MinBisection.ofSimpleGraph_mem_iff`](Complexity/MinBisection/Problem.lean#L189)). The problem is in NP ([`MinBisection.mem_NP`](Complexity/MinBisection/Problem.lean#L254)): a
  certificate marks one side, by a bit for each position of the list of vertices.
- [`Complexity/MinBisection/Reduction.lean`](Complexity/MinBisection/Reduction.lean): the reduction from
  Simple Max Cut, the source's Theorem 1.3. A graph `G` on `n` vertices is given `n` isolated vertices,
  and the result is complemented ([`MinBisection.paddedCompl`](Complexity/MinBisection/Reduction.lean#L48)). A set of `n` vertices of the new graph
  has `n²` pairs with its complement, and the pairs that are not edges are the edges of `G` between the
  two sides ([`MinBisection.card_interedges_paddedCompl_add`](Complexity/MinBisection/Reduction.lean#L80)). Every set of vertices of `G` is completed
  to `n` vertices by isolated ones, so `G` has a cut of at least `W ≤ n²` edges exactly when the new
  graph has a bisection of at most `n² - W` edges ([`MinBisection.exists_cut_iff`](Complexity/MinBisection/Reduction.lean#L114)).
- [`Complexity/MinBisection/NPComplete.lean`](Complexity/MinBisection/NPComplete.lean): the reduction on
  encoded instances ([`MinBisection.ofMaxCut`](Complexity/MinBisection/NPComplete.lean#L123)), correct ([`MinBisection.ofMaxCut_mem_iff`](Complexity/MinBisection/NPComplete.lean#L136)) and computed in
  polynomial time ([`MinBisection.computableInPolyTime_ofMaxCut`](Complexity/MinBisection/NPComplete.lean#L183)). Its outputs are the instances of simple
  graphs on `Fin (2 * m)`, so the problem is NP-hard on these graphs ([`MinBisection_npHard_simpleGraph`](Complexity/MinBisection/NPComplete.lean#L232)).

### What differs from the source

- The problem of the source, Minimum Cut into Equal-Sized Subsets, has two distinguished vertices, which
  the two sides must separate; Minimum Bisection has none. The source's equivalence, for bisections that
  separate two of the added vertices, is [`MinBisection.exists_cut_iff_separating`](Complexity/MinBisection/Reduction.lean#L135). It needs `W ≥ 1`: both
  sides of the cut are then nonempty, and the added vertices can be shared out so that the two
  distinguished ones are on different sides.
- The source proves that Simple Max Cut is NP-hard by its Theorems 1.1 and 1.2, from satisfiability with
  three literals per clause through the maximum satisfiability of clauses with two literals. Here it is
  the frontier library's `Cslib.Complexity.SimpleMaxCut_npHard`, by another reduction: from
  not-all-equal satisfiability with three literals per clause, through a multigraph whose edges are
  subdivided.
- The source leaves to the reader that its problems are in NP and that its reductions are computed in
  polynomial time (p. 239). Both are proved.
- The source does not treat a bound `W > n²`. No cut of `G` has so many edges, and the reduction maps such
  an instance to a single edge with the bound `0`, which has no bisection. Bounds are positive in the
  source and may be `0` here.

## The semidefinite program over the elliptope

The elliptope of size `n` is the set of positive semidefinite real matrices with ones on the diagonal
([`ElliptopeSDP.elliptope`](Complexity/ElliptopeSDP/Defs.lean#L29)). The program maximizes `tr (B X)` over it, for a symmetric integer matrix `B`.
One function, computable in polynomial time, takes the rows of `B` in signed binary ([`ElliptopeSDP.rows`](Complexity/ElliptopeSDP/Defs.lean#L36))
and `k ≥ 1` in binary to a rational matrix of the elliptope that is optimal up to `1 / k`:

```lean
theorem ElliptopeSDP.exists_polyTime_approx_binary : ∃ f : List (List ℤ) × ℕ → List (List ℤ) × ℕ,
    ComputableInPolyTime f (encProd (encList (encList encIntBin)) encNat)
      (encProd (encList (encList encIntBin)) encNat) ∧
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ), B.IsSymm → ∀ k, 0 < k →
      let X : Matrix (Fin n) (Fin n) ℝ := (ratMat n (f (rows B, k))).map (Rat.cast : ℚ → ℝ)
      X ∈ elliptope n ∧ ∀ Y ∈ elliptope n,
        trace (B.map (Int.cast : ℤ → ℝ) * Y) ≤ trace (B.map (Int.cast : ℤ → ℝ) * X) + 1 / k
```

The output is the list of the rows of an integer matrix with a common denominator, read as a rational
matrix by [`ElliptopeSDP.ratMat`](Complexity/ElliptopeSDP/Defs.lean#L41). Since `k` is in binary, the error may be exponentially small in the
length of the input; the version polynomial in `k` itself is [`ElliptopeSDP.exists_polyTime_approx`](Complexity/ElliptopeSDP/Approximation.lean#L212). The
symmetry of `B` is no restriction: the output for `B + Bᵀ` is optimal up to `1 / k` for `B`
([`ElliptopeSDP.approx_add_transpose`](Complexity/ElliptopeSDP/Approximation.lean#L180)).

The algorithm ([`ElliptopeSDP.approx`](Complexity/ElliptopeSDP/Algorithm.lean#L151)) works on the dual program, which minimizes `∑ i, z i` over the `z`
for which the slack `S = diag(z) - B` is positive semidefinite. It follows the minimizers of
`t ∑ i, z i - log det S` while the parameter `t` grows.

- [`Complexity/ElliptopeSDP/Algorithm.lean`](Complexity/ElliptopeSDP/Algorithm.lean): the algorithm on
  lists of integers. With `b = ∑ i j, |B i j|` and `q = 8 n k + 4 b`, it starts at `t = 1 / q` and
  `z i = q`. A round multiplies `t` by about `1 + 1 / (8 n)`, takes one Newton step, and rounds the new
  point to the denominator `8 n q`. It ends at `t = 2 n k`, and returns the first-order prediction of the
  primal solution, `(S⁻¹ - S⁻¹ diag(d) S⁻¹) / t` for the last Newton step `d`.
- [`Complexity/ElliptopeSDP/FaddeevLeVerrier.lean`](Complexity/ElliptopeSDP/FaddeevLeVerrier.lean): the
  linear systems are solved exactly, by the method of Faddeev and Le Verrier for the inverse of an integer
  matrix ([`ElliptopeSDP.mul_leVerrier`](Complexity/ElliptopeSDP/FaddeevLeVerrier.lean#L191)), whose divisions are exact and which needs no pivoting.
- [`Complexity/ElliptopeSDP/LogBarrier.lean`](Complexity/ElliptopeSDP/LogBarrier.lean): the estimates for
  one step, for a slack at which the Newton decrement is at most `lam` ([`ElliptopeSDP.Centered`](Complexity/ElliptopeSDP/LogBarrier.lean#L56)): the
  effect of a new parameter ([`ElliptopeSDP.Centered.retarget`](Complexity/ElliptopeSDP/LogBarrier.lean#L96)), of the Newton step, which squares the
  decrement ([`ElliptopeSDP.Centered.newton`](Complexity/ElliptopeSDP/LogBarrier.lean#L184)), and of the rounding ([`ElliptopeSDP.Centered.perturb`](Complexity/ElliptopeSDP/LogBarrier.lean#L248)). The
  predicted solution belongs to the elliptope ([`ElliptopeSDP.Centered.primal_mem_elliptope`](Complexity/ElliptopeSDP/LogBarrier.lean#L385)), with a
  value within `2 n / t` of the maximum ([`ElliptopeSDP.Centered.trace_le`](Complexity/ElliptopeSDP/LogBarrier.lean#L438)).
- [`Complexity/ElliptopeSDP/PathFollowing.lean`](Complexity/ElliptopeSDP/PathFollowing.lean): every round
  keeps the decrement at most `1 / 4` ([`ElliptopeSDP.centered_step`](Complexity/ElliptopeSDP/PathFollowing.lean#L379)), and the number of rounds suffices to
  reach the last parameter ([`ElliptopeSDP.run_spec`](Complexity/ElliptopeSDP/PathFollowing.lean#L484)).
- [`Complexity/ElliptopeSDP/PolyTime.lean`](Complexity/ElliptopeSDP/PolyTime.lean): the running time
  ([`ElliptopeSDP.computableInPolyTime_approx`](Complexity/ElliptopeSDP/PolyTime.lean#L512)), from bounds on the lengths of all numbers that occur.
- [`Complexity/ElliptopeSDP/Approximation.lean`](Complexity/ElliptopeSDP/Approximation.lean): the output
  belongs to the elliptope ([`ElliptopeSDP.approx_mem_elliptope`](Complexity/ElliptopeSDP/Approximation.lean#L147)) and is optimal up to `1 / k`
  ([`ElliptopeSDP.trace_le_approx`](Complexity/ElliptopeSDP/Approximation.lean#L159)).

### Sources, and what differs from them

- Following the path with one Newton step for each increase of the parameter is the method of
  Yu. Nesterov and A. Nemirovskii, *Interior-Point Polynomial Algorithms in Convex Programming*, SIAM
  1994, Section 3.2, [doi:10.1137/1.9781611970791](https://doi.org/10.1137/1.9781611970791). Their
  parameter grows by the factor `1 + O(1 / √n)`, and here by `1 + 1 / (8 n)`, so the number of rounds is of
  order `n log` instead of `√n log`. They treat a bounded domain and find a first point near the path by a
  preliminary stage; the dual program has an unbounded domain, and the path starts at an explicit point.
  Their analysis is for self-concordant barriers in general; the estimates here are proved directly for
  this program, as inequalities between sums of real numbers in a basis where `S` is the identity and the
  step is diagonal.
- The matrix of the Newton step, with the entries `(S⁻¹ i j) ^ 2`, and the predicted primal solution are
  those of the dual scaling of S. J. Benson, Y. Ye and X. Zhang, *Solving large-scale sparse semidefinite
  programs for combinatorial optimization*, SIAM J. Optim. 10 (2000) 443–461,
  [doi:10.1137/S1052623497328008](https://doi.org/10.1137/S1052623497328008). Dual scaling reduces a
  potential function, which controls its steps, and does not follow the path. This account rests on
  S. J. Benson and Y. Ye, *DSDP5: Software for Semidefinite Programming*, Preprint ANL/MCS-P1289-0905
  (2005), published in ACM Trans. Math. Softw. 34 (2008),
  [doi:10.1145/1356052.1356057](https://doi.org/10.1145/1356052.1356057).
- For Turing machines, the numbers that occur must have polynomial length. For general semidefinite
  programs with a known interior point and known radii, the approximation in polynomial time is a theorem of
  M. Grötschel, L. Lovász and A. Schrijver, by the ellipsoid method, and E. de Klerk and F. Vallentin prove
  it with a primal interior point method that rounds its points by Diophantine approximation
  ([arXiv:1507.03549](https://arxiv.org/abs/1507.03549), Theorem 1.1; SIAM J. Optim. 26 (2016) 1944–1961).
  The program over the elliptope is an instance, with the identity matrix as the interior point. Here the
  method is dual, and its points are rounded to one fixed denominator.

## The Palomar entries

Each entry states its theorem in the vocabulary of Mathlib and CSLib alone, with further theorems that tie
the definitions to examples. The definitions of the statements are in a module of the library, which
[`scripts/sync_challenge_defs.py`](scripts/sync_challenge_defs.py) copies into the Challenge, and a module
`Bridge` proves that they agree with the library's.

- [`palomar/CyclicOrdering/`](palomar/CyclicOrdering): the NP-completeness of Cyclic Ordering
  ([`CyclicOrderingChallenge.cyclicOrdering_npComplete`](palomar/CyclicOrdering/Challenge.lean#L90)), with definitions in
  [`Complexity.CyclicOrdering.Statement`](Complexity/CyclicOrdering/Statement.lean) and [`Complexity.CyclicOrdering.Bridge`](Complexity/CyclicOrdering/Bridge.lean).
- [`palomar/MinimumBisection/`](palomar/MinimumBisection): the NP-completeness of Minimum Bisection
  ([`MinimumBisectionChallenge.minimumBisection_npComplete`](palomar/MinimumBisection/Challenge.lean#L102)), with definitions in
  [`Complexity.MinBisection.Statement`](Complexity/MinBisection/Statement.lean) and [`Complexity.MinBisection.Bridge`](Complexity/MinBisection/Bridge.lean). The examples: the meaning of an
  instance on `SimpleGraph (Fin n)`, a cycle, a star, and the graphs with an odd number of vertices.
- [`palomar/ElliptopeSDP/`](palomar/ElliptopeSDP): the approximation of the program over the elliptope
  ([`ElliptopeSDPChallenge.exists_polyTime_approx`](palomar/ElliptopeSDP/Challenge.lean#L102)), with definitions in
  [`Complexity.ElliptopeSDP.Statement`](Complexity/ElliptopeSDP/Statement.lean) and [`Complexity.ElliptopeSDP.Bridge`](Complexity/ElliptopeSDP/Bridge.lean). The examples: the matrices of
  sign vectors and their values, the elliptope of size two, and the value of the program of a triangle.

## Using the package

```toml
[[require]]
name = "Complexity"
git = "https://github.com/vltanh/lean4-complexity"
rev = "<a commit of this repository>"
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)), and the CSLib frontier library at the commit that the
manifest pins.

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/route_check.py check docs/routes/galil1977.tsv
python3 scripts/route_check.py check docs/routes/garey1976.tsv --accept docs/routes/garey1976_differences.tsv
```

CI ([`lean_action_ci.yml`](.github/workflows/lean_action_ci.yml)) builds the package, runs the axiom
audit, compares the routes of the proofs (the results each proof uses) with those of the sources
([`galil1977.tsv`](docs/routes/galil1977.tsv), and [`garey1976.tsv`](docs/routes/garey1976.tsv) with the
differences recorded in [`garey1976_differences.tsv`](docs/routes/garey1976_differences.tsv)), and checks
the Challenges' copies of the definitions and the links of this README.

## Literature

### Cyclic Ordering

N. Megiddo, *Partial and complete cyclic orders*, Bull. Amer. Math. Soc. 82 (1976) 274–276,
[doi:10.1090/S0002-9904-1976-14020-7](https://doi.org/10.1090/S0002-9904-1976-14020-7), shows that
not every partial cyclic order extends to a complete one, and gives the evidence for the hardness
of Cyclic Ordering that Galil and Megiddo cite; they prove the problem NP-complete. Its linear analogue, Betweenness, is NP-complete by J. Opatrný, *Total ordering
problem*, SIAM J. Comput. 8 (1979) 111–114, [doi:10.1137/0208008](https://doi.org/10.1137/0208008).
Cyclic Ordering is a common source of NP-hardness reductions, for instance to simultaneous
PQ-ordering (T. Bläsius, I. Rutter, [arXiv:1112.0245](https://arxiv.org/abs/1112.0245)). For its
maximization version, V. Guruswami, J. Håstad, R. Manokaran, P. Raghavendra and
M. Charikar show that beating a random ordering is hard for every ordering constraint satisfaction
problem, under the Unique Games Conjecture
([ECCC TR11-027](https://eccc.weizmann.ac.il/report/2011/027); SIAM J. Comput. 40 (2011) 878–914).

### Minimum Bisection

M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), list the problem with two
distinguished vertices, edge weights and a bound on the size of the sides as Minimum Cut into Bounded Sets
(ND17). The problem has fixed-parameter algorithms in the number of edges of the bisection: S. Kumabe
([arXiv:2611.05982](https://arxiv.org/abs/2611.05982)) gives a single-exponential one, and describes those
of M. Cygan and others before it. In polynomial time, H. Räcke's decomposition of graphs gives an
approximation within a factor `O(log n)`, as R. Andersen and U. Feige explain
([arXiv:0907.3631](https://arxiv.org/abs/0907.3631)). S. Khot excludes an approximation scheme, under the
hypothesis that satisfiability has no algorithm of subexponential time; L. Trevisan's survey
([arXiv:cs/0409043](https://arxiv.org/abs/cs/0409043)) states the result.

### Semidefinite programming

M. X. Goemans and D. P. Williamson, *Improved approximation algorithms for maximum cut and satisfiability
problems using semidefinite programming*, J. ACM 42 (1995) 1115–1145,
[doi:10.1145/227683.227684](https://doi.org/10.1145/227683.227684), round a nearly optimal matrix of the
elliptope to a cut. For the approximation of the program to an additive error in polynomial time they cite
the ellipsoid method and interior point methods. The rounding is not part of this package.

### Formalizations

Cook–Levin and Cyclic Ordering (searched 2026-12-05): the Cook–Levin theorem is formalized in Coq by
L. Gäher and F. Kunze
([ITP 2021](https://drops.dagstuhl.de/opus/volltexte/2021/13915/pdf/LIPIcs-ITP-2021-20.pdf)), in Isabelle by
F. J. Balbach
([Archive of Formal Proofs, Cook_Levin](https://isa-afp.org/browser_info/current/AFP/Cook_Levin/document.pdf)),
and in Lean by the [CSLib frontier library](https://github.com/cslib-community/cslib-frontier), on which
this package builds. No formalization of the NP-completeness of Cyclic Ordering was found.

Graph bisection (searched 2026-12-21): [pnp-lean](https://github.com/Larim133612/pnp-lean) proves in Lean
that Minimum Cut into Bounded Sets with unit weights is NP-complete (`Pnp.Karp.MinCutB.mb_np_complete`,
[pull request 72](https://github.com/Larim133612/pnp-lean/pull/72), merged on 2026-11-28), by a reduction
from Max Cut. Its problem has two distinguished vertices, a bound on the size of the sides, and bounds in
unary. Minimum Bisection here has no distinguished vertices, sides of equal size, and a bound in binary.
P. Senellart and A. Gnatenko ([arXiv:2609.18261](https://arxiv.org/abs/2609.18261)) prove completeness
results in Lean by first-order reductions, Max Cut among them. The library of Google DeepMind's
[Formal Papers](https://github.com/google-deepmind/formal-papers) (first committed in December 2026)
proves the NP-completeness of Minimum Bisection for simple graphs
([`PaperLib.Complexity.MinBisection_npComplete`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Computability/Complexity/SimpleMinBisection.lean))
and for cubic graphs.

Semidefinite programming, interior point methods and the ellipsoid method (searched 2026-12-21):

- P. Hart, *Formally Verified Semidefinite Programming*
  ([arXiv:2611.25174](https://arxiv.org/abs/2611.25174)): a first-order solver in Rust, verified in Verus.
  What it returns is verified, and its convergence is not.
- T. Wang and others, *Credible Autocoding of Convex Optimization Algorithms*
  ([arXiv:1403.1861](https://arxiv.org/abs/1403.1861)): code of an interior point method generated with
  annotations of its proof, as a step towards a verification with Frama-C and PVS.
- G. Davy, E. Féron, P.-L. Garoche and D. Henrion
  ([arXiv:1801.03833](https://arxiv.org/abs/1801.03833)): an interior point method for linear model
  predictive control, proved with SMT solvers. R. Cohen, E. Féron and P.-L. Garoche
  ([arXiv:2005.12588](https://arxiv.org/abs/2005.12588)): the ellipsoid method, with its code.
- A. Bentkamp, R. Fernández Mir and J. Avigad, *Verified reductions for optimization*
  ([arXiv:2301.09347](https://arxiv.org/abs/2301.09347)): transformations of convex programs in Lean, solved
  by an external solver.
- [ValidSDP](https://github.com/validsdp/validsdp): Coq tactics that prove multivariate inequalities
  with the help of semidefinite programming solvers.
- The CSLib frontier library has the central-cut ellipsoid method over exact real numbers, and the analysis
  of the rounding of Goemans and Williamson, for which it states that the solution of the program in
  polynomial time is not formalized there.

- [sos-lean](https://github.com/raresbuhai/sos-lean) (November 2026) proves in Lean that a multitape Turing
  machine solves the sum-of-squares relaxations of a fixed degree to any precision, in time polynomial in
  the lengths of the problem and of the precision (`SoS.Solver.exists_solver`). The program over the
  elliptope is such a relaxation, of degree `2`. The solution returned there satisfies the constraints up
  to the precision; the one returned here satisfies them exactly.

## Credits

The-Anh Vu-Le is the author and maintainer. The Lean code and the documents were written by AI coding agents
under the maintainer's direction, and no human has reviewed them.

- Cyclic Ordering: Claude (Anthropic's Claude Opus 5.5, in Claude Code).
- Minimum Bisection and the program over the elliptope: Claude (Anthropic's Claude Opus 5.6,
  `claude-opus-5-6`), in Claude Code 2.1.354 with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, on 21 December 2026. One
  agent formalized Minimum Bisection (6.5 minutes) and one the program over the elliptope (17 minutes). An
  independent agent reviewed both (8 minutes), and one wrote the documents and the Palomar entries
  (23 minutes), coordinated by a main session. The cost was not tracked.

## License

Apache-2.0: [LICENSE](LICENSE).
