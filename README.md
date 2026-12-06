# Computational complexity in Lean

[![Lean Action CI](https://github.com/vltanh/lean4-complexity/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/vltanh/lean4-complexity/actions/workflows/lean_action_ci.yml)

NP-completeness proofs in Lean 4 with Mathlib, on the polynomial-time computation, NP and
many-one reductions of the [CSLib frontier library](https://github.com/cslib-community/cslib-frontier)
(multi-tape Turing machines of [CSLib](https://github.com/leanprover/cslib)). It proves that Cyclic
Ordering is NP-complete, by the arguments of Z. Galil and N. Megiddo, *Cyclic ordering is
NP-complete*, Theor. Comput. Sci. 5 (1977) 179–182,
[doi:10.1016/0304-3975(77)90005-6](https://doi.org/10.1016/0304-3975(77)90005-6).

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

## What the source does not prove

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

## The Palomar entry

[`palomar/CyclicOrdering/`](palomar/CyclicOrdering) states the NP-completeness of Cyclic Ordering
in the vocabulary of Mathlib and CSLib ([`CyclicOrderingChallenge.cyclicOrdering_npComplete`](palomar/CyclicOrdering/Challenge.lean#L90)), with
three theorems that tie the definition of the problem to examples. The definitions of the statement
are in [`Complexity.CyclicOrdering.Statement`](Complexity/CyclicOrdering/Statement.lean), which [`scripts/sync_challenge_defs.py`](scripts/sync_challenge_defs.py) copies into
the Challenge, and [`Complexity.CyclicOrdering.Bridge`](Complexity/CyclicOrdering/Bridge.lean) proves them equal to the library's.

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
```

CI ([`lean_action_ci.yml`](.github/workflows/lean_action_ci.yml)) builds the package, runs the axiom
audit, compares the routes of the proofs with those of the source
([`galil1977.tsv`](docs/routes/galil1977.tsv): the results each proof uses), and checks the
Challenge's copy of the definitions and the links of this README.

## Literature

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

Formalizations (searched 2026-12-05): the Cook–Levin theorem is formalized in Coq by L. Gäher and
F. Kunze ([ITP 2021](https://drops.dagstuhl.de/opus/volltexte/2021/13915/pdf/LIPIcs-ITP-2021-20.pdf)),
in Isabelle by F. J. Balbach
([Archive of Formal Proofs, Cook_Levin](https://isa-afp.org/browser_info/current/AFP/Cook_Levin/document.pdf)),
and in Lean by the [CSLib frontier library](https://github.com/cslib-community/cslib-frontier),
on which this package builds. No formalization of the NP-completeness of Cyclic Ordering was found.

## Credits

Maintained by The-Anh Vu-Le. The Lean code and this README were written by an AI coding agent,
Claude (Anthropic's Claude Opus 5.5, in Claude Code), under the maintainer's direction.

## License

Apache-2.0: [LICENSE](LICENSE).
