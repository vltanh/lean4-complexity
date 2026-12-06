# Computational complexity in Lean

Computational complexity in Lean 4 with Mathlib: polynomial-time computable maps, many-one
reductions, the class NP and NP-completeness, with classical NP-complete problems.

## Contents

- [`Complexity/CyclicOrdering/`](Complexity/CyclicOrdering): Cyclic Ordering. An instance is a list
  of triples of elements of `Fin n`, satisfiable when some linear ordering of the elements meets
  each triple `(a, b, c)` in one of the cyclic orders `a b c`, `b c a`, `c a b`
  (`CyclicOrdering.Satisfiable`); rotating the ordering does not change the triples it satisfies
  (`CyclicOrdering.isCyclic_rotate`), so this is Galil and Megiddo's definition by cyclic
  orderings.
- [`Complexity/CyclicOrdering/GalilMegiddo/`](Complexity/CyclicOrdering/GalilMegiddo): the
  reduction of Z. Galil and N. Megiddo, *Cyclic ordering is NP-complete*, Theor. Comput. Sci. 5
  (1977) 179-182, [doi:10.1016/0304-3975(77)90005-6](https://doi.org/10.1016/0304-3975(77)90005-6),
  from satisfiability with three literals per clause, by their arguments: Lemma 1 for the gadget
  of a clause (`CyclicOrdering.GalilMegiddo.lemma1`, with their table of orderings and their chains
  of implications), Corollary 2 (`CyclicOrdering.GalilMegiddo.corollary2`) and Theorem 3:

  ```lean
  theorem CyclicOrdering.GalilMegiddo.theorem3 {F : SAT.CNF3 r p} (hF : F.IsOrdered) :
      F.Satisfiable ↔ CyclicOrdering.Satisfiable (reduce F)
  ```

  The instance `reduce F` has `3r + 5p` elements and `10p` triples (`length_reduce`).
- [`Complexity/SAT/`](Complexity/SAT): formulas in conjunctive normal form with three literals per
  clause, and their satisfiability.

The source assumes, without loss of generality, that the three literals of each clause are on
distinct variables, in increasing order (`SAT.CNF3.IsOrdered`), and gives no argument; Theorem 3 is
stated for such formulas.

Not formalized yet: polynomial-time computability and reductions, on Mathlib's Turing machines
(`Mathlib.Computability.TMComputable`); NP, NP-hardness and NP-completeness; the NP-completeness
of satisfiability (Cook 1971, Levin 1973) and of its form with three literals per clause; and with
them, the NP-completeness of Cyclic Ordering.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
