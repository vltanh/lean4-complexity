# Computational complexity in Lean

Computational complexity in Lean 4 with Mathlib: polynomial-time computable maps, many-one
reductions, the class NP and NP-completeness, with classical NP-complete problems.

Planned contents (nothing is proved yet):

- polynomial-time computability and reductions, on Mathlib's Turing machines
  (`Mathlib.Computability.TMComputable`), and their composition;
- NP, NP-hardness and NP-completeness;
- the NP-completeness of satisfiability (Cook 1971, Levin 1973) and of 3-SAT;
- the NP-completeness of Cyclic Ordering (Galil, Megiddo 1977).

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
