# Distinct 3-Inversion Sets in Symmetric Groups and Mesh Patterns of Length Two

Lean 4 and Mathlib formalization proving that for every natural number `n`, the
number `a(n)` of distinct `3`-inversion sets in the symmetric group on `n`
elements ([OEIS A399986](https://oeis.org/A399986); Section 5, Problem (a) of
Sara Billey, Herman Chau, and Kevin Liu,
[arXiv:2610.31795](https://arxiv.org/abs/2610.31795)) equals the number of
permutations avoiding either of the length-`2` mesh pattern classes Nr. 59 and
Nr. 60, together with an exact bivariate recurrence, the complete length-`2`
mesh-pattern Wilf classification, a `k >= 4` multi-minimum threshold dichotomy,
and a four-term asymptotic expansion for `a(n) / n!`.

## Contents

- `OeisA399986.lean`: complete self-contained formalization (`28` public
  definitions and `7` public theorems, zero `sorry`, standard axioms only).
- `Challenge.lean` and `Solution.lean`: standalone statement module and
  solution entry point checked by `comparator.json`.
- `paper/oeis_a399986.pdf` and `paper/oeis_a399986.tex`: companion mathematical
  exposition with a declaration-level line dictionary.
- `formalization.yaml`: Palomar registry metadata (schema `v0.4`), prepared for
  <https://submit.palomar-registry.org/>.

## Main Theorems

- `OeisA399986.inv3_fiber_minimum_and_semilattice`: weak-Bruhat canonical
  representatives, directed reduction, meet-semilattice closure, and order
  convexity of `3`-inversion fibers.
- `OeisA399986.marked_occurrence_bijection_and_support`: exact
  marked-occurrence bijection between the duals of Nr. 60 and Nr. 59, equality
  of occurrence polynomials, Fibonacci support count, and Catalan top-degree
  coefficient.
- `OeisA399986.oeis_a399986`: `a399986 n = meshAvoidCount n meshPattern59` and
  `a399986 n = meshAvoidCount n meshPattern60` for all `n`.
- `OeisA399986.a399986_bivariate_recurrence`: polynomial-time bivariate
  recurrence for the occurrence polynomials and `a(n)`, with certified values
  `a(0)` through `a(13) = 3885288592`.
- `OeisA399986.length2_mesh_wilf_classification`: exact `12`-pattern Wilf class
  (`8` in `meshClass59` and `4` in `meshClass60`) among all `1024` length-`2`
  mesh patterns.
- `OeisA399986.higher_k_inversion_threshold_dichotomy`: general `k`-inversion
  adjacent-swap criterion and singleton fibers with `2^(n - k)` distinct
  weak-Bruhat minima for all `k >= 4` and `n >= k + 1`.
- `OeisA399986.a399986_asymptotic_expansion`: uniform `64 / n^2` harmonic and
  Poisson-exponential approximations to `a(n) / n!` for all `n >= 2` and five
  scaling limits involving `log n` and the Euler-Mascheroni constant.

## Build and Verify

Using [`elan`](https://github.com/leanprover/elan) with toolchain
`leanprover/lean4:v4.35.0-rc2` (pinned in `lean-toolchain`):

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
```

## License

Licensed under Apache-2.0; see `LICENSE`.
