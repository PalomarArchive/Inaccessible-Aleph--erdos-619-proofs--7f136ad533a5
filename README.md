# Formal Proofs for Erdős Problem 619 (Palomar-ready Lean 4)

Standalone, sorry-free Lean 4 (`module` system) formalizations for
[Erdős Problem 619](https://www.erdosproblems.com/619), structured as Palomar Challenge/Solution
pairs depending only on canonical Mathlib (`v4.36.0`), with definitions and theorem signatures
copied verbatim from `FormalConjectures/ErdosProblems/619.lean`
(`e1528c85e79cbeb98f16943eeef9079c068c79e7`).

## Entries

1. **Diameter-3 triangle-free completion and upper bound $h_3(G) \le n$**:
   - Challenge: `Erdos619Proofs/DiamThree/Challenge.lean`
   - Solution: `Erdos619Proofs/DiamThree/Solution.lean`
   - Comparator config: `Erdos619Proofs/DiamThree/comparator.json`
   - Metadata: `Erdos619Proofs/DiamThree/formalization.yaml`
   - Statements (Erdős–Gyárfás–Ruszinkó, 1998 [EGR98]):
     - `Erdos619.erdos_619.variants.add_edges_diam_three`: every finite connected triangle-free
       graph `G` extends to a triangle-free supergraph `H ≥ G` with `H.ediam ≤ 3`.
     - `Erdos619.erdos_619.variants.h_three_le`: `Erdos619.minNewEdges 3 G ≤ Fintype.card V`.

## Build & Verify

```bash
lake exe cache get
lake --wfail build
```

All proved theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## License

Apache-2.0
