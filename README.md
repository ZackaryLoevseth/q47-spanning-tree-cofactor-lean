# Covered-graph Laplacian cofactors and attachment optimization

Companion Lean formalization for Zackary Loevseth’s manuscript *Maximum spanning-tree counts of K4-free graphs of diameter three*. This repository contains a **partial formalization**, not the full manuscript theorem.

## Scope

The attachment optimization is verified symbolically for integer parameters, including the feasibility and gap estimates. For an actual finite SimpleGraph with covered core and two specified nonadjacent vertices, the degree and cofactor block formulas, positive definiteness of the shifted core Laplacian, and the resulting determinant identity are also proved.

**Not formalized:** The graph-to-spanning-tree count via the matrix-tree theorem, spectral tripartite evaluation, full graph saturation and extremal classification are outside the verified scope.

No priority or novelty claim is asserted for these supporting formalizations.

## Exact proof targets

- `Q47.score_polynomial`
- `Q47.score_difference`
- `Q47.balanced_split_feasible`
- `Q47.imbalance_gap`
- `Q47.fixed_split_maximum`
- `Q47.split_3r1`
- `Q47.split_3r2`
- `Q47.candidate_attachment`
- `Q47.candidate_penalty_bound`
- `Q47.score_eq_scaled_bracket`
- `Q47.bracket_fixed_split_maximum`
- `Q47.degree_x`
- `Q47.degree_core`
- `Q47.covered_cofactor_blocks`
- `Q47.shifted_posDef`
- `Q47.covered_cofactor_det`

## Verification

All 16 selected Solution declarations were independently compiled in the pinned Linux Lean environment; only the three standard Lean axioms appear in their dependency reports. Challenge contains statement placeholders and is not a proof. See [verification/README.md](verification/README.md) and [axiom reports](verification/solution-axioms.log). Official Palomar full mechanical workflow is configured separately; its actual run status must be consulted.

## Reproduce

With Lean v4.37.0-rc1 and pinned Mathlib, run `lake exe cache get` then `lake build`. Challenge and Solution are separate modules.

## Authorship and AI assistance

Zackary Loevseth designed the AI research and verification workflow and is responsible for the companion manuscript and this formalization. Codex agents wrote and ported the Lean proofs, compared scope with the manuscript, and ran the pinned compiler and axiom checks. This record does not claim human line-by-line verification of the Lean code or peer review.

Apache-2.0 (Lean code and this repository).
