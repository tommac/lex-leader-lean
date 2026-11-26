# Lean sources

Lean 4.35.0 with Mathlib v4.35.0 (commit 56a005855ea1).

```bash
lake exe cache get   # download the prebuilt Mathlib
lake build           # builds everything and prints the axiom audit (Conway99/Audit08.lean)
```

Every theorem in the audit must depend on at most `propext`, `Classical.choice` and
`Quot.sound`. No file uses `sorry`, `native_decide` or a new axiom.

| File | Contents |
|---|---|
| `Conway99/LexLeader.lean` | the lexicographic order, the orbit minimum, `lexLeader_sound`, prefix windows, `lexLeader_mixed_equisat_order` |
| `Conway99/GradedInvariant.lean` | invariant side constraints: conjunction, fixed-set and counting families, and counterexamples showing the invariance hypotheses are needed |
| `Conway99/Group.lean` | the wreath group S₂ ≀ S₇ acting on the 84 labels and 3,486 edge slots |
| `Conway99/Boundaries.lean` | new for this paper: closure gives a group, the two counterexamples, and the instantiation at the wreath group for every numbering of the slots |
| `Conway99/Audit08.lean` | `#print axioms` for the main theorems |

The first three files are those of the Conway 99-graph artifact
(https://github.com/tommac/conway99-hexagons, `lean/Conway99/`), written for Lean and Mathlib
4.32.2, with two changes for Mathlib 4.35.0: `Sym2.map_pair_eq` is now `Sym2.map_mk`
(two places in `Group.lean`), and two proofs in `GradedInvariant.lean` rewrite with
`Finset.mem_filter` before calling `simp`. Their comments refer to the files of that
project's search code.
