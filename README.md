# Free Groups Are Subgroup Rigid over Every Field

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25033778](https://doi.org/10.5281/zenodo.25033778)  
**Source Problem:** [arXiv:2403.09515](https://arxiv.org/abs/2403.09515)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

Jaikin-Zapirain proved that a free group F is D_{F_2[F]}-subgroup rigid and L²-subgroup rigid, and conjectured that it is D_{F_p[F]}-subgroup rigid for every odd prime p. We prove this for every field K and every subgroup H ≤ F: the D_{K[F]}-torsion of I_{K[F]}/ᶠI_{K[H]} equals ᶠI_{K[H̃]}/ᶠI_{K[H]} for a unique subgroup H̃ containing H. For finitely generated H, the subgroup H̃ is the largest subgroup containing H of minimal rank; in particular it does not depend on K, which settles both parts of Jaikin-Zapirain's companion conjecture on mod-p L²-Betti numbers. The key new step recognizes subgroup ideals as left ideals that are also coideals, using coefficient slices in a Malcev–Neumann series ring. The main theorem for finitely generated H is checked in Lean.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 9 Lean modules (10,138 lines total), including the 188-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (188 lines, SHA-256 `31e7261d0c4c6048…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `JaikinZapirain2403.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `JaikinZapirain2403.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `JaikinZapirain2403.augIdeal K G` | augmentation ideal I_{K[G]} |
| `JaikinZapirain2403.relAugSubmodule K H` | ᶠI_{K[H]} = K[F]·I_{K[H]}, viewed inside I_{K[F]} |
| `JaikinZapirain2403.AugQuot K H` | I_{K[F]}/ᶠI_{K[H]} |
| `JaikinZapirain2403.BaseChange φ M` | D ⊗_{K[F]} M |
| `JaikinZapirain2403.torSubmodule φ M` | tor_D(M) = ker(M → D ⊗ M) |
| `JaikinZapirain2403.IsUniversalDivisionRingOfFractions φ` | D = D_{K[F]}: division ring of fractions with Property (P1) |
| `JaikinZapirain2403.IsSubgroupRigidFor φ` | F is D_{K[F]}-subgroup rigid |
| `JaikinZapirain2403.Conjecture1` | Section 4, Conjecture 1 of arXiv:2403.09515 |
| `JaikinZapirain2403.MNSeries K (OrderedFreeGroup α)` | Malcev–Neumann division ring M = K((F, ≺)) |
| `JaikinZapirain2403.exists_ringHom_to_MNSeries_of_universal` | embedding of D_{K[F]} into M over K[F] |
| `JaikinZapirain2403.torsionPreimage_eq_relAugSubmodule` | Proposition 3 (coalgebra criterion) applied with E = D ⊆ M |
| `JaikinZapirain2403.linearIndependent_grouplike` | linear independence of distinct group-like elements (Sweedler, Prop. 3.2.1(b)) |
| `JaikinZapirain2403.freeGroup_isSubgroupRigid` | Theorem 1 for finitely generated H, every field K |
| `JaikinZapirain2403.main_target` | Theorem 1 specialized to K = F_p, p odd |

**Scope:** main_target proves Conjecture1: for every type α (free group FreeGroup α of arbitrary rank), every prime p with p odd, and every ring homomorphism φ : (ZMod p)[FreeGroup α] → D into a division ring D that is a universal division ring of fractions (φ injective, its image generates D as a division ring, and Property (P1): dim_D(D ⊗ N) ≤ dim_E(E ⊗ N) for every division ring E over the group algebra and every finitely presented left module N), and every finitely generated subgroup H, there is a subgroup H̃ ⊇ H with tor_D(I/ᶠI_{K[H]}) = ᶠI_{K[H̃]}/ᶠI_{K[H]}. It is obtained from freeGroup_isSubgroupRigid, which proves the same statement for an arbitrary field K. Only the standard axioms propext, Quot.sound and Classical.choice are used.

**Mechanization boundary:** Formalized: the bi-order on free groups and the Malcev–Neumann division ring K((F, ≺)); the free resolution of a module over K[F] and the vanishing of Tor₁ over K((F, ≺)) for submodules of K((F, ≺))-vector spaces (Lemma 4); the fir-based uniqueness and embedding of a universal division ring of fractions into K((F, ≺)); the Fell-type twisted pairings and the coalgebra criterion (Proposition 3); linear independence of group-like elements; the reduction of a finitely generated H to a finite-rank free factor; and Theorem 1 for finitely generated H over every field, specialized to F_p. Prose only: the transfer argument via Property (P1) as written in the note, the extension to arbitrary subgroups H by filtered colimits, and Corollary 2.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Classical.choice`, `Quot.sound`). |
| Static anti-cheating scan | PASS (`files=9 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `31e7261d0c4c6048…`, `Defs.lean` `fff55522d9bb5dd8…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; requires `pip install numpy`). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Install required packages: `pip install numpy`.

```bash
git clone https://github.com/linh-math-proofs/jaikinzapirain-2403-09515-c0a1f2beb
cd jaikinzapirain-2403-09515-c0a1f2beb
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms JaikinZapirain2403.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 -m pip install numpy
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`BaseChangeAux.lean`](BaseChangeAux.lean), [`CohnUniqueness.lean`](CohnUniqueness.lean), [`FreeGroupFir.lean`](FreeGroupFir.lean), [`MagnusMalcevNeumann.lean`](MagnusMalcevNeumann.lean), [`MalcevUniversal.lean`](MalcevUniversal.lean), [`SubgroupRigidity.lean`](SubgroupRigidity.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_jaikinzapirain_2403_09515_c0a1f2beb,
  author       = {Linh V. H. Le},
  title        = {Free Groups Are Subgroup Rigid over Every Field},
  year         = {2026},
  doi          = {10.5281/zenodo.25033778},
  url          = {https://doi.org/10.5281/zenodo.25033778}
}
```
