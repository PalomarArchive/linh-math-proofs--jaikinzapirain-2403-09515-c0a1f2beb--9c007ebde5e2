# Review guide: Free Groups Are Subgroup Rigid over Every Field

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25033778](https://doi.org/10.5281/zenodo.25033778)
- **Source problem:** [arXiv:2403.09515](https://arxiv.org/abs/2403.09515)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 188 | `31e7261d0c4c6048aa335339c90b90f2f0b5779679164fb7701f0c132c80f4f2` |
| [`Defs.lean`](Defs.lean) | 144 | `fff55522d9bb5dd838c96512d658cd9aaa9bb39d212c8d6eb479d9836fa4e5f8` |
| [`comparator.json`](comparator.json) | 15 | `75c80b85327c1c8998935a9a0cfe999cf8170a7cead61c386bf08c9ff706cf40` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `JaikinZapirain2403.main_target`
- **Exported answer/definition(s):** `JaikinZapirain2403.answer`
- **Permitted axioms:** `propext, Classical.choice, Quot.sound`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

namespace JaikinZapirain2403

/-- The augmentation homomorphism `ε : K[G] →+* K`, sending `∑ c_g g ↦ ∑ c_g`
(`arXiv:2403.09515`, Section 1 and Section 2.2). -/
noncomputable def augHom (K G : Type*) [hK : CommRing K] [hG : Group G] :
    MonoidAlgebra K G →+* K :=
  MonoidAlgebra.liftNCRingHom (RingHom.id K) (1 : G →* K) (fun x _y => Commute.one_right x)

/-- The augmentation ideal `I_{K[G]} = ker ε` of the group algebra `K[G]`, viewed as a left ideal
(`arXiv:2403.09515`, Section 1). -/
noncomputable def augIdeal (K G : Type*) [hK : CommRing K] [hG : Group G] :
    Ideal (MonoidAlgebra K G) :=
  RingHom.ker (augHom K G)

/-- For a subgroup `H ≤ G`, the relative augmentation left ideal `^G I_{K[H]}` of `K[G]` generated
by the image of `I_{K[H]}` under the canonical inclusion `K[H] ↪ K[G]`
(`arXiv:2403.09515`, Section 1 and Section 2.2). -/
noncomputable def relAugIdeal (K : Type*) {G : Type*} [hK : CommRing K] [hG : Group G]
    (H : Subgroup G) : Ideal (MonoidAlgebra K G) :=
  Ideal.span
    (MonoidAlgebra.mapDomainRingHom K H.subtype '' (augIdeal K H : Set (MonoidAlgebra K H)))

/-- The left `K[G]`-submodule `^G I_{K[H]}` viewed inside `I_{K[G]}`. -/
noncomputable def relAugSubmodule (K : Type*) {G : Type*} [hK : CommRing K] [hG : Group G]
    (H : Subgroup G) : Submodule (MonoidAlgebra K G) (augIdeal K G) :=
  Submodule.comap (augIdeal K G).subtype (relAugIdeal K H)

/-- The quotient left `K[G]`-module `I_{K[G]} / ^G I_{K[H]}`
(`arXiv:2403.09515`, Section 1 and Section 3.3). -/
abbrev AugQuot (K : Type*) {G : Type*} [hK : CommRing K] [hG : Group G]
    (H : Subgroup G) : Type _ :=
  augIdeal K G ⧸ relAugSubmodule K H

/-- The balancing relations defining the left `E`-vector space `E ⊗_R M` for a division `R`-ring
`ψ : R →+* E` and a left `R`-module `M`, as a left `E`-submodule of the free left `E`-module
`M →₀ E` (where `Finsupp.single m e` represents `e ⊗ m`). -/
noncomputable def baseChangeRel {R E : Type*} [hR : Ring R] [hE : DivisionRing E] (ψ : R →+* E)
    (M : Type*) [hM : AddCommGroup M] [hRM : Module R M] : Submodule E (M →₀ E) :=
  Submodule.span E
    ({ f | ∃ m₁ m₂ : M,
        f = Finsupp.single (m₁ + m₂) (1 : E) - Finsupp.single m₁ 1 - Finsupp.single m₂ 1 } ∪
     { f | ∃ (r : R) (m : M),
        f = Finsupp.single (r • m) (1 : E) - Finsupp.single m (ψ r) })

/-- The base-change left `E`-vector space `E ⊗_R M` associated to a division `R`-ring `ψ : R →+* E`
and a left `R`-module `M` (`arXiv:2403.09515`, Sections 1 and 2.5). -/
abbrev BaseChange {R E : Type*} [hR : Ring R] [hE : DivisionRing E] (ψ : R →+* E)
    (M : Type*) [hM : AddCommGroup M] [hRM : Module R M] : Type _ :=
  (M →₀ E) ⧸ baseChangeRel ψ M

/-- The canonical map `ι_M : M → E ⊗_R M`, `m ↦ 1 ⊗ m` (`arXiv:2403.09515`, Sections 1 and 3.1). -/
noncomputable def baseChangeMk {R E : Type*} [hR : Ring R] [hE : DivisionRing E] (ψ : R →+* E)
    {M : Type*} [hM : AddCommGroup M] [hRM : Module R M] (m : M) : BaseChange ψ M :=
  Submodule.Quotient.mk (Finsupp.single m (1 : E))

/-- The `D`-torsion submodule `tor_R(M) = ker(ι_M : M → D ⊗_R M)` of a left `R`-module `M`
with respect to a division `R`-ring `φ : R →+* D` (`arXiv:2403.09515`, Sections 1 and 3.1). -/
noncomputable def torSubmodule {R D : Type*} [hR : Ring R] [hD : DivisionRing D] (φ : R →+* D)
    (M : Type*) [hM : AddCommGroup M] [hRM : Module R M] : Submodule R M where
  carrier := { m : M | baseChangeMk φ m = 0 }
  zero_mem' := by
    have hrel :
        Finsupp.single ((0 : M) + 0) (1 : D) - Finsupp.single (0 : M) 1 -
          Finsupp.single (0 : M) 1 ∈ baseChangeRel φ M :=
      Submodule.subset_span (Or.inl ⟨0, 0, rfl⟩)
    rw [zero_add, sub_self, zero_sub] at hrel
    exact (Submodule.Quotient.mk_eq_zero _).mpr (neg_mem_iff.mp hrel)
  add_mem' {a b} ha hb := by
    have hrel :
        Finsupp.single (a + b) (1 : D) - Finsupp.single a 1 -
          Finsupp.single b 1 ∈ baseChangeRel φ M :=
      Submodule.subset_span (Or.inl ⟨a, b, rfl⟩)
    have hq : baseChangeMk φ (a + b) - baseChangeMk φ a - baseChangeMk φ b = 0 := by
      change Submodule.Quotient.mk (Finsupp.single (a + b) 1 - Finsupp.single a 1 -
        Finsupp.single b 1) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr hrel
    change baseChangeMk φ a = 0 at ha
    change baseChangeMk φ b = 0 at hb
    change baseChangeMk φ (a + b) = 0
    rw [ha, hb, sub_zero, sub_zero] at hq
    exact hq
  smul_mem' r {m} hm := by
    have hrel :
        Finsupp.single (r • m) (1 : D) - Finsupp.single m (φ r) ∈ baseChangeRel φ M :=
      Submodule.subset_span (Or.inr ⟨r, m, rfl⟩)
    have hsmul : Finsupp.single m (φ r) = φ r • Finsupp.single m (1 : D) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hq : baseChangeMk φ (r • m) - φ r • baseChangeMk φ m = 0 := by
      rw [hsmul] at hrel
      change Submodule.Quotient.mk (Finsupp.single (r • m) 1 -
        φ r • Finsupp.single m (1 : D)) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr hrel
    change baseChangeMk φ m = 0 at hm
    change baseChangeMk φ (r • m) = 0
    rw [hm, smul_zero, sub_zero] at hq
    exact hq

/-- Property (P1) (`arXiv:2403.09515`, Section 2.5): `φ : R →+* D` is a *universal division
`R`-ring of fractions* if `φ` is injective, its image generates `D` as a division ring, and for
every division `R`-ring `ψ : R →+* E` and every finitely presented left `R`-module `M`,
`dim_D (D ⊗_R M) ≤ dim_E (E ⊗_R M)`. -/
def IsUniversalDivisionRingOfFractions {R D : Type} [hR : Ring R] [hD : DivisionRing D]
    (φ : R →+* D) : Prop :=
  Function.Injective φ ∧
  (∀ S : Subring D, (∀ x ∈ S, x⁻¹ ∈ S) → φ.range ≤ S → S = ⊤) ∧
  ∀ (E : Type) [_hE : DivisionRing E] (ψ : R →+* E)
    (M : Type) [_hM : AddCommGroup M] [_hRM : Module R M] [_hFP : Module.FinitePresentation R M],
    Module.finrank D (BaseChange φ M) ≤ Module.finrank E (BaseChange ψ M)

/-- `G` is `φ`-subgroup rigid (`arXiv:2403.09515`, Section 3.3): for every finitely generated
subgroup `H ≤ G`, there exists a subgroup `Htilde ≤ G` containing `H` such that
`tor_{K[G]}(I_{K[G]} / ^G I_{K[H]}) = ^G I_{K[Htilde]} / ^G I_{K[H]}`. -/
def IsSubgroupRigidFor {K G D : Type} [hK : Field K] [hG : Group G] [hD : DivisionRing D]
    (φ : MonoidAlgebra K G →+* D) : Prop :=
  ∀ H : Subgroup G, H.FG →
    ∃ Htilde : Subgroup G, H ≤ Htilde ∧
      torSubmodule φ (AugQuot K H) =
        (relAugSubmodule K Htilde).map (relAugSubmodule K H).mkQ

/-- Conjecture 1 of Jaikin-Zapirain (`arXiv:2403.09515`, Section 4, Final comments):
let `F` be a free group and `p` an odd prime; then `F` is `𝒟_{𝔽_p[F]}`-subgroup rigid. -/
def Conjecture1 : Prop :=
  ∀ (α : Type) (p : ℕ) [_hp : Fact p.Prime], Odd p →
    ∀ (D : Type) [_hD : DivisionRing D] (φ : MonoidAlgebra (ZMod p) (FreeGroup α) →+* D),
      IsUniversalDivisionRingOfFractions φ →
      IsSubgroupRigidFor φ

/-- Anchor 1 (`arXiv:2403.09515`, Lemma 2.1): for any field `K`, group `G`, and subgroups
`H, T ≤ G`, if `^G I_{K[H]} ≤ ^G I_{K[T]}`, then `H ≤ T`. In particular, the closure
subgroup `Htilde` (when it exists) is unique. -/
theorem sanity_relAugIdeal_determines_subgroup {K G : Type*} [hK : Field K] [hG : Group G]
    (H T : Subgroup G) (h : relAugIdeal K H ≤ relAugIdeal K T) : H ≤ T := by
  sorry

/-- Anchor 2 (`arXiv:2403.09515`, Section 1): for any division `R`-ring `φ : R →+* D` and left
`R`-module `M`, an element `m ∈ M` lies in `torSubmodule φ M` if and only if it lies in the
kernel of every left `R`-linear map `M → D`. -/
theorem sanity_torSubmodule_iff_forall_hom {R D M : Type*} [hR : Ring R] [hD : DivisionRing D]
    [hM : AddCommGroup M] [hRM : Module R M] (φ : R →+* D) (m : M) :
    m ∈ torSubmodule φ M ↔
      ∀ f : M →+ D, (∀ (r : R) (x : M), f (r • x) = φ r * f x) → f m = 0 := by
  sorry

/-- Anchor 3 (trivial free group `F = FreeGroup Empty` over `𝔽_3`):
the augmentation homomorphism `𝔽_3[1] →+* 𝔽_3` is a universal division ring of fractions,
and `FreeGroup Empty` is subgroup rigid for it. -/
theorem sanity_trivial_free_group_universal_and_rigid :
    IsUniversalDivisionRingOfFractions (augHom (ZMod 3) (FreeGroup Empty)) ∧
    IsSubgroupRigidFor (augHom (ZMod 3) (FreeGroup Empty)) := by
  sorry

/-- Anchor 4 (infinite cyclic free group `F = FreeGroup Unit ≅ ℤ` over `𝔽_3`):
`𝔽_3[ℤ]` admits a universal division ring of fractions `φ : 𝔽_3[ℤ] →+* D`, for which `ℤ` is
`φ`-subgroup rigid, the trivial subgroup `⊥` is `D`-closed (`tor = ⊥`), and the index-`2`
subgroup `H = ⟨x²⟩` has full nonzero torsion (`tor = ⊤ ≠ ⊥`, so its `D`-closure is `⊤ = ℤ`). -/
theorem sanity_cyclic_free_group_universal_and_closure :
    ∃ (D : Type) (_hD : DivisionRing D) (φ : MonoidAlgebra (ZMod 3) (FreeGroup Unit) →+* D),
      IsUniversalDivisionRingOfFractions φ ∧
      IsSubgroupRigidFor φ ∧
      torSubmodule φ (AugQuot (ZMod 3) (⊥ : Subgroup (FreeGroup Unit))) = ⊥ ∧
      let H : Subgroup (FreeGroup Unit) := Subgroup.closure {(FreeGroup.of ()) ^ 2}
      torSubmodule φ (AugQuot (ZMod 3) H) = ⊤ ∧
      torSubmodule φ (AugQuot (ZMod 3) H) ≠ ⊥ := by
  sorry

def answer : Bool := sorry

theorem main_target :
    if answer then Conjecture1 else ¬ Conjecture1 := by
  sorry

end JaikinZapirain2403
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** main_target proves Conjecture1: for every type α (free group FreeGroup α of arbitrary rank), every prime p with p odd, and every ring homomorphism φ : (ZMod p)[FreeGroup α] → D into a division ring D that is a universal division ring of fractions (φ injective, its image generates D as a division ring, and Property (P1): dim_D(D ⊗ N) ≤ dim_E(E ⊗ N) for every division ring E over the group algebra and every finitely presented left module N), and every finitely generated subgroup H, there is a subgroup H̃ ⊇ H with tor_D(I/ᶠI_{K[H]}) = ᶠI_{K[H̃]}/ᶠI_{K[H]}. It is obtained from freeGroup_isSubgroupRigid, which proves the same statement for an arbitrary field K. Only the standard axioms propext, Quot.sound and Classical.choice are used.
- **Mechanization boundary:** Formalized: the bi-order on free groups and the Malcev–Neumann division ring K((F, ≺)); the free resolution of a module over K[F] and the vanishing of Tor₁ over K((F, ≺)) for submodules of K((F, ≺))-vector spaces (Lemma 4); the fir-based uniqueness and embedding of a universal division ring of fractions into K((F, ≺)); the Fell-type twisted pairings and the coalgebra criterion (Proposition 3); linear independence of group-like elements; the reduction of a finitely generated H to a finite-rank free factor; and Theorem 1 for finitely generated H over every field, specialized to F_p. Prose only: the transfer argument via Property (P1) as written in the note, the extension to arbitrary subgroups H by filtered colimits, and Corollary 2.
- **Statement divergences from source paper:** The Lean statement quantifies over finitely generated H (exactly the source paper's definition) and asserts existence of H̃; uniqueness, which follows from Lemma 2.1 of the source paper, is not part of the formal statement. The Lean hypothesis on D is injectivity plus division-ring generation plus (P1), whereas the note's Theorem 1 assumes (P1) only. The Lean proof reaches D by embedding it into the Malcev–Neumann ring K((F, ≺)) and applying the coalgebra criterion with E = D; the note instead applies the criterion with E = K((F, ≺)) and transfers the result to D through (P1). The note's extension to arbitrary subgroups H and its Corollary 2 (minimal-rank description of H̃, independence from K, Betti-number formulas) are not formalized.

## 3. Proof architecture and module map

MagnusMalcevNeumann builds a bi-order on FreeGroup α and the division ring MNSeries. FreeGroupFir and CohnUniqueness establish the ring-theoretic facts needed to show, in MalcevUniversal, that every universal division ring of fractions embeds into MNSeries over K[F]; MalcevUniversal also proves Tor₁-vanishing over MNSeries from the standard one-step free resolution. SubgroupRigidity proves the coalgebra criterion (twisted coefficient pairings plus Dedekind's lemma for group-like elements), giving torsionPreimage_eq_relAugSubmodule. Solution assembles these into freeGroup_isSubgroupRigid for all fields and main_target for ZMod p with p odd.

Total Lean source: **9 modules** (**10,138 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`BaseChangeAux.lean`](BaseChangeAux.lean) | 864 | BaseChangeAux: base change `E ⊗_R M`, torsion submodules, and matrix rank — `baseChangeMk_zero` (L31), `baseChangeMk_add` (L36), `baseChangeMk_smul` (L49), `baseChangeMk_neg` (L64), `baseChangeMk_sub` (L71), `baseChangeMk_sum` (L76), +51 more |
| [`Challenge.lean`](Challenge.lean) | 188 | `augHom` (L21), `augIdeal` (L27), `relAugIdeal` (L34), `relAugSubmodule` (L40), `AugQuot` (L46), `baseChangeRel` (L53), +12 more |
| [`CohnUniqueness.lean`](CohnUniqueness.lean) | 758 | CohnUniqueness: inner rank, full matrices, and Cohn's specialization lemma — `HasInnerFact` (L28), `IsFull` (L32), `innerRank` (L37), `hasInnerFact_innerRank` (L41), `innerRank_le_of_hasInnerFact` (L46), `innerRank_le_rows` (L51), +22 more |
| [`Defs.lean`](Defs.lean) | 144 | `augHom` (L21), `augIdeal` (L27), `relAugIdeal` (L34), `relAugSubmodule` (L40), `AugQuot` (L46), `baseChangeRel` (L53), +6 more |
| [`FreeGroupFir.lean`](FreeGroupFir.lean) | 2587 | FreeGroupFir: Fox derivatives and the group algebra of a free group — `FoxSemi` (L29), `foxGroupHom` (L74), `foxGroupHom_fst` (L77), `foxDerivGroup` (L87), `foxDerivGroup_one` (L90), `foxDerivGroup_of` (L93), +15 more |
| [`MagnusMalcevNeumann.lean`](MagnusMalcevNeumann.lean) | 1862 | MagnusMalcevNeumann: the Malcev–Neumann division ring `K((F, ≺))` — `WordSeries` (L27), `ext` (L35), `mul` (L46), `coeff_mul` (L58), `coeff_mul_eq_range` (L61), `one_mul'` (L76), +59 more |
| [`MalcevUniversal.lean`](MalcevUniversal.lean) | 1622 | MalcevUniversal: Tor-vanishing over `K((F, ≺))` and the embedding `𝒟 ↪ K((F, ≺))` — `baseChangeFinsuppEquiv` (L37), `baseChangeFinsuppEquiv_mk` (L71), `baseChangeFinsuppEquiv_symm_single` (L76), `baseChangeMap_comp` (L81), `baseChangeMap_id` (L89), `baseChangeMap_add` (L95), +17 more |
| [`Solution.lean`](Solution.lean) | 171 | Solution: free groups are `𝒟_{K[F]}`-subgroup rigid (Conjecture 1 of Jaikin-Zapirain) — `exists_malcevNeumann_embedding` (L42), `exists_finite_free_factor` (L70), `quotient_torsionPreimage_torsionFree` (L101), `freeGroup_isSubgroupRigid` (L137), `answer` (L162), `main_target` (L166) |
| [`SubgroupRigidity.lean`](SubgroupRigidity.lean) | 1942 | SubgroupRigidity: the Malcev–Neumann subgroup rigidity criterion (Proposition 3) — `groupActionLin` (L35), `diagGroupHom` (L50), `diagRingHom` (L70), `DiagTensor` (L87), `DiagTensor.ext` (L91), `diagRingHom_single_tmul` (L158), +11 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=9 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (requires `pip install numpy`) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms JaikinZapirain2403.main_target'
```
