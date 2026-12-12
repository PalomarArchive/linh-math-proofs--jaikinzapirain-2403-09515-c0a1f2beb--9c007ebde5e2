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
