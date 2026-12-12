module

public import Defs
public import SubgroupRigidity

/-!
# Solution: free groups are `𝒟_{K[F]}`-subgroup rigid (Conjecture 1 of Jaikin-Zapirain)

Headline assembly of the proof that Conjecture 1 of Jaikin-Zapirain (`arXiv:2403.09515`, §4) holds:
for every free group `F` (of arbitrary rank), every field `K` (in particular `K = 𝔽_p`, `p` odd) and
every universal division `K[F]`-ring of fractions `φ : K[F] →+* 𝒟`, and every finitely generated
subgroup `H ≤ F`, there is a subgroup `H̃ ⊇ H` with
`tor_𝒟(I_{K[F]} / ^F I_{K[H]}) = ^F I_{K[H̃]} / ^F I_{K[H]}`.

## Proof architecture

The argument runs through the Malcev–Neumann division ring `𝓜 = K((F, ≺))` of a bi-invariant
order `≺` on `F`:

* **Setting of Proposition 3** (`exists_malcevNeumann_embedding`, module `MalcevUniversal`): the
  division ring `𝒟` sits inside `𝓜` as a division subring containing `R = K[F]`.
* **Reduction to a finite-rank free factor** (`exists_finite_free_factor`): `H ≤ F₀ = ⟨X₀⟩` for a
  finite set `X₀` of free generators, as in Step 2(1) of Theorem 1.
* **Torsion truncation** (`quotient_torsionPreimage_torsionFree`): with `L = ^F I_{K[H]}` and
  `T = ker(I → I/L → 𝒟 ⊗_R (I/L))`, the module `M = I/T` is `𝒟`-torsion-free.
* **Proposition 3 / Step 1 of Theorem 1** (`torsionPreimage_eq_relAugSubmodule`, module
  `SubgroupRigidity`): `Tor_1^R(𝓜, ·)`-vanishing (module `MalcevUniversal`, Part 3), Fell-type
  absorption, and Dedekind's lemma for the group-like elements of the coalgebra `R/T` give
  `T = ^F I_{K[U]}` for `U = {g ∈ F : g - 1 ∈ T} ⊇ H`.
* **Theorem 1** (`freeGroup_isSubgroupRigid`) and **Conjecture 1** (`main_target`).
-/

@[expose] public section

namespace JaikinZapirain2403

/-! ## The Malcev–Neumann setting -/

/-- **Setting of Proposition 3.** Every universal division `K[F]`-ring of fractions
`φ : K[F] →+* 𝒟` admits a `K[F]`-ring embedding `θ : 𝒟 →+* K((F, ≺))`, so that `𝒟` is a division
subring of the Malcev–Neumann division ring containing `K[F]`. -/
theorem exists_malcevNeumann_embedding (K α D : Type) [Field K] [DivisionRing D]
    (φ : MonoidAlgebra K (FreeGroup α) →+* D) (hU : IsUniversalDivisionRingOfFractions φ) :
    ∃ θ : D →+* MNSeries K (OrderedFreeGroup α), θ.comp φ = MNSeries.ofFreeGroupAlgebra K α :=
  exists_ringHom_to_MNSeries_of_universal K α D φ hU

/-! ## Reduction to a finite-rank free factor -/

/-- A word all of whose letters lie in `S` represents an element of `⟨S⟩`. -/
private lemma mk_mem_closure_of_letters {α : Type} (S : Finset α) :
    ∀ l : List (α × Bool), (∀ p ∈ l, p.1 ∈ S) →
      FreeGroup.mk l ∈ Subgroup.closure (FreeGroup.of '' (S : Set α)) := by
  intro l hl
  induction l with
  | nil => exact Subgroup.one_mem _
  | cons hd tl ih =>
    have h1 : FreeGroup.mk (hd :: tl) = FreeGroup.mk [hd] * FreeGroup.mk tl := rfl
    rw [h1]
    refine Subgroup.mul_mem _ ?_ (ih fun p hp => hl p (List.mem_cons_of_mem _ hp))
    have hmem : FreeGroup.of hd.1 ∈ Subgroup.closure (FreeGroup.of '' (S : Set α)) :=
      Subgroup.subset_closure ⟨hd.1, hl hd (List.mem_cons_self ..), rfl⟩
    rcases hd with ⟨a, b⟩
    cases b
    · exact Subgroup.inv_mem _ hmem
    · exact hmem

/-- **Choice of `F₀` (Step 2(1) of Theorem 1).** Every finitely generated subgroup `H ≤ F` lies in
the free factor `F₀ = ⟨X₀⟩` spanned by a finite set `X₀` of free generators (the letters occurring
in the reduced words of a finite generating set of `H`). -/
theorem exists_finite_free_factor {α : Type} (H : Subgroup (FreeGroup α)) (hH : H.FG) :
    ∃ S : Finset α, H ≤ Subgroup.closure (FreeGroup.of '' (S : Set α)) := by
  classical
  obtain ⟨Gsub, hGsub⟩ := hH
  let G : Finset (FreeGroup α) := Gsub.image Subtype.val
  have hG : Subgroup.closure (G : Set (FreeGroup α)) = H := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨g, _, rfl⟩
      exact g.2
    · intro x hx
      have hle : Subsemigroup.closure (Gsub : Set H) ≤
          ((Subgroup.closure (G : Set (FreeGroup α))).comap H.subtype).toSubsemigroup := by
        rw [Subsemigroup.closure_le]
        intro g hg
        exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hg))
      have hx' : (⟨x, hx⟩ : H) ∈ Subsemigroup.closure (Gsub : Set H) := by rw [hGsub]; trivial
      exact hle hx'
  refine ⟨G.biUnion fun g => (g.toWord.map Prod.fst).toFinset, ?_⟩
  rw [← hG, Subgroup.closure_le]
  intro g hg
  rw [← FreeGroup.mk_toWord (x := g)]
  refine mk_mem_closure_of_letters _ g.toWord fun p hp => ?_
  exact Finset.mem_biUnion.mpr ⟨g, hg, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩

/-! ## Torsion truncation `T` and the torsion-free quotient `M = I/T` -/

/-- **Torsion truncation.** For `L = ^F I_{K[H]}` and
`T = ker(I → I/L → 𝒟 ⊗_R (I/L))`, the quotient `M = I/T ≅ (I/L) / tor_𝒟(I/L)` is
`𝒟`-torsion-free. -/
theorem quotient_torsionPreimage_torsionFree {K α D : Type} [Field K] [DivisionRing D]
    (φ : MonoidAlgebra K (FreeGroup α) →+* D) (H : Subgroup (FreeGroup α)) :
    torSubmodule φ (augIdeal K (FreeGroup α) ⧸
      Submodule.comap (relAugSubmodule K H).mkQ (torSubmodule φ (AugQuot K H))) = ⊥ := by
  let L := relAugSubmodule K H
  let T := Submodule.comap L.mkQ (torSubmodule φ (AugQuot K H))
  have hLT : L ≤ T := fun x hx => by
    change L.mkQ x ∈ torSubmodule φ (AugQuot K H)
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hx]
    exact (torSubmodule φ _).zero_mem
  let eM : (AugQuot K H ⧸ torSubmodule φ (AugQuot K H)) ≃ₗ[MonoidAlgebra K (FreeGroup α)]
      (augIdeal K (FreeGroup α) ⧸ T) :=
    LinearEquiv.ofLinearMap
      (Submodule.liftQ _ (Submodule.liftQ _ T.mkQ (fun x hx =>
          (Submodule.Quotient.mk_eq_zero T).mpr (hLT hx))) (by
        intro q hq
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact (Submodule.Quotient.mk_eq_zero T).mpr hq))
      (Submodule.liftQ _ ((torSubmodule φ (AugQuot K H)).mkQ.comp L.mkQ) (fun x hx =>
        (Submodule.Quotient.mk_eq_zero _).mpr hx))
      (by
        apply Submodule.linearMap_qext T
        apply LinearMap.ext; intro x; rfl)
      (by
        apply Submodule.linearMap_qext (torSubmodule φ (AugQuot K H))
        apply Submodule.linearMap_qext L
        apply LinearMap.ext; intro x; rfl)
  exact torSubmodule_of_injective φ eM.symm.toLinearMap eM.symm.injective
    (torSubmodule_quot_tor_eq_bot φ)

/-! ## Theorem 1 and Conjecture 1 -/

/-- **Theorem 1 (all fields).** For every field `K`, every free group `F = FreeGroup α` of arbitrary
rank, and every universal division ring of fractions `φ : K[F] →+* 𝒟`, the group `F` is
`φ`-subgroup rigid: for each finitely generated `H ≤ F` there is `H̃ ⊇ H` with
`tor_𝒟(I_{K[F]} / ^F I_{K[H]}) = ^F I_{K[H̃]} / ^F I_{K[H]}`. -/
theorem freeGroup_isSubgroupRigid (K α D : Type) [Field K] [DivisionRing D]
    (φ : MonoidAlgebra K (FreeGroup α) →+* D) (hU : IsUniversalDivisionRingOfFractions φ) :
    IsSubgroupRigidFor φ := by
  -- `𝒟` is a division subring of the Malcev–Neumann division ring `K((F, ≺))`.
  obtain ⟨θ, hθ⟩ := exists_malcevNeumann_embedding K α D φ hU
  intro H hH
  -- `H` lies in a finite-rank free factor `F₀ = ⟨X₀⟩`.
  obtain ⟨S, hHS⟩ := exists_finite_free_factor H hH
  -- The torsion truncation `T ⊇ L` and the torsion-free quotient `M = I/T`.
  let L := relAugSubmodule K H
  let T := Submodule.comap L.mkQ (torSubmodule φ (AugQuot K H))
  have hLT : L ≤ T := fun x hx => by
    change L.mkQ x ∈ torSubmodule φ (AugQuot K H)
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hx]
    exact (torSubmodule φ _).zero_mem
  have hM_tor : torSubmodule φ (augIdeal K (FreeGroup α) ⧸ T) = ⊥ :=
    quotient_torsionPreimage_torsionFree φ H
  -- Proposition 3: `T = ^F I_{K[U]}` for a subgroup `U ⊇ H`.
  obtain ⟨U, hHU, hTU⟩ :=
    torsionPreimage_eq_relAugSubmodule K α D φ hU.1 θ hθ H S hHS T rfl hLT hM_tor
  refine ⟨U, hHU, ?_⟩
  rw [← hTU]
  exact (Submodule.map_comap_eq_of_surjective L.mkQ_surjective _).symm

/-- The conjecture is true. -/
def answer : Bool := true

/-- **Conjecture 1 of Jaikin-Zapirain (`arXiv:2403.09515`, §4) holds:** for every free group `F`
and every odd prime `p`, `F` is `𝒟_{𝔽_p[F]}`-subgroup rigid. This is Theorem 1 with `K = 𝔽_p`. -/
theorem main_target :
    if answer then Conjecture1 else ¬ Conjecture1 := by
  intro α p _ _ D _ φ hU
  exact freeGroup_isSubgroupRigid (ZMod p) α D φ hU

end JaikinZapirain2403
