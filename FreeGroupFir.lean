module

public import BaseChangeAux
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# FreeGroupFir: Fox derivatives and the group algebra of a free group

* Part 1 — the Fox-derivative isomorphism `I_{K[F]} ≃ ⊕_{x ∈ X} K[F] (x - 1)`
  (`augIdealEquivFinsupp`): the augmentation ideal of a free group algebra is free on
  `{x - 1 : x ∈ X}` [Brown, *Cohomology of Groups*, Prop. II.4.3].
* Part 2 — Lewin's Schreier-type theorem that `K[F]` is a left fir, which feeds the inner-rank /
  full-matrix theory used for the universal embedding `𝒟 ↪ K((F, ≺))`.
-/

@[expose] public section

namespace JaikinZapirain2403

/-! ### Part 1: Fox Derivative Isomorphism `augIdeal K (FreeGroup α) ≃ₗ[K[F]] (α →₀ K[F])` -/

section FoxDeriv

variable (K α : Type*) [Field K]

/-- Semidirect product `FreeGroup α × (α →₀ MonoidAlgebra K (FreeGroup α))` used to construct
the left Fox derivative via `FreeGroup.lift`. -/
structure FoxSemi (K α : Type*) [CommRing K] where
  fst : FreeGroup α
  snd : α →₀ MonoidAlgebra K (FreeGroup α)

noncomputable instance instGroupFoxSemi (K α : Type*) [CommRing K] : Group (FoxSemi K α) where
  one := ⟨1, 0⟩
  mul x y := ⟨x.fst * y.fst, x.snd + MonoidAlgebra.single x.fst (1 : K) • y.snd⟩
  inv x := ⟨x.fst⁻¹, -(MonoidAlgebra.single x.fst⁻¹ (1 : K) • x.snd)⟩
  mul_assoc a b c := by
    cases a with | mk fa sa =>
    cases b with | mk fb sb =>
    cases c with | mk fc sc =>
    change FoxSemi.mk ((fa * fb) * fc)
        ((sa + MonoidAlgebra.single fa (1 : K) • sb) +
          MonoidAlgebra.single (fa * fb) (1 : K) • sc) =
      FoxSemi.mk (fa * (fb * fc))
        (sa + MonoidAlgebra.single fa (1 : K) • (sb + MonoidAlgebra.single fb (1 : K) • sc))
    congr 1
    · exact mul_assoc fa fb fc
    · rw [smul_add, smul_smul, MonoidAlgebra.single_mul_single, one_mul, add_assoc]
  one_mul a := by
    cases a with | mk fa sa =>
    change FoxSemi.mk (1 * fa) (0 + MonoidAlgebra.single (1 : FreeGroup α) (1 : K) • sa) =
      FoxSemi.mk fa sa
    congr 1
    · exact one_mul fa
    · rw [zero_add]
      change (1 : MonoidAlgebra K (FreeGroup α)) • sa = sa
      rw [one_smul]
  mul_one a := by
    cases a with | mk fa sa =>
    change FoxSemi.mk (fa * 1) (sa + MonoidAlgebra.single fa (1 : K) • 0) = FoxSemi.mk fa sa
    congr 1
    · exact mul_one fa
    · rw [smul_zero, add_zero]
  inv_mul_cancel a := by
    cases a with | mk fa sa =>
    change FoxSemi.mk (fa⁻¹ * fa)
        (-(MonoidAlgebra.single fa⁻¹ (1 : K) • sa) +
          MonoidAlgebra.single fa⁻¹ (1 : K) • sa) =
      FoxSemi.mk 1 0
    congr 1
    · exact inv_mul_cancel fa
    · exact neg_add_cancel _

noncomputable def foxGroupHom : FreeGroup α →* FoxSemi K α :=
  FreeGroup.lift fun a => ⟨FreeGroup.of a, Finsupp.single a (1 : MonoidAlgebra K (FreeGroup α))⟩

lemma foxGroupHom_fst (g : FreeGroup α) : (foxGroupHom K α g).fst = g := by
  induction g using FreeGroup.induction_on with
  | one => rfl
  | of a => simp [foxGroupHom]
  | inv_of a => simp [foxGroupHom]; rfl
  | mul x y hx hy =>
      rw [map_mul]
      change (foxGroupHom K α x).fst * (foxGroupHom K α y).fst = x * y
      rw [hx, hy]

noncomputable def foxDerivGroup (g : FreeGroup α) : α →₀ MonoidAlgebra K (FreeGroup α) :=
  (foxGroupHom K α g).snd

lemma foxDerivGroup_one : foxDerivGroup K α 1 = 0 := by
  simp [foxDerivGroup, map_one]; rfl

lemma foxDerivGroup_of (a : α) :
    foxDerivGroup K α (FreeGroup.of a) = Finsupp.single a 1 := by
  simp [foxDerivGroup, foxGroupHom]

lemma foxDerivGroup_mul (g h : FreeGroup α) :
    foxDerivGroup K α (g * h) =
      foxDerivGroup K α g + MonoidAlgebra.single g (1 : K) • foxDerivGroup K α h := by
  unfold foxDerivGroup
  rw [map_mul]
  change (foxGroupHom K α g).snd +
      MonoidAlgebra.single (foxGroupHom K α g).fst (1 : K) • (foxGroupHom K α h).snd = _
  rw [foxGroupHom_fst]

lemma foxDerivGroup_inv_of (a : α) :
    foxDerivGroup K α (FreeGroup.of a)⁻¹ =
      Finsupp.single a (-MonoidAlgebra.single (FreeGroup.of a)⁻¹ (1 : K)) := by
  have h := foxDerivGroup_mul K α (FreeGroup.of a)⁻¹ (FreeGroup.of a)
  rw [inv_mul_cancel, foxDerivGroup_one, foxDerivGroup_of] at h
  have h1 := eq_neg_of_add_eq_zero_left h.symm
  rw [h1, Finsupp.smul_single, smul_eq_mul, mul_one, ← Finsupp.single_neg]

/-- The `K`-linear Fox derivative `D : K[F] →ₗ[K] (α →₀ K[F])`. -/
noncomputable def foxDeriv :
    MonoidAlgebra K (FreeGroup α) →ₗ[K] (α →₀ MonoidAlgebra K (FreeGroup α)) :=
  { toFun := fun r => Finsupp.linearCombination K (foxDerivGroup K α) (MonoidAlgebra.coeffAddEquiv r)
    map_add' := fun a b => by simp [map_add]
    map_smul' := fun c r => by
      change Finsupp.linearCombination K (foxDerivGroup K α) (c • MonoidAlgebra.coeffAddEquiv r) = _
      rw [map_smul]
      rfl }

lemma foxDeriv_single (g : FreeGroup α) (c : K) :
    foxDeriv K α (MonoidAlgebra.single g c) = c • foxDerivGroup K α g := by
  change Finsupp.linearCombination K (foxDerivGroup K α) (Finsupp.single g c) = _
  simp [Finsupp.linearCombination_single]

lemma foxDeriv_one : foxDeriv K α 1 = 0 := by
  change foxDeriv K α (MonoidAlgebra.single 1 1) = 0
  rw [foxDeriv_single, foxDerivGroup_one, smul_zero]

lemma foxDeriv_mul (r s : MonoidAlgebra K (FreeGroup α)) :
    foxDeriv K α (r * s) = augHom K (FreeGroup α) s • foxDeriv K α r + r • foxDeriv K α s := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r₁ r₂ ih₁ ih₂ =>
      simp only [add_mul, map_add, smul_add, add_smul, ih₁, ih₂]
      abel
  | single g c =>
      induction s using MonoidAlgebra.induction_linear with
      | zero => simp
      | add s₁ s₂ ih₁ ih₂ =>
          simp only [mul_add, map_add, add_smul, smul_add, ih₁, ih₂]
          abel
      | single h d =>
          rw [MonoidAlgebra.single_mul_single, foxDeriv_single, foxDerivGroup_mul,
            foxDeriv_single, foxDeriv_single]
          have haug : augHom K (FreeGroup α) (MonoidAlgebra.single h d) = d := by
            simp [augHom, MonoidAlgebra.liftNCRingHom_single]
          rw [haug, smul_add, mul_smul]
          congr 1
          · rw [smul_comm]
          · ext a
            simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
            have h1 : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : K) := by
              rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
            rw [h1, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]

/-- Reconstruct an augmentation-ideal element from its Fox coordinates `∑ a, f a * (of a - 1)`. -/
noncomputable def foxReconstruct :
    (α →₀ MonoidAlgebra K (FreeGroup α)) →ₗ[MonoidAlgebra K (FreeGroup α)]
      MonoidAlgebra K (FreeGroup α) :=
  Finsupp.linearCombination (MonoidAlgebra K (FreeGroup α))
    (fun a => MonoidAlgebra.single (FreeGroup.of a) (1 : K) - 1)

lemma augHom_foxReconstruct (f : α →₀ MonoidAlgebra K (FreeGroup α)) :
    augHom K (FreeGroup α) (foxReconstruct K α f) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | single a r =>
      simp [foxReconstruct, Finsupp.linearCombination_single, smul_eq_mul, map_mul,
        augHom, MonoidAlgebra.liftNCRingHom_single]

lemma foxReconstruct_foxDerivGroup (g : FreeGroup α) :
    foxReconstruct K α (foxDerivGroup K α g) = MonoidAlgebra.single g (1 : K) - 1 := by
  induction g using FreeGroup.induction_on with
  | one =>
      rw [foxDerivGroup_one, map_zero]
      change (0 : MonoidAlgebra K (FreeGroup α)) = 1 - 1
      rw [sub_self]
  | of a =>
      rw [foxDerivGroup_of]
      simp [foxReconstruct, Finsupp.linearCombination_single]
  | inv_of a =>
      rw [foxDerivGroup_inv_of]
      simp only [foxReconstruct, Finsupp.linearCombination_single, smul_eq_mul, neg_mul, mul_sub,
        mul_one, MonoidAlgebra.single_mul_single, inv_mul_cancel]
      change -(1 : MonoidAlgebra K (FreeGroup α)) -
        (-MonoidAlgebra.single (FreeGroup.of a)⁻¹ (1 : K)) =
        MonoidAlgebra.single (FreeGroup.of a)⁻¹ (1 : K) - 1
      abel
  | mul x y ihx ihy =>
      rw [foxDerivGroup_mul, map_add, map_smul, ihx, ihy]
      simp only [smul_eq_mul, mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul]
      abel

lemma foxReconstruct_foxDeriv (r : MonoidAlgebra K (FreeGroup α)) :
    foxReconstruct K α (foxDeriv K α r) = r - MonoidAlgebra.single 1 (augHom K (FreeGroup α) r) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r₁ r₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂, MonoidAlgebra.single_add]
      abel
  | single g c =>
      rw [foxDeriv_single, LinearMap.map_smul_of_tower, foxReconstruct_foxDerivGroup]
      have haug : augHom K (FreeGroup α) (MonoidAlgebra.single g c) = c := by
        simp [augHom, MonoidAlgebra.liftNCRingHom_single]
      rw [haug, smul_sub, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have h1 : c • (1 : MonoidAlgebra K (FreeGroup α)) = MonoidAlgebra.single 1 c := by
        change c • MonoidAlgebra.single (1 : FreeGroup α) (1 : K) = _
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [h1]

lemma foxDeriv_foxReconstruct (f : α →₀ MonoidAlgebra K (FreeGroup α)) :
    foxDeriv K α (foxReconstruct K α f) = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | single a r =>
      simp only [foxReconstruct, Finsupp.linearCombination_single, smul_eq_mul]
      rw [foxDeriv_mul]
      have haug : augHom K (FreeGroup α) (MonoidAlgebra.single (FreeGroup.of a) (1 : K) - 1) = 0 := by
        simp [augHom, MonoidAlgebra.liftNCRingHom_single]
      rw [haug, zero_smul, zero_add, map_sub, foxDeriv_single, foxDerivGroup_of, one_smul,
        foxDeriv_one, sub_zero, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The augmentation ideal `I_{K[F]}` of a free group `F = FreeGroup α` is free as a left
`K[F]`-module with basis `{of a - 1 | a : α}`. -/
noncomputable def augIdealEquivFinsupp :
    augIdeal K (FreeGroup α) ≃ₗ[MonoidAlgebra K (FreeGroup α)]
      (α →₀ MonoidAlgebra K (FreeGroup α)) where
  toFun x := foxDeriv K α x.1
  invFun f := ⟨foxReconstruct K α f, augHom_foxReconstruct K α f⟩
  map_add' x y := map_add (foxDeriv K α) x.1 y.1
  map_smul' r x := by
    change foxDeriv K α (r * x.1) = r • foxDeriv K α x.1
    rw [foxDeriv_mul]
    have hx : augHom K (FreeGroup α) x.1 = 0 := x.2
    rw [hx, zero_smul, zero_add]
  left_inv x := by
    apply Subtype.ext
    change foxReconstruct K α (foxDeriv K α x.1) = x.1
    rw [foxReconstruct_foxDeriv]
    have hx : augHom K (FreeGroup α) x.1 = 0 := x.2
    rw [hx, MonoidAlgebra.single_zero, sub_zero]
  right_inv f := foxDeriv_foxReconstruct K α f

lemma foxDerivGroup_support_subset {S : Set α} {g : FreeGroup α}
    (hg : g ∈ Subgroup.closure (FreeGroup.of '' S)) (a : α) (ha : a ∉ S) :
    foxDerivGroup K α g a = 0 := by
  refine Subgroup.closure_induction (p := fun g _ => foxDerivGroup K α g a = 0) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨b, hb, rfl⟩
    rw [foxDerivGroup_of, Finsupp.single_eq_of_ne (by rintro rfl; exact ha hb)]
  · rw [foxDerivGroup_one]; rfl
  · intro x y _ _ hx hy
    rw [foxDerivGroup_mul, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, hx, hy,
      smul_zero, add_zero]
  · intro x _ hx
    have hmul := foxDerivGroup_mul K α x⁻¹ x
    rw [inv_mul_cancel, foxDerivGroup_one] at hmul
    have h0 := congrArg (fun f => f a) hmul.symm
    simp only [Finsupp.zero_apply, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, hx,
      smul_zero, add_zero] at h0
    exact h0

lemma relAugSubmodule_foxDeriv_eq_zero {S : Set α} {H : Subgroup (FreeGroup α)}
    (hHS : H ≤ Subgroup.closure (FreeGroup.of '' S))
    (x : augIdeal K (FreeGroup α)) (hx : x ∈ relAugSubmodule K H)
    (a : α) (ha : a ∉ S) :
    augIdealEquivFinsupp K α x a = 0 := by
  change foxDeriv K α x.1 a = 0
  have hx' : x.1 ∈ relAugIdeal K H := hx
  refine Submodule.span_induction (p := fun y _ => foxDeriv K α y a = 0)
    ?_ (by simp) (fun y z _ _ hy hz => by simp [hy, hz]) ?_ hx'
  · rintro _ ⟨w, hw, rfl⟩
    have hlin : ∀ z : MonoidAlgebra K H,
        foxDeriv K α (MonoidAlgebra.mapDomainRingHom K H.subtype z) a = 0 := by
      intro z
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add z₁ z₂ ih₁ ih₂ =>
          rw [map_add, map_add, Finsupp.add_apply, ih₁, ih₂, add_zero]
      | single h c =>
          simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
            Subgroup.coe_subtype, foxDeriv_single, Finsupp.coe_smul, Pi.smul_apply]
          rw [foxDerivGroup_support_subset K α (hHS h.2) a ha, smul_zero]
    exact hlin w
  · intro r y hy hya
    have hy_aug : augHom K (FreeGroup α) y = 0 := by
      refine Submodule.span_induction (p := fun z _ => augHom K (FreeGroup α) z = 0)
        ?_ (by simp) (fun z₁ z₂ _ _ h₁ h₂ => by simp [h₁, h₂])
        (fun s z _ hz => by simp [hz]) hy
      rintro _ ⟨w, hw, rfl⟩
      have hcomp : augHom K (FreeGroup α) (MonoidAlgebra.mapDomainRingHom K H.subtype w) =
          augHom K H w := by
        refine MonoidAlgebra.induction_linear
          (motive := fun w => augHom K (FreeGroup α) (MonoidAlgebra.mapDomainRingHom K H.subtype w) =
            augHom K H w) w ?_ ?_ ?_
        · simp
        · intro w₁ w₂ ih₁ ih₂
          rw [map_add, map_add, map_add, ih₁, ih₂]
        · intro h c
          simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
            augHom, MonoidAlgebra.liftNCRingHom_single]
      rw [hcomp]
      exact hw
    change foxDeriv K α (r * y) a = 0
    rw [foxDeriv_mul, hy_aug, zero_smul, zero_add, Finsupp.coe_smul, Pi.smul_apply, hya, smul_zero]

end FoxDeriv

/-! ### Part 2: Lewin's 1969 Schreier Theorem (`K[FreeGroup α]` Is a Left Fir) -/

section LewinFir

variable {K α : Type*} [Field K]

/-- Total well-order on signed letters `α × Bool` induced by `WellOrderingRel` on `α`. -/
private def letterLt (x y : α × Bool) : Prop :=
  WellOrderingRel x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 = false ∧ y.2 = true)

private lemma letterLt_wf : WellFounded (letterLt (α := α)) := by
  have h1 : WellFounded (WellOrderingRel (α := α)) := WellOrderingRel.isWellOrder.wf
  have h2 : WellFounded (fun b₁ b₂ : Bool => b₁ = false ∧ b₂ = true) := by
    refine ⟨fun b => ?_⟩
    cases b
    · exact ⟨_, fun _ h => by cases h.2⟩
    · exact ⟨_, fun y hy => by cases hy.1; exact ⟨_, fun _ h => by cases h.2⟩⟩
  exact (WellFounded.prod_lex h1 h2).mono fun x y h => by
    rcases h with h | ⟨h1, h2, h3⟩
    · exact Prod.Lex.left _ _ h
    · cases x; cases y; simp only at h1 h2 h3; subst h1 h2 h3
      exact Prod.Lex.right _ ⟨rfl, rfl⟩

private lemma letterLt_irrefl (x : α × Bool) : ¬ letterLt x x := by
  rintro (h | ⟨_, hf, ht⟩)
  · exact irrefl_of WellOrderingRel x.1 h
  · rw [hf] at ht; cases ht

private lemma letterLt_trans {x y z : α × Bool} (hxy : letterLt x y) (hyz : letterLt y z) :
    letterLt x z := by
  rcases hxy with h1 | ⟨e1, f1, t1⟩ <;> rcases hyz with h2 | ⟨e2, f2, t2⟩
  · exact Or.inl (trans_of WellOrderingRel h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · rw [t1] at f2; cases f2

private lemma letterLt_trich (x y : α × Bool) : letterLt x y ∨ x = y ∨ letterLt y x := by
  rcases trichotomous_of WellOrderingRel x.1 y.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · cases x with | mk x1 x2 => cases y with | mk y1 y2 =>
    simp only at h; subst h
    cases x2 <;> cases y2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl h))

private lemma listLex_trans {l₁ l₂ l₃ : List (α × Bool)}
    (h12 : List.Lex letterLt l₁ l₂) (h23 : List.Lex letterLt l₂ l₃) :
    List.Lex letterLt l₁ l₃ := by
  induction h12 generalizing l₃ with
  | nil =>
      cases h23 with
      | rel _ => exact List.Lex.nil
      | cons _ => exact List.Lex.nil
  | rel hab =>
      cases h23 with
      | rel hbc => exact List.Lex.rel (letterLt_trans hab hbc)
      | cons _ => exact List.Lex.rel hab
  | cons _ ih =>
      cases h23 with
      | rel hbc => exact List.Lex.rel hbc
      | cons h23' => exact List.Lex.cons (ih h23')

private lemma listLex_irrefl (l : List (α × Bool)) : ¬ List.Lex letterLt l l := by
  induction l with
  | nil => intro h; cases h
  | cons a l ih =>
      intro h
      cases h with
      | rel ha => exact letterLt_irrefl a ha
      | cons h' => exact ih h'

private lemma listLex_trich (l₁ l₂ : List (α × Bool)) :
    List.Lex letterLt l₁ l₂ ∨ l₁ = l₂ ∨ List.Lex letterLt l₂ l₁ := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => exact Or.inr (Or.inl rfl)
      | cons b t => exact Or.inl List.Lex.nil
  | cons a s ih =>
      cases l₂ with
      | nil => exact Or.inr (Or.inr List.Lex.nil)
      | cons b t =>
          rcases letterLt_trich a b with hab | rfl | hba
          · exact Or.inl (List.Lex.rel hab)
          · rcases ih t with h | rfl | h
            · exact Or.inl (List.Lex.cons h)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (List.Lex.cons h))
          · exact Or.inr (Or.inr (List.Lex.rel hba))

private lemma listLex_wf_fixedLen : ∀ k : ℕ,
    WellFounded (fun l₁ l₂ : {l : List (α × Bool) // l.length = k} => List.Lex letterLt l₁.1 l₂.1)
  | 0 => ⟨fun ⟨l, hl⟩ => ⟨_, fun ⟨l', hl'⟩ h => by
      cases l with
      | nil =>
        cases l' with
        | nil => cases h
        | cons _ _ => simp at hl'
      | cons _ _ => simp at hl⟩⟩
  | k + 1 => by
      have ih := listLex_wf_fixedLen k
      let f : {l : List (α × Bool) // l.length = k + 1} →
          (α × Bool) × {l : List (α × Bool) // l.length = k} := fun ⟨l, hl⟩ =>
        match l, hl with
        | a :: t, h => (a, ⟨t, by simpa using h⟩)
      refine (InvImage.wf f (WellFounded.prod_lex letterLt_wf ih)).mono ?_
      rintro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ h
      cases l₁ with
      | nil => simp at hl₁
      | cons a s =>
        cases l₂ with
        | nil => simp at hl₂
        | cons b t =>
          cases h with
          | rel hab => exact Prod.Lex.left _ _ hab
          | cons hst => exact Prod.Lex.right _ hst

section WithDecEq
variable [DecidableEq α]

/-- Well-founded total order on `Fin n × FreeGroup α` comparing `(w.toWord.length, i, toWord_lex)`. -/
private def basisLt {n : ℕ} (p q : Fin n × FreeGroup α) : Prop :=
  p.2.toWord.length < q.2.toWord.length ∨
  (p.2.toWord.length = q.2.toWord.length ∧
    (p.1 < q.1 ∨ (p.1 = q.1 ∧ List.Lex letterLt p.2.toWord q.2.toWord)))

private lemma basisLt_wf {n : ℕ} : WellFounded (basisLt (α := α) (n := n)) := by
  refine ⟨fun ⟨i, w⟩ => ?_⟩
  suffices ∀ (k : ℕ) (i : Fin n) (w : FreeGroup α), w.toWord.length = k →
      Acc (basisLt (α := α) (n := n)) (i, w) from this w.toWord.length i w rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro i
    induction i using WellFounded.induction (wellFounded_lt (α := Fin n)) with
    | h i ihi =>
      suffices ∀ (l : {l : List (α × Bool) // l.length = k}),
          ∀ w : FreeGroup α, ∀ hw : w.toWord.length = k, l = ⟨w.toWord, hw⟩ →
            Acc (basisLt (α := α) (n := n)) (i, w) from
        fun w hw => this ⟨w.toWord, hw⟩ w hw rfl
      intro l
      induction l using (listLex_wf_fixedLen k).induction with
      | h l ihl =>
        intro w hw hl
        refine ⟨_, fun ⟨j, u⟩ hlt => ?_⟩
        rcases hlt with hlen | ⟨hlen, hj | ⟨rfl, hlex⟩⟩
        · exact ihk u.toWord.length (hw ▸ hlen) j u rfl
        · exact ihi j hj u (hlen.trans hw)
        · subst hl
          exact ihl ⟨u.toWord, hlen.trans hw⟩ hlex u (hlen.trans hw) rfl

private lemma basisLt_irrefl {n : ℕ} (p : Fin n × FreeGroup α) : ¬ basisLt p p := by
  rintro (h | ⟨_, h | ⟨_, h⟩⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h
  · exact listLex_irrefl _ h

private lemma basisLt_trans {n : ℕ} {p q r : Fin n × FreeGroup α}
    (hpq : basisLt p q) (hqr : basisLt q r) : basisLt p r := by
  rcases hpq with h1 | ⟨e1, hi1 | ⟨ei1, hl1⟩⟩ <;> rcases hqr with h2 | ⟨e2, hi2 | ⟨ei2, hl2⟩⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, Or.inl (hi1.trans hi2)⟩
  · exact Or.inr ⟨e1.trans e2, Or.inl (ei2 ▸ hi1)⟩
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, Or.inl (ei1.symm ▸ hi2)⟩
  · exact Or.inr ⟨e1.trans e2, Or.inr ⟨ei1.trans ei2, listLex_trans hl1 hl2⟩⟩

private lemma basisLt_trich {n : ℕ} (p q : Fin n × FreeGroup α) :
    basisLt p q ∨ p = q ∨ basisLt q p := by
  rcases lt_trichotomy p.2.toWord.length q.2.toWord.length with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy p.1 q.1 with hi | hi | hi
    · exact Or.inl (Or.inr ⟨h, Or.inl hi⟩)
    · rcases listLex_trich p.2.toWord q.2.toWord with hl | hl | hl
      · exact Or.inl (Or.inr ⟨h, Or.inr ⟨hi, hl⟩⟩)
      · exact Or.inr (Or.inl (Prod.ext hi (FreeGroup.toWord_injective hl)))
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm, Or.inr ⟨hi.symm, hl⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, Or.inl hi⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Key monotonicity of `basisLt`: left-multiplying by a letter `s` that does not cancel on `q`
strictly preserves `basisLt`. -/
private lemma basisLt_mul_letter {n : ℕ} (s : α × Bool) {p q : Fin n × FreeGroup α}
    (hpq : basisLt p q)
    (hred : (FreeGroup.mk [s] * q.2).toWord = s :: q.2.toWord) :
    basisLt (p.1, FreeGroup.mk [s] * p.2) (q.1, FreeGroup.mk [s] * q.2) := by
  rcases s with ⟨a, b⟩
  have hlen_q : (FreeGroup.mk [(a, b)] * q.2).toWord.length = q.2.toWord.length + 1 := by
    rw [hred]; rfl
  have hlen_p : (FreeGroup.mk [(a, b)] * p.2).toWord.length ≤ p.2.toWord.length + 1 := by
    rw [FreeGroup.toWord_mk_mul_eq]
    split_ifs
    · rw [List.length_tail]; omega
    · simp
  dsimp only [basisLt]
  rcases hpq with hlen | ⟨hlen, hi | ⟨hi, hlex⟩⟩
  · exact Or.inl (by omega)
  · rw [FreeGroup.toWord_mk_mul_eq]
    split_ifs with hcancel
    · left
      rw [List.length_tail]; omega
    · right
      refine ⟨by simp [hlen_q, hlen], Or.inl hi⟩
  · rw [FreeGroup.toWord_mk_mul_eq]
    split_ifs with hcancel
    · left
      rw [List.length_tail]; omega
    · right
      refine ⟨by simp [hlen_q, hlen], Or.inr ⟨hi, ?_⟩⟩
      rw [hred]
      exact List.Lex.cons hlex

/-- Left-multiplying `x` by `mk [s]` either cancels the head or prepends `s`. -/
private lemma toWord_letter_mul_cases (s : α × Bool) (x : FreeGroup α) :
    ((FreeGroup.mk [s] * x).toWord = s :: x.toWord ∧ x.toWord.head? ≠ some (s.1, !s.2)) ∨
    (∃ rest, x.toWord = (s.1, !s.2) :: rest ∧ (FreeGroup.mk [s] * x).toWord = rest) := by
  rcases s with ⟨a, b⟩
  rw [FreeGroup.toWord_mk_mul_eq]
  split_ifs with h
  · right
    cases hw : x.toWord with
    | nil => simp [hw] at h
    | cons hd tl =>
      rw [hw] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      exact ⟨tl, by rw [h], rfl⟩
  · exact Or.inl ⟨rfl, h⟩

private lemma mk_cons_eq (s : α × Bool) (t : List (α × Bool)) :
    FreeGroup.mk (s :: t) = FreeGroup.mk [s] * FreeGroup.mk t := rfl

private lemma letter_inv_eq (s : α × Bool) :
    (FreeGroup.mk [s])⁻¹ = FreeGroup.mk [(s.1, !s.2)] := by
  apply FreeGroup.toWord_injective
  simp [FreeGroup.toWord_inv, FreeGroup.invRev]

private lemma toWord_tail_reduced {s : α × Bool} {t : List (α × Bool)}
    {x : FreeGroup α} (hx : x.toWord = s :: t) :
    (FreeGroup.mk t).toWord = t ∧ x = FreeGroup.mk [s] * FreeGroup.mk t := by
  have hred : FreeGroup.IsReduced (s :: t) := hx ▸ FreeGroup.isReduced_toWord
  have hred_t : FreeGroup.IsReduced t := List.IsChain.tail hred
  refine ⟨?_, ?_⟩
  · rw [FreeGroup.toWord_mk, hred_t.reduce_eq]
  · rw [← mk_cons_eq, ← hx, FreeGroup.mk_toWord]

/-- Standard `K`-basis vector `e(i, w) = Pi.single i (single w 1)` of `Fin n → K[F]`. -/
private noncomputable def stdVec (K : Type*) [Field K] {α : Type*} {n : ℕ}
    (p : Fin n × FreeGroup α) : Fin n → MonoidAlgebra K (FreeGroup α) :=
  Pi.single p.1 (MonoidAlgebra.single p.2 (1 : K))

private lemma single_smul_stdVec {n : ℕ} (g : FreeGroup α) (p : Fin n × FreeGroup α) :
    MonoidAlgebra.single g (1 : K) • stdVec K p = stdVec K (p.1, g * p.2) := by
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, stdVec]
  by_cases hj : j = p.1
  · subst hj
    simp [MonoidAlgebra.single_mul_single]
  · simp [Pi.single_eq_of_ne hj]

private lemma isReduced_append (l₁ l₂ : List (α × Bool))
    (h₁ : FreeGroup.IsReduced l₁) (h₂ : FreeGroup.IsReduced l₂)
    (hbd : ∀ a b, l₁.getLast? = some a → l₂.head? = some b → ¬ (a.1 = b.1 ∧ a.2 = !b.2)) :
    FreeGroup.IsReduced (l₁ ++ l₂) := by
  rw [FreeGroup.IsReduced, List.isChain_iff_forall_rel_of_append_cons_cons]
  rintro a b u v huv
  by_cases hlen : u.length + 1 < l₁.length
  · have ha : l₁[u.length]'(by omega) = a := by
      have := congrArg (fun l => l[u.length]?) huv
      rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
        List.getElem?_append_right (le_refl _)] at this
      simpa using this
    have hb : l₁[u.length + 1]'hlen = b := by
      have := congrArg (fun l => l[u.length + 1]?) huv
      rw [List.getElem?_append_left hlen, List.getElem?_eq_getElem hlen,
        List.getElem?_append_right (by omega)] at this
      simpa [Nat.add_sub_cancel_left] using this
    have h1' := List.isChain_iff_getElem.mp h₁ u.length hlen
    rw [ha, hb] at h1'
    exact h1'
  · by_cases hlen2 : u.length + 1 = l₁.length
    · have ha : l₁.getLast? = some a := by
        rw [List.getLast?_eq_getElem?]
        have := congrArg (fun l => l[u.length]?) huv
        rw [List.getElem?_append_left (by omega), List.getElem?_append_right (le_refl _)] at this
        simpa [show l₁.length - 1 = u.length by omega] using this
      have hb : l₂.head? = some b := by
        rw [List.head?_eq_getElem?]
        have := congrArg (fun l => l[u.length + 1]?) huv
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)] at this
        simpa [show u.length + 1 - l₁.length = 0 by omega,
          show u.length + 1 - u.length = 1 by omega] using this
      intro h1
      by_contra h2
      apply hbd a b ha hb
      refine ⟨h1, ?_⟩
      cases ha2 : a.2 <;> cases hb2 : b.2 <;> simp_all
    · have hge : l₁.length ≤ u.length := by omega
      let k := u.length - l₁.length
      have hk : k + 1 < l₂.length := by
        have := congrArg List.length huv
        simp only [List.length_append, List.length_cons] at this
        omega
      have ha : l₂[k]'(by omega) = a := by
        have := congrArg (fun l => l[u.length]?) huv
        rw [List.getElem?_append_right hge, List.getElem?_eq_getElem (by omega),
          List.getElem?_append_right (le_refl _)] at this
        simpa [k] using this
      have hb : l₂[k + 1]'hk = b := by
        have := congrArg (fun l => l[u.length + 1]?) huv
        rw [List.getElem?_append_right (by omega),
          show u.length + 1 - l₁.length = k + 1 by omega,
          List.getElem?_eq_getElem hk, List.getElem?_append_right (by omega)] at this
        simpa [Nat.add_sub_cancel_left] using this
      have h2' := List.isChain_iff_getElem.mp h₂ k hk
      rw [ha, hb] at h2'
      exact h2'

private lemma isReduced_append_cons_of_singleton {l₁ l₂ : List (α × Bool)} {e : α × Bool}
    (h₁ : FreeGroup.IsReduced l₁) (h₂ : FreeGroup.IsReduced (e :: l₂))
    (h₁e : FreeGroup.IsReduced (l₁ ++ [e])) :
    FreeGroup.IsReduced (l₁ ++ e :: l₂) := by
  apply isReduced_append l₁ (e :: l₂) h₁ h₂
  intro a b ha hb
  simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
  intro ⟨h1a, h1b⟩
  rw [FreeGroup.IsReduced, List.isChain_iff_forall_rel_of_append_cons_cons] at h₁e
  cases hgt : l₁ with
  | nil => simp [hgt] at ha
  | cons hd tl =>
    have hne' : hd :: tl ≠ [] := List.cons_ne_nil hd tl
    have hlast' := List.dropLast_append_getLast hne'
    have hga : (hd :: tl).getLast hne' = a := by
      rw [hgt, List.getLast?_eq_some_getLast hne'] at ha
      exact Option.some.inj ha
    have hsplit : l₁ ++ [e] = (hd :: tl).dropLast ++ a :: e :: [] := by
      rw [hgt, ← hga]
      conv_lhs => rw [← hlast']
      simp
    have hrel := h₁e hsplit h1a
    rw [h1b] at hrel
    cases e.2 <;> simp at hrel

end WithDecEq

private lemma vec_eq_sum_stdVec {n : ℕ} (v : Fin n → MonoidAlgebra K (FreeGroup α)) :
    ∃ s : Finset (Fin n × FreeGroup α),
      v = ∑ p ∈ s, ((v p.1).coeff p.2) • stdVec K p := by
  classical
  let s : Finset (Fin n × FreeGroup α) :=
    Finset.univ.biUnion fun i => (v i).coeff.support.image fun g => (i, g)
  refine ⟨s, ?_⟩
  ext j g
  simp only [Finset.sum_apply, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum]
  have hterm : ∀ p : Fin n × FreeGroup α,
      ((((v p.1).coeff p.2) • stdVec K p) j).coeff g =
        if p = (j, g) then (v j).coeff g else 0 := by
    intro ⟨i, h⟩
    simp only [Pi.smul_apply, stdVec]
    by_cases hi : j = i
    · subst hi
      simp only [Pi.single_eq_same, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
        MonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.mk.injEq, true_and]
      by_cases hg : h = g
      · subst hg; simp
      · simp [hg]
    · simp only [Pi.single_eq_of_ne hi, smul_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        Prod.mk.injEq]
      have : ¬ (i = j ∧ h = g) := fun h' => hi h'.1.symm
      simp [this]
  rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · by_contra hne
    apply hmem
    simp only [s, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
    exact ⟨j, g, Finsupp.mem_support_iff.mpr hne, rfl⟩

/-- Distance from a subset `B ⊆ Fin n × FreeGroup α` along a word. -/
private noncomputable def distList {α : Type*} {n : ℕ} (B : Set (Fin n × FreeGroup α))
    (i : Fin n) : List (α × Bool) → ℕ :=
  List.rec (open Classical in if (i, (1 : FreeGroup α)) ∈ B then 0 else 1)
    (fun s t ih => open Classical in if (i, FreeGroup.mk (s :: t)) ∈ B then 0 else ih + 1)

@[simp] private lemma distList_nil {α : Type*} {n : ℕ} (B : Set (Fin n × FreeGroup α)) (i : Fin n) :
    distList B i [] = open Classical in if (i, (1 : FreeGroup α)) ∈ B then 0 else 1 := rfl

@[simp] private lemma distList_cons {α : Type*} {n : ℕ} (B : Set (Fin n × FreeGroup α)) (i : Fin n)
    (s : α × Bool) (t : List (α × Bool)) :
    distList B i (s :: t) = open Classical in if (i, FreeGroup.mk (s :: t)) ∈ B then 0 else distList B i t + 1 := rfl


section LewinProof
variable [DecidableEq α] {n : ℕ}
  (T : Submodule (MonoidAlgebra K (FreeGroup α)) (Fin n → MonoidAlgebra K (FreeGroup α)))

private noncomputable abbrev lewinQ (p : Fin n × FreeGroup α) :
    (Fin n → MonoidAlgebra K (FreeGroup α)) ⧸ T := T.mkQ (stdVec K p)

private abbrev lewinB : Set (Fin n × FreeGroup α) :=
  {p | lewinQ T p ∉ Submodule.span K (lewinQ T '' {p' | basisLt p' p})}

private lemma lewinB_li : LinearIndependent K (fun b : lewinB T => lewinQ T b.1) := by
  classical
  let F := FreeGroup α
  let R := MonoidAlgebra K F
  let P := Fin n → R
  let V := P ⧸ T
  set q := lewinQ T
  set B := lewinB T
  rw [linearIndependent_iff']
  intro s c hc b₀ hb₀
  by_contra hne
  let s' := s.filter fun b => c b ≠ 0
  have hs'_ne : s'.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, hne⟩⟩
  -- Pick the maximum element of `s'` under `basisLt`
  have hex_max : ∃ m ∈ s', ∀ b ∈ s', b ≠ m → basisLt b.1 m.1 := by
    suffices ∀ u : Finset B, u.Nonempty → ∃ m ∈ u, ∀ b ∈ u, b ≠ m → basisLt b.1 m.1 from
      this s' hs'_ne
    intro u
    induction u using Finset.induction_on with
    | empty => intro hu; exact (Finset.not_nonempty_empty hu).elim
    | insert a t ha ih =>
        intro _
        by_cases ht : t.Nonempty
        · obtain ⟨m, hm, hmax⟩ := ih ht
          rcases basisLt_trich a.1 m.1 with ham | heq | hma
          · refine ⟨m, Finset.mem_insert_of_mem hm, fun b hb hbm => ?_⟩
            rcases Finset.mem_insert.mp hb with rfl | hbt
            · exact ham
            · exact hmax b hbt hbm
          · exact (ha (Subtype.ext heq ▸ hm)).elim
          · refine ⟨a, Finset.mem_insert_self a t, fun b hb hba => ?_⟩
            rcases Finset.mem_insert.mp hb with rfl | hbt
            · exact (hba rfl).elim
            · by_cases hbm : b = m
              · exact hbm ▸ hma
              · exact basisLt_trans (hmax b hbt hbm) hma
        · rw [Finset.not_nonempty_iff_eq_empty] at ht
          subst ht
          exact ⟨a, Finset.mem_singleton_self a, fun b hb hba =>
            (hba (Finset.mem_singleton.mp hb)).elim⟩
  obtain ⟨m, hm, hmax⟩ := hex_max
  have hcm : c m ≠ 0 := (Finset.mem_filter.mp hm).2
  have hsum' : ∑ b ∈ s', c b • q b.1 = 0 := by
    rw [← hc]
    refine Finset.sum_subset (Finset.filter_subset _ s) fun b hbs hbn => ?_
    have hcb : c b = 0 := by
      by_contra h0; exact hbn (Finset.mem_filter.mpr ⟨hbs, h0⟩)
    rw [hcb, zero_smul]
  rw [← Finset.add_sum_erase _ _ hm] at hsum'
  have hqm : q m.1 = ∑ b ∈ s'.erase m, (-(c m)⁻¹ * c b) • q b.1 := by
    have h1 : c m • q m.1 = -(∑ b ∈ s'.erase m, c b • q b.1) :=
      eq_neg_of_add_eq_zero_left hsum'
    calc q m.1 = (c m)⁻¹ • (c m • q m.1) := by rw [inv_smul_smul₀ hcm]
      _ = (c m)⁻¹ • -(∑ b ∈ s'.erase m, c b • q b.1) := by rw [h1]
      _ = ∑ b ∈ s'.erase m, (-(c m)⁻¹ * c b) • q b.1 := by
          rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← neg_smul, smul_smul]
  apply m.2
  change q m.1 ∈ Submodule.span K (q '' {p' | basisLt p' m.1})
  rw [hqm]
  refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hbm : b ≠ m := (Finset.mem_erase.mp hb).1
  have hbs' : b ∈ s' := (Finset.mem_erase.mp hb).2
  exact ⟨b.1, hmax b hbs' hbm, rfl⟩

private lemma lewinB_sp : ⊤ ≤ Submodule.span K (Set.range fun b : lewinB T => lewinQ T b.1) := by
  classical
  let F := FreeGroup α
  let R := MonoidAlgebra K F
  let P := Fin n → R
  let V := P ⧸ T
  set q := lewinQ T
  set B := lewinB T
  have hB_sp_pt : ∀ p : Fin n × F, q p ∈ Submodule.span K (q '' {b | b ∈ B ∧ (basisLt b p ∨ b = p)}) := by
    intro p
    refine WellFounded.induction
      (C := fun p => q p ∈ Submodule.span K (q '' {b | b ∈ B ∧ (basisLt b p ∨ b = p)}))
      basisLt_wf p fun p ih => ?_
    by_cases hp : p ∈ B
    · exact Submodule.subset_span ⟨p, ⟨hp, Or.inr rfl⟩, rfl⟩
    · have hmem : q p ∈ Submodule.span K (q '' {p' | basisLt p' p}) := not_not.mp hp
      refine Submodule.span_induction ?_ (Submodule.zero_mem _)
        (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
        (fun c _ _ ha => Submodule.smul_mem _ c ha) hmem
      rintro _ ⟨p', hp', rfl⟩
      have hp'_lt : basisLt p' p := hp'
      refine Submodule.span_mono ?_ (ih p' hp'_lt)
      rintro _ ⟨b, ⟨hbB, hbp' | rfl⟩, rfl⟩
      · exact ⟨b, ⟨hbB, Or.inl (basisLt_trans hbp' hp'_lt)⟩, rfl⟩
      · exact ⟨b, ⟨hbB, Or.inl hp'_lt⟩, rfl⟩
  intro v _
  obtain ⟨w, rfl⟩ := T.mkQ_surjective v
  obtain ⟨s, hw⟩ := vec_eq_sum_stdVec w
  rw [hw, map_sum]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [LinearMap.map_smul_of_tower]
  refine Submodule.smul_mem _ _ ?_
  refine Submodule.span_mono ?_ (hB_sp_pt p)
  rintro _ ⟨b, ⟨hbB, _⟩, rfl⟩
  exact ⟨⟨b, hbB⟩, rfl⟩

private lemma lewinB_suffix (s : α × Bool) (i : Fin n) (w : FreeGroup α)
    (hred : (FreeGroup.mk [s] * w).toWord = s :: w.toWord)
    (hmem : (i, FreeGroup.mk [s] * w) ∈ lewinB T) : (i, w) ∈ lewinB T := by
  classical
  let F := FreeGroup α
  let R := MonoidAlgebra K F
  let P := Fin n → R
  let V := P ⧸ T
  set q := lewinQ T
  set B := lewinB T
  by_contra hnot
  have hsp : q (i, w) ∈ Submodule.span K (q '' {p' | basisLt p' (i, w)}) := not_not.mp hnot
  let act : V →ₗ[K] V :=
    { toFun := fun v => MonoidAlgebra.single (FreeGroup.mk [s]) (1 : K) • v
      map_add' := fun a b => smul_add _ a b
      map_smul' := fun c v => by
        change MonoidAlgebra.single (FreeGroup.mk [s]) (1 : K) • (c • v) =
          c • (MonoidAlgebra.single (FreeGroup.mk [s]) (1 : K) • v)
        rw [smul_comm] }
  have hact_q : ∀ p : Fin n × F, act (q p) = q (p.1, FreeGroup.mk [s] * p.2) := fun p => by
    change MonoidAlgebra.single (FreeGroup.mk [s]) (1 : K) • T.mkQ (stdVec K p) =
      T.mkQ (stdVec K (p.1, FreeGroup.mk [s] * p.2))
    rw [← map_smul, single_smul_stdVec]
  have him : act (q (i, w)) ∈ Submodule.span K (q '' {p'' | basisLt p'' (i, FreeGroup.mk [s] * w)}) := by
    have h1 : act (q (i, w)) ∈ (Submodule.span K (q '' {p' | basisLt p' (i, w)})).map act :=
      Submodule.mem_map_of_mem hsp
    rw [Submodule.map_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨p', hp', rfl⟩, rfl⟩
    rw [hact_q p']
    exact ⟨(p'.1, FreeGroup.mk [s] * p'.2), basisLt_mul_letter s hp' hred, rfl⟩
  rw [hact_q (i, w)] at him
  exact hmem him

private noncomputable def lewinBasis :
    Module.Basis (lewinB T) K ((Fin n → MonoidAlgebra K (FreeGroup α)) ⧸ T) :=
  Module.Basis.mk (lewinB_li T) (lewinB_sp T)

private lemma lewinBasis_apply (b : lewinB T) : lewinBasis T b = lewinQ T b.1 :=
  Module.Basis.mk_apply (lewinB_li T) (lewinB_sp T) b

private lemma lewinBasis_sum (v : (Fin n → MonoidAlgebra K (FreeGroup α)) ⧸ T) :
    ∑ b ∈ ((lewinBasis T).repr v).support, (lewinBasis T).repr v b • lewinBasis T b = v := by
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (lewinBasis T).linearCombination_repr v

private noncomputable def lewinLiftB :
    ((Fin n → MonoidAlgebra K (FreeGroup α)) ⧸ T) →ₗ[K] (Fin n → MonoidAlgebra K (FreeGroup α)) :=
  (lewinBasis T).constr K (fun b : lewinB T => stdVec K b.1)

private lemma lewinLiftB_q (b : lewinB T) : lewinLiftB T (lewinQ T b.1) = stdVec K b.1 := by
  rw [← lewinBasis_apply T b, lewinLiftB, Module.Basis.constr_basis]

private lemma lewinMkQ_liftB (v : (Fin n → MonoidAlgebra K (FreeGroup α)) ⧸ T) :
    T.mkQ (lewinLiftB T v) = v := by
  conv_lhs => rw [← lewinBasis_sum T v]
  rw [map_sum, map_sum]
  conv_rhs => rw [← lewinBasis_sum T v]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, LinearMap.map_smul_of_tower, lewinBasis_apply T b, lewinLiftB_q T b]

private noncomputable def lewinPiB :
    (Fin n → MonoidAlgebra K (FreeGroup α)) →ₗ[K] (Fin n → MonoidAlgebra K (FreeGroup α)) :=
  (lewinLiftB T).comp (T.mkQ.restrictScalars K)

private lemma lewinSub_mem (v : Fin n → MonoidAlgebra K (FreeGroup α)) : v - lewinPiB T v ∈ T := by
  rw [← Submodule.Quotient.mk_eq_zero T]
  change T.mkQ (v - lewinLiftB T (T.mkQ v)) = 0
  rw [map_sub, lewinMkQ_liftB T, sub_self]

private lemma lewinPiB_mem (v : Fin n → MonoidAlgebra K (FreeGroup α)) (hv : v ∈ T) :
    lewinPiB T v = 0 := by
  change lewinLiftB T (T.mkQ v) = 0
  have h0 : T.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero T).mpr hv
  rw [h0, map_zero]

private lemma lewinPiB_stdVec (b : lewinB T) : lewinPiB T (stdVec K b.1) = stdVec K b.1 := by
  change lewinLiftB T (lewinQ T b.1) = stdVec K b.1
  exact lewinLiftB_q T b

private abbrev lewinRx (x : α) : Set (lewinB T) :=
  {b : lewinB T | (b.1.1, FreeGroup.of x * b.1.2) ∉ lewinB T}

private abbrev lewinLx (x : α) : Set (lewinB T) :=
  {b : lewinB T | (b.1.1, (FreeGroup.of x)⁻¹ * b.1.2) ∉ lewinB T}

private noncomputable def lewinActV (g : FreeGroup α) :
    ((Fin n → MonoidAlgebra K (FreeGroup α)) ⧸ T) →ₗ[K]
      ((Fin n → MonoidAlgebra K (FreeGroup α)) ⧸ T) :=
  { toFun := fun v => MonoidAlgebra.single g (1 : K) • v
    map_add' := fun a b => smul_add _ a b
    map_smul' := fun c v => by
      change MonoidAlgebra.single g (1 : K) • (c • v) =
        c • (MonoidAlgebra.single g (1 : K) • v)
      rw [smul_comm] }

private lemma lewinActV_q (g : FreeGroup α) (p : Fin n × FreeGroup α) :
    lewinActV T g (lewinQ T p) = lewinQ T (p.1, g * p.2) := by
  change MonoidAlgebra.single g (1 : K) • T.mkQ (stdVec K p) = T.mkQ (stdVec K (p.1, g * p.2))
  rw [← map_smul, single_smul_stdVec]

private lemma lewinActV_inv (g : FreeGroup α) (v : (Fin n → MonoidAlgebra K (FreeGroup α)) ⧸ T) :
    lewinActV T g⁻¹ (lewinActV T g v) = v := by
  change MonoidAlgebra.single g⁻¹ (1 : K) • (MonoidAlgebra.single g (1 : K) • v) = v
  rw [smul_smul, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul]
  exact one_smul (MonoidAlgebra K (FreeGroup α)) v

private lemma lewinActV_inv' (g : FreeGroup α) (v : (Fin n → MonoidAlgebra K (FreeGroup α)) ⧸ T) :
    lewinActV T g (lewinActV T g⁻¹ v) = v := by
  have h := lewinActV_inv T g⁻¹ v
  rwa [inv_inv] at h

private noncomputable def lewinPhiX (x : α) : (lewinRx T x →₀ K) ≃ₗ[K] (lewinLx T x →₀ K) := by
  classical
  let F := FreeGroup α
  let R := MonoidAlgebra K F
  let P := Fin n → R
  let V := P ⧸ T
  set q := lewinQ T
  set B := lewinB T
  set bV := lewinBasis T
  have hbV_apply : ∀ b : B, bV b = q b.1 := lewinBasis_apply T
  have hbV_sum : ∀ v : V, ∑ b ∈ (bV.repr v).support, bV.repr v b • bV b = v := lewinBasis_sum T
  set Rx := lewinRx T
  set Lx := lewinLx T
  set actV := lewinActV T
  have hactV_q : ∀ (g : F) (p : Fin n × F), actV g (q p) = q (p.1, g * p.2) := lewinActV_q T
  have hactV_inv : ∀ (g : F) (v : V), actV g⁻¹ (actV g v) = v := lewinActV_inv T
  have hactV_inv' : ∀ (g : F) (v : V), actV g (actV g⁻¹ v) = v := lewinActV_inv' T
  let ιR : (Rx x →₀ K) →ₗ[K] V := Finsupp.linearCombination K (fun b : Rx x => q b.1.1)
  let ιL : (Lx x →₀ K) →ₗ[K] V := Finsupp.linearCombination K (fun b : Lx x => q b.1.1)
  let πL : V →ₗ[K] (Lx x →₀ K) :=
    { toFun := fun v => Finsupp.subtypeDomain (· ∈ Lx x) (bV.repr v)
      map_add' := fun a b => by ext c; simp [Finsupp.subtypeDomain_apply]
      map_smul' := fun r v => by ext c; simp [Finsupp.subtypeDomain_apply] }
  let πR : V →ₗ[K] (Rx x →₀ K) :=
    { toFun := fun v => Finsupp.subtypeDomain (· ∈ Rx x) (bV.repr v)
      map_add' := fun a b => by ext c; simp [Finsupp.subtypeDomain_apply]
      map_smul' := fun r v => by ext c; simp [Finsupp.subtypeDomain_apply] }
  have hπL_q : ∀ b : B, b ∉ Lx x → πL (q b.1) = 0 := fun b hb => by
    ext c
    simp only [πL, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.subtypeDomain_apply,
      ← hbV_apply b, Module.Basis.repr_self, Finsupp.zero_apply]
    exact Finsupp.single_eq_of_ne (fun h : c.1 = b => hb (h ▸ c.2))
  have hπR_q : ∀ b : B, b ∉ Rx x → πR (q b.1) = 0 := fun b hb => by
    ext c
    simp only [πR, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.subtypeDomain_apply,
      ← hbV_apply b, Module.Basis.repr_self, Finsupp.zero_apply]
    exact Finsupp.single_eq_of_ne (fun h : c.1 = b => hb (h ▸ c.2))
  have h_split_L : ∀ v : V,
      v - ιL (πL v) ∈ Submodule.span K (Set.range fun b : {b : B // b ∉ Lx x} => q b.1.1) := by
    intro v
    have hv := hbV_sum v
    have hιL : ιL (πL v) = ∑ b ∈ (bV.repr v).support.filter (· ∈ Lx x), bV.repr v b • q b.1 := by
      rw [Finsupp.linearCombination_apply]
      change ∑ c ∈ (Finsupp.subtypeDomain (· ∈ Lx x) (bV.repr v)).support,
        bV.repr v c.1 • q c.1.1 = _
      refine Finset.sum_bij (fun c _ => c.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro c hc
        rw [Finsupp.mem_support_iff, Finsupp.subtypeDomain_apply] at hc
        exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hc, c.2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbs, hbL⟩
        exact ⟨⟨b, hbL⟩, Finsupp.mem_support_iff.mpr (by
          simpa [Finsupp.subtypeDomain_apply] using Finsupp.mem_support_iff.mp hbs), rfl⟩
    have hdiff : v - ιL (πL v) =
        ∑ b ∈ (bV.repr v).support.filter (· ∉ Lx x), bV.repr v b • q b.1 := by
      conv_lhs => rw [hιL]; arg 1; rw [← hv]
      have hpart := Finset.sum_filter_add_sum_filter_not (bV.repr v).support (· ∈ Lx x)
        (fun b => bV.repr v b • q b.1)
      have hv' : ∑ b ∈ (bV.repr v).support, bV.repr v b • bV b =
          ∑ b ∈ (bV.repr v).support, bV.repr v b • q b.1 :=
        Finset.sum_congr rfl fun b _ => by rw [hbV_apply]
      rw [hv', ← hpart]
      abel
    rw [hdiff]
    refine Submodule.sum_mem _ fun b hb => ?_
    have hbn : b ∉ Lx x := (Finset.mem_filter.mp hb).2
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b, hbn⟩, rfl⟩)
  have h_split_R : ∀ v : V,
      v - ιR (πR v) ∈ Submodule.span K (Set.range fun b : {b : B // b ∉ Rx x} => q b.1.1) := by
    intro v
    have hv := hbV_sum v
    have hιR : ιR (πR v) = ∑ b ∈ (bV.repr v).support.filter (· ∈ Rx x), bV.repr v b • q b.1 := by
      rw [Finsupp.linearCombination_apply]
      change ∑ c ∈ (Finsupp.subtypeDomain (· ∈ Rx x) (bV.repr v)).support,
        bV.repr v c.1 • q c.1.1 = _
      refine Finset.sum_bij (fun c _ => c.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro c hc
        rw [Finsupp.mem_support_iff, Finsupp.subtypeDomain_apply] at hc
        exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hc, c.2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbs, hbR⟩
        exact ⟨⟨b, hbR⟩, Finsupp.mem_support_iff.mpr (by
          simpa [Finsupp.subtypeDomain_apply] using Finsupp.mem_support_iff.mp hbs), rfl⟩
    have hdiff : v - ιR (πR v) =
        ∑ b ∈ (bV.repr v).support.filter (· ∉ Rx x), bV.repr v b • q b.1 := by
      conv_lhs => rw [hιR]; arg 1; rw [← hv]
      have hpart := Finset.sum_filter_add_sum_filter_not (bV.repr v).support (· ∈ Rx x)
        (fun b => bV.repr v b • q b.1)
      have hv' : ∑ b ∈ (bV.repr v).support, bV.repr v b • bV b =
          ∑ b ∈ (bV.repr v).support, bV.repr v b • q b.1 :=
        Finset.sum_congr rfl fun b _ => by rw [hbV_apply]
      rw [hv', ← hpart]
      abel
    rw [hdiff]
    refine Submodule.sum_mem _ fun b hb => ?_
    have hbn : b ∉ Rx x := (Finset.mem_filter.mp hb).2
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b, hbn⟩, rfl⟩)
  refine LinearEquiv.ofLinearMap
    (πL.comp ((actV (FreeGroup.of x)).comp ιR))
    (πR.comp ((actV (FreeGroup.of x)⁻¹).comp ιL)) ?_ ?_
  · apply LinearMap.ext; intro u
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have hmem := h_split_R (actV (FreeGroup.of x)⁻¹ (ιL u))
    have hker : ∀ w ∈ Submodule.span K (Set.range fun b : {b : B // b ∉ Rx x} => q b.1.1),
        πL (actV (FreeGroup.of x) w) = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
        (fun c _ _ ha => by simp [ha]) hw
      rintro _ ⟨⟨b, hbn⟩, rfl⟩
      have hb' : (b.1.1, FreeGroup.of x * b.1.2) ∈ B := not_not.mp hbn
      rw [hactV_q]
      refine hπL_q ⟨(b.1.1, FreeGroup.of x * b.1.2), hb'⟩ ?_
      change ¬ ((b.1.1, (FreeGroup.of x)⁻¹ * (FreeGroup.of x * b.1.2)) ∉ B)
      rw [not_not, inv_mul_cancel_left]
      exact b.2
    have h0 := hker _ hmem
    rw [map_sub, map_sub, hactV_inv'] at h0
    have h1 := (sub_eq_zero.mp h0).symm
    rw [h1]
    ext c
    simp only [πL, ιL, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.subtypeDomain_apply]
    refine Finsupp.induction_linear
      (motive := fun u => bV.repr (Finsupp.linearCombination K (fun b : Lx x => q b.1.1) u) c.1 = u c)
      u (by simp) (fun u₁ u₂ ih₁ ih₂ => by simp only [map_add, Finsupp.add_apply, ih₁, ih₂]) ?_
    intro b r
    simp only [Finsupp.linearCombination_single, map_smul, ← hbV_apply b.1,
      Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hbc : b = c
    · subst hbc; simp
    · have h1ne : c.1 ≠ b.1 := fun h => hbc (Subtype.ext h.symm)
      rw [Finsupp.single_eq_of_ne h1ne, Finsupp.single_eq_of_ne (Ne.symm hbc), mul_zero]
  · apply LinearMap.ext; intro u
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have hmem := h_split_L (actV (FreeGroup.of x) (ιR u))
    have hker : ∀ w ∈ Submodule.span K (Set.range fun b : {b : B // b ∉ Lx x} => q b.1.1),
        πR (actV (FreeGroup.of x)⁻¹ w) = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
        (fun c _ _ ha => by simp [ha]) hw
      rintro _ ⟨⟨b, hbn⟩, rfl⟩
      have hb' : (b.1.1, (FreeGroup.of x)⁻¹ * b.1.2) ∈ B := not_not.mp hbn
      rw [hactV_q]
      refine hπR_q ⟨(b.1.1, (FreeGroup.of x)⁻¹ * b.1.2), hb'⟩ ?_
      change ¬ ((b.1.1, FreeGroup.of x * ((FreeGroup.of x)⁻¹ * b.1.2)) ∉ B)
      rw [not_not, mul_inv_cancel_left]
      exact b.2
    have h0 := hker _ hmem
    rw [map_sub, map_sub, hactV_inv] at h0
    have h1 := (sub_eq_zero.mp h0).symm
    rw [h1]
    ext c
    simp only [πR, ιR, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.subtypeDomain_apply]
    refine Finsupp.induction_linear
      (motive := fun u => bV.repr (Finsupp.linearCombination K (fun b : Rx x => q b.1.1) u) c.1 = u c)
      u (by simp) (fun u₁ u₂ ih₁ ih₂ => by simp only [map_add, Finsupp.add_apply, ih₁, ih₂]) ?_
    intro b r
    simp only [Finsupp.linearCombination_single, map_smul, ← hbV_apply b.1,
      Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hbc : b = c
    · subst hbc; simp
    · have h1ne : c.1 ≠ b.1 := fun h => hbc (Subtype.ext h.symm)
      rw [Finsupp.single_eq_of_ne h1ne, Finsupp.single_eq_of_ne (Ne.symm hbc), mul_zero]

private lemma lewinPhiX_apply (x : α) (u : lewinRx T x →₀ K) (c : lewinLx T x) :
    lewinPhiX T x u c =
      (lewinBasis T).repr (lewinActV T (FreeGroup.of x)
        (Finsupp.linearCombination K (fun b : lewinRx T x => lewinQ T b.1.1) u)) c.1 := rfl

private abbrev lewinJ := {i : Fin n // (i, (1 : FreeGroup α)) ∉ lewinB T} ⊕ Σ x : α, lewinRx T x

private noncomputable def lewinGen : lewinJ T → T
  | Sum.inl i => ⟨stdVec K (i.1, 1) - lewinPiB T (stdVec K (i.1, 1)), lewinSub_mem T _⟩
  | Sum.inr ⟨x, b⟩ =>
      ⟨stdVec K (b.1.1.1, FreeGroup.of x * b.1.1.2) -
        lewinPiB T (stdVec K (b.1.1.1, FreeGroup.of x * b.1.1.2)), lewinSub_mem T _⟩

private noncomputable def lewinDist (p : Fin n × FreeGroup α) : ℕ :=
  distList (lewinB T) p.1 p.2.toWord

private lemma lewinDist_zero (p : Fin n × FreeGroup α) : lewinDist T p = 0 ↔ p ∈ lewinB T := by
  rcases p with ⟨i, w⟩
  dsimp only [lewinDist]
  cases hw : w.toWord with
  | nil =>
    have hw1 : w = 1 := FreeGroup.toWord_eq_nil_iff.mp hw
    subst hw1
    simp only [distList_nil]
    split_ifs <;> simp_all
  | cons s t =>
    have hmk : FreeGroup.mk (s :: t) = w := by rw [← hw, FreeGroup.mk_toWord]
    simp only [distList_cons, hmk]
    split_ifs <;> simp_all

private lemma lewinDist_cons (s : α × Bool) (i : Fin n) (w : FreeGroup α)
    (hred : (FreeGroup.mk [s] * w).toWord = s :: w.toWord) :
    lewinDist T (i, FreeGroup.mk [s] * w) =
      open Classical in if (i, FreeGroup.mk [s] * w) ∈ lewinB T then 0 else lewinDist T (i, w) + 1 := by
  classical
  set B := lewinB T; set dist := lewinDist T
  dsimp only [dist, lewinDist]
  rw [hred]
  have hmk : FreeGroup.mk (s :: w.toWord) = FreeGroup.mk [s] * w := by
    rw [← hred, FreeGroup.mk_toWord]
  rw [distList_cons, hmk]
  split_ifs <;> rfl

private lemma lewinDist_mul_letter_le (s : α × Bool) (p : Fin n × FreeGroup α) :
    lewinDist T (p.1, FreeGroup.mk [s] * p.2) ≤ lewinDist T p + 1 := by
  classical
  rcases p with ⟨i, w⟩
  dsimp only
  rcases toWord_letter_mul_cases s w with ⟨hred, _⟩ | ⟨rest, htw, hmul⟩
  · rw [lewinDist_cons T s i w hred]
    split_ifs <;> omega
  · dsimp only [lewinDist]
    rw [htw, hmul]
    rw [distList_cons]
    split_ifs with hmem
    · have hmk : FreeGroup.mk ((s.1, !s.2) :: rest) = w := by rw [← htw, FreeGroup.mk_toWord]
      have hred_w : (FreeGroup.mk [(s.1, !s.2)] * FreeGroup.mk rest).toWord =
          (s.1, !s.2) :: (FreeGroup.mk rest).toWord := by
        obtain ⟨h1, h2⟩ := toWord_tail_reduced htw
        rw [← h2, htw, h1]
      have hrest_mem : (i, FreeGroup.mk rest) ∈ lewinB T := by
        apply lewinB_suffix T (s.1, !s.2) i (FreeGroup.mk rest) hred_w
        obtain ⟨_, h2⟩ := toWord_tail_reduced htw
        rw [← h2, ← hmk]; exact hmem
      have hrest_dist : distList (lewinB T) i rest = 0 := by
        obtain ⟨h1, _⟩ := toWord_tail_reduced htw
        have := (lewinDist_zero T (i, FreeGroup.mk rest)).mpr hrest_mem
        simpa [lewinDist, h1] using this
      omega
    · omega

private lemma lewinDist_mul_le (g : FreeGroup α) (p : Fin n × FreeGroup α) :
    lewinDist T (p.1, g * p.2) ≤ g.toWord.length + lewinDist T p := by
  classical
  let F := FreeGroup α; set dist := lewinDist T
  have hdist_mul_letter_le : ∀ s p, dist (p.1, FreeGroup.mk [s] * p.2) ≤ dist p + 1 :=
    lewinDist_mul_letter_le T
  have hrec : ∀ (l : List (α × Bool)) (p : Fin n × F),
      dist (p.1, FreeGroup.mk l * p.2) ≤ l.length + dist p := by
    intro l
    induction l with
    | nil =>
        intro p
        change dist (p.1, 1 * p.2) ≤ 0 + dist p
        simp
    | cons s t ih =>
        intro p
        rw [mk_cons_eq, mul_assoc]
        have h1 := hdist_mul_letter_le s (p.1, FreeGroup.mk t * p.2)
        dsimp only at h1
        have h2 := ih p
        simp only [List.length_cons]
        omega
  simpa [FreeGroup.mk_toWord] using hrec g.toWord p

private lemma lewinDist_append (l₁ l₂ : List (α × Bool)) (i : Fin n)
    (hred : FreeGroup.IsReduced (l₁ ++ l₂)) (hnotB : (i, FreeGroup.mk l₂) ∉ lewinB T) :
    lewinDist T (i, FreeGroup.mk (l₁ ++ l₂)) = l₁.length + lewinDist T (i, FreeGroup.mk l₂) := by
  classical
  set B := lewinB T; set dist := lewinDist T
  have hdist_zero : ∀ p, dist p = 0 ↔ p ∈ B := lewinDist_zero T
  have hB_suffix := lewinB_suffix T
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    have hred_tail : FreeGroup.IsReduced (l₁ ++ l₂) := List.IsChain.tail hred
    have hnot_tail : (i, FreeGroup.mk (l₁ ++ l₂)) ∉ B := by
      have hpos : dist (i, FreeGroup.mk (l₁ ++ l₂)) ≠ 0 := by
        rw [ih hred_tail]
        have h2 : dist (i, FreeGroup.mk l₂) ≠ 0 := fun h => hnotB ((hdist_zero _).mp h)
        omega
      exact fun h => hpos ((hdist_zero _).mpr h)
    have htw_full : (FreeGroup.mk (a :: (l₁ ++ l₂))).toWord = a :: (l₁ ++ l₂) := by
      have hred' : FreeGroup.IsReduced (a :: (l₁ ++ l₂)) := hred
      rw [FreeGroup.toWord_mk, hred'.reduce_eq]
    have htw_tail : (FreeGroup.mk (l₁ ++ l₂)).toWord = l₁ ++ l₂ := by
      rw [FreeGroup.toWord_mk, hred_tail.reduce_eq]
    have hnot_full : (i, FreeGroup.mk (a :: (l₁ ++ l₂))) ∉ B := by
      intro hmem
      apply hnot_tail
      apply hB_suffix a i (FreeGroup.mk (l₁ ++ l₂))
      · rw [← mk_cons_eq, htw_full, htw_tail]
      · rw [← mk_cons_eq]; exact hmem
    have h1 : dist (i, FreeGroup.mk (a :: (l₁ ++ l₂))) =
        dist (i, FreeGroup.mk (l₁ ++ l₂)) + 1 := by
      dsimp only [dist, lewinDist]
      rw [htw_full, htw_tail, distList_cons, if_neg hnot_full]
    simp only [List.cons_append, List.length_cons]
    rw [h1, ih hred_tail]
    omega

private lemma lewinFrontier_reduced (s : α × Bool) (i : Fin n) (u : FreeGroup α)
    (huB : (i, u) ∈ lewinB T) (hnot : (i, FreeGroup.mk [s] * u) ∉ lewinB T) :
    (FreeGroup.mk [s] * u).toWord = s :: u.toWord := by
  set B := lewinB T; have hB_suffix := lewinB_suffix T
  rcases toWord_letter_mul_cases s u with ⟨hred, _⟩ | ⟨rest, htw, hmul⟩
  · exact hred
  · exfalso
    apply hnot
    obtain ⟨hrest_tw, hu_eq⟩ := toWord_tail_reduced htw
    have hmk : FreeGroup.mk [s] * u = FreeGroup.mk rest := by
      apply FreeGroup.toWord_injective; rw [hmul, hrest_tw]
    rw [hmk]
    apply hB_suffix (s.1, !s.2) i (FreeGroup.mk rest)
    · rw [← hu_eq, htw, hrest_tw]
    · rw [← hu_eq]; exact huB

private lemma lewinGen_span :
    ⊤ ≤ Submodule.span (MonoidAlgebra K (FreeGroup α)) (Set.range (lewinGen T)) := by
  classical
  let F := FreeGroup α
  let R := MonoidAlgebra K F
  let P := Fin n → R
  let V := P ⧸ T
  set q := lewinQ T
  set B := lewinB T
  set bV := lewinBasis T
  have hbV_apply : ∀ b : B, bV b = q b.1 := lewinBasis_apply T
  have hbV_sum : ∀ v : V, ∑ b ∈ (bV.repr v).support, bV.repr v b • bV b = v := lewinBasis_sum T
  set liftB := lewinLiftB T
  have hliftB_q : ∀ b : B, liftB (q b.1) = stdVec K b.1 := lewinLiftB_q T
  set πB := lewinPiB T
  have hπB_mem_T : ∀ v : P, v ∈ T → πB v = 0 := lewinPiB_mem T
  have hπB_stdVec_of_mem : ∀ b : B, πB (stdVec K b.1) = stdVec K b.1 := lewinPiB_stdVec T
  set Rx := lewinRx T
  set Lx := lewinLx T
  set actV := lewinActV T
  have hactV_q : ∀ (g : F) (p : Fin n × F), actV g (q p) = q (p.1, g * p.2) := lewinActV_q T
  set φx := lewinPhiX T
  set J := lewinJ T
  set gen := lewinGen T
  set dist := lewinDist T
  have hdist_zero : ∀ p, dist p = 0 ↔ p ∈ B := lewinDist_zero T
  have hdist_mul_letter_le : ∀ s p, dist (p.1, FreeGroup.mk [s] * p.2) ≤ dist p + 1 :=
    lewinDist_mul_letter_le T
  let spanY : Submodule R P := Submodule.span R (Set.range fun j : J => (gen j : P))
  have hspanY_le : spanY ≤ T := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (gen j).2
  have hπB_in_spanB : ∀ v : P, πB v ∈ Submodule.span K (Set.range fun b : B => stdVec K b.1) := by
    intro v
    change liftB (T.mkQ v) ∈ _
    rw [← hbV_sum (T.mkQ v), map_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [map_smul, hbV_apply b, hliftB_q b]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  have h_decomp_std : ∀ p : Fin n × F,
      ∃ t ∈ spanY, stdVec K p - t ∈ Submodule.span K (Set.range fun b : B => stdVec K b.1) := by
    intro p
    suffices ∀ d : ℕ, ∀ p : Fin n × F, dist p = d →
        ∃ t ∈ spanY, stdVec K p - t ∈ Submodule.span K (Set.range fun b : B => stdVec K b.1) from
      this (dist p) p rfl
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro ⟨i, w⟩ hdist
      by_cases hd0 : d = 0
      · subst hd0
        have hpB : (i, w) ∈ B := (hdist_zero (i, w)).mp hdist
        exact ⟨0, Submodule.zero_mem _, by
          rw [sub_zero]; exact Submodule.subset_span ⟨⟨(i, w), hpB⟩, rfl⟩⟩
      · have hnotB : (i, w) ∉ B := fun h => by have := (hdist_zero (i, w)).mpr h; omega
        cases hw : w.toWord with
        | nil =>
          have hw1 : w = 1 := FreeGroup.toWord_eq_nil_iff.mp hw
          subst hw1
          have hmem : (gen (Sum.inl ⟨i, hnotB⟩) : P) ∈ spanY :=
            Submodule.subset_span ⟨Sum.inl ⟨i, hnotB⟩, rfl⟩
          refine ⟨gen (Sum.inl ⟨i, hnotB⟩), hmem, ?_⟩
          change stdVec K (i, 1) - (stdVec K (i, 1) - πB (stdVec K (i, 1))) ∈ _
          rw [sub_sub_cancel]
          exact hπB_in_spanB _
        | cons s rest =>
          obtain ⟨hrest_tw, hw_eq⟩ := toWord_tail_reduced hw
          have hdist_rest : dist (i, FreeGroup.mk rest) = d - 1 := by
            dsimp only [dist, lewinDist] at hdist ⊢
            rw [hw] at hdist
            rw [distList_cons] at hdist
            have hmk : FreeGroup.mk (s :: rest) = w := by rw [← hw, FreeGroup.mk_toWord]
            rw [hmk, if_neg hnotB] at hdist
            rw [hrest_tw]
            omega
          by_cases hd1 : d = 1
          · subst hd1
            have hrestB : (i, FreeGroup.mk rest) ∈ B := (hdist_zero _).mp hdist_rest
            cases hs : s.2 with
            | true =>
              have hs_of : FreeGroup.mk [s] = FreeGroup.of s.1 := by
                cases s; simp only at hs; subst hs; rfl
              rw [hs_of] at hw_eq
              have hmemR : ⟨(i, FreeGroup.mk rest), hrestB⟩ ∈ Rx s.1 := by
                simp only [Rx, Set.mem_setOf_eq, ← hw_eq]; exact hnotB
              let j : J := Sum.inr ⟨s.1, ⟨⟨(i, FreeGroup.mk rest), hrestB⟩, hmemR⟩⟩
              refine ⟨gen j, Submodule.subset_span ⟨j, rfl⟩, ?_⟩
              change stdVec K (i, w) - (stdVec K (i, FreeGroup.of s.1 * FreeGroup.mk rest) -
                πB (stdVec K (i, FreeGroup.of s.1 * FreeGroup.mk rest))) ∈ _
              rw [← hw_eq, sub_sub_cancel]
              exact hπB_in_spanB _
            | false =>
              have hs_inv : FreeGroup.mk [s] = (FreeGroup.of s.1)⁻¹ := by
                cases s with | mk x b =>
                simp only at hs; subst hs
                rw [show (FreeGroup.of x)⁻¹ = (FreeGroup.mk [(x, true)])⁻¹ from rfl, letter_inv_eq]
                rfl
              rw [hs_inv] at hw_eq
              have hmemL : ⟨(i, FreeGroup.mk rest), hrestB⟩ ∈ Lx s.1 := by
                simp only [Lx, Set.mem_setOf_eq, ← hw_eq]; exact hnotB
              let u : Rx s.1 →₀ K :=
                (φx s.1).symm (Finsupp.single ⟨⟨(i, FreeGroup.mk rest), hrestB⟩, hmemL⟩ 1)
              let t0 : P := ∑ b ∈ u.support, u b • (gen (Sum.inr ⟨s.1, b⟩) : P)
              have ht0_mem : t0 ∈ spanY := by
                refine Submodule.sum_mem _ fun b _ => ?_
                have h1 : (MonoidAlgebra.single (1 : F) (u b)) •
                    (gen (Sum.inr ⟨s.1, b⟩) : P) ∈ spanY :=
                  Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr ⟨s.1, b⟩, rfl⟩)
                convert h1 using 1
                have hs1 : MonoidAlgebra.single (1 : F) (u b) = u b • (1 : R) := by
                  change MonoidAlgebra.single (1 : F) (u b) = u b • MonoidAlgebra.single (1 : F) (1 : K)
                  rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
                rw [hs1, smul_assoc, one_smul]
              let t : P := -(MonoidAlgebra.single (FreeGroup.of s.1)⁻¹ (1 : K) • t0)
              have ht_mem : t ∈ spanY := Submodule.neg_mem _ (Submodule.smul_mem _ _ ht0_mem)
              refine ⟨t, ht_mem, ?_⟩
              have hφu : φx s.1 u =
                  Finsupp.single ⟨⟨(i, FreeGroup.mk rest), hrestB⟩, hmemL⟩ 1 :=
                (φx s.1).apply_symm_apply _
              let vV : V := ∑ b ∈ u.support, u b • actV (FreeGroup.of s.1) (q b.1.1)
              have ht0_eq : t0 = (∑ b ∈ u.support,
                  u b • stdVec K (b.1.1.1, FreeGroup.of s.1 * b.1.1.2)) - liftB vV := by
                simp only [t0, gen, lewinGen, smul_sub, Finset.sum_sub_distrib, vV, map_sum, map_smul]
                congr 1
                refine Finset.sum_congr rfl fun b _ => ?_
                congr 1
                change liftB (q (b.1.1.1, FreeGroup.of s.1 * b.1.1.2)) = _
                rw [← hactV_q]
              have hrepr_vV : ∀ c : Lx s.1,
                  bV.repr vV c.1 =
                    if c = ⟨⟨(i, FreeGroup.mk rest), hrestB⟩, hmemL⟩ then 1 else 0 := by
                intro c
                have hc := congrArg (fun f => f c) hφu
                have hlhs : (φx s.1 u) c = bV.repr vV c.1 := by
                  change bV.repr (actV (FreeGroup.of s.1)
                    (Finsupp.linearCombination K (fun b : Rx s.1 => q b.1.1) u)) c.1 =
                    bV.repr vV c.1
                  congr 1
                  simp only [vV, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
                rw [← hlhs, hc, Finsupp.single_apply]
                by_cases hceq : c = ⟨⟨(i, FreeGroup.mk rest), hrestB⟩, hmemL⟩
                · subst hceq; rfl
                · rw [if_neg (Ne.symm hceq), if_neg hceq]
              have hlift_vV : liftB vV - stdVec K (i, FreeGroup.mk rest) ∈
                  Submodule.span K (Set.range fun b : {b : B // b ∉ Lx s.1} => stdVec K b.1.1) := by
                have hv := hbV_sum vV
                have hlift_eq : liftB vV =
                    ∑ b ∈ (bV.repr vV).support, bV.repr vV b • stdVec K b.1 := by
                  conv_lhs => rw [← hv]
                  rw [map_sum]
                  refine Finset.sum_congr rfl fun b _ => ?_
                  rw [map_smul, hbV_apply b, hliftB_q b]
                rw [hlift_eq]
                have hpart := Finset.sum_filter_add_sum_filter_not (bV.repr vV).support (· ∈ Lx s.1)
                  (fun b => bV.repr vV b • stdVec K b.1)
                rw [← hpart]
                have hLsum : ∑ b ∈ (bV.repr vV).support.filter (· ∈ Lx s.1),
                    bV.repr vV b • stdVec K b.1 = stdVec K (i, FreeGroup.mk rest) := by
                  have hmem_supp : ⟨(i, FreeGroup.mk rest), hrestB⟩ ∈
                      (bV.repr vV).support.filter (· ∈ Lx s.1) := by
                    rw [Finset.mem_filter, Finsupp.mem_support_iff]
                    have h1 := hrepr_vV ⟨⟨(i, FreeGroup.mk rest), hrestB⟩, hmemL⟩
                    simp only [ite_true] at h1
                    exact ⟨by rw [h1]; exact one_ne_zero, hmemL⟩
                  rw [Finset.sum_eq_single ⟨(i, FreeGroup.mk rest), hrestB⟩]
                  · have h1 := hrepr_vV ⟨⟨(i, FreeGroup.mk rest), hrestB⟩, hmemL⟩
                    simp only [ite_true] at h1
                    rw [h1, one_smul]
                  · intro b hb hne
                    have hbL : b ∈ Lx s.1 := (Finset.mem_filter.mp hb).2
                    have h0 := hrepr_vV ⟨b, hbL⟩
                    have hne' : (⟨b, hbL⟩ : Lx s.1) ≠ ⟨⟨(i, FreeGroup.mk rest), hrestB⟩, hmemL⟩ :=
                      fun h => hne (congrArg Subtype.val h)
                    rw [if_neg hne'] at h0
                    rw [h0, zero_smul]
                  · intro hnot; exact (hnot hmem_supp).elim
                rw [hLsum, add_sub_cancel_left]
                refine Submodule.sum_mem _ fun b hb => ?_
                have hbn : b ∉ Lx s.1 := (Finset.mem_filter.mp hb).2
                exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b, hbn⟩, rfl⟩)
              have hgoal_eq : stdVec K (i, w) - t =
                  (∑ b ∈ u.support, u b • stdVec K b.1.1) -
                  MonoidAlgebra.single (FreeGroup.of s.1)⁻¹ (1 : K) •
                    (liftB vV - stdVec K (i, FreeGroup.mk rest)) := by
                simp only [t, sub_neg_eq_add, ht0_eq, smul_sub, Finset.smul_sum]
                have hcancel_sum :
                    ∑ b ∈ u.support, MonoidAlgebra.single (FreeGroup.of s.1)⁻¹ (1 : K) •
                      (u b • stdVec K (b.1.1.1, FreeGroup.of s.1 * b.1.1.2)) =
                    ∑ b ∈ u.support, u b • stdVec K b.1.1 := by
                  refine Finset.sum_congr rfl fun b _ => ?_
                  rw [smul_comm, single_smul_stdVec, inv_mul_cancel_left]
                rw [hcancel_sum, single_smul_stdVec, ← hw_eq]
                abel
              rw [hgoal_eq]
              refine Submodule.sub_mem _ ?_ ?_
              · exact Submodule.sum_mem _ fun b _ =>
                  Submodule.smul_mem _ _ (Submodule.subset_span ⟨b.1, rfl⟩)
              · refine Submodule.span_induction ?_ (by simp)
                  (fun _ _ _ _ ha hb => by rw [smul_add]; exact Submodule.add_mem _ ha hb)
                  (fun c _ _ ha => by rw [smul_comm]; exact Submodule.smul_mem _ c ha) hlift_vV
                rintro _ ⟨⟨b, hbn⟩, rfl⟩
                rw [single_smul_stdVec]
                have hb' : (b.1.1, (FreeGroup.of s.1)⁻¹ * b.1.2) ∈ B := not_not.mp hbn
                exact Submodule.subset_span ⟨⟨_, hb'⟩, rfl⟩
          · -- `d ≥ 2`: peel off first letter `s`, apply IH to `d - 1 < d` and to `dist ≤ 1 < d`!
            obtain ⟨t', ht', hrem'⟩ := ih (d - 1) (by omega) (i, FreeGroup.mk rest) hdist_rest
            -- Every `x ∈ span_K B` satisfies `mk [s] • x ∈ spanY + span_K B`
            have hmul_spanB : ∀ x ∈ Submodule.span K (Set.range fun b : B => stdVec K b.1),
                ∃ tx ∈ spanY, MonoidAlgebra.single (FreeGroup.mk [s]) (1 : K) • x - tx ∈
                  Submodule.span K (Set.range fun b : B => stdVec K b.1) := by
              intro x hx
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
              · rintro _ ⟨b, rfl⟩
                rw [single_smul_stdVec]
                have hdb : dist (b.1.1, FreeGroup.mk [s] * b.1.2) ≤ 1 := by
                  have h1 := hdist_mul_letter_le s b.1
                  have h0 : dist b.1 = 0 := (hdist_zero b.1).mpr b.2
                  omega
                exact ih (dist (b.1.1, FreeGroup.mk [s] * b.1.2)) (by omega) _ rfl
              · exact ⟨0, Submodule.zero_mem _, by simp⟩
              · rintro x₁ x₂ _ _ ⟨t₁, ht₁, hr₁⟩ ⟨t₂, ht₂, hr₂⟩
                refine ⟨t₁ + t₂, Submodule.add_mem _ ht₁ ht₂, ?_⟩
                rw [smul_add, show _ - (t₁ + t₂) =
                  (MonoidAlgebra.single (FreeGroup.mk [s]) (1 : K) • x₁ - t₁) +
                  (MonoidAlgebra.single (FreeGroup.mk [s]) (1 : K) • x₂ - t₂) by abel]
                exact Submodule.add_mem _ hr₁ hr₂
              · rintro c x₁ _ ⟨t₁, ht₁, hr₁⟩
                have hct₁ : c • t₁ ∈ spanY := by
                  have h1 : MonoidAlgebra.single (1 : F) c • t₁ ∈ spanY :=
                    Submodule.smul_mem _ _ ht₁
                  convert h1 using 1
                  have hs1 : MonoidAlgebra.single (1 : F) c = c • (1 : R) := by
                    change MonoidAlgebra.single (1 : F) c = c • MonoidAlgebra.single (1 : F) (1 : K)
                    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
                  rw [hs1, smul_assoc, one_smul]
                refine ⟨c • t₁, hct₁, ?_⟩
                rw [smul_comm, ← smul_sub]
                exact Submodule.smul_mem _ c hr₁
            obtain ⟨t'', ht'', hrem''⟩ := hmul_spanB _ hrem'
            refine ⟨MonoidAlgebra.single (FreeGroup.mk [s]) (1 : K) • t' + t'',
              Submodule.add_mem _ (Submodule.smul_mem _ _ ht') ht'', ?_⟩
            have heq : stdVec K (i, w) -
                (MonoidAlgebra.single (FreeGroup.mk [s]) (1 : K) • t' + t'') =
                MonoidAlgebra.single (FreeGroup.mk [s]) (1 : K) •
                  (stdVec K (i, FreeGroup.mk rest) - t') - t'' := by
              rw [smul_sub, single_smul_stdVec, ← hw_eq]
              abel
            rw [heq]
            exact hrem''
  intro ⟨t, ht⟩ _
  obtain ⟨s, ht_eq⟩ := vec_eq_sum_stdVec t
  -- Every `stdVec p` decomposes as `spanY + span_K B`, so `t = y + z` with `y ∈ spanY`, `z ∈ span_K B`
  have hex_decomp : ∀ v : P, ∃ y ∈ spanY,
      v - y ∈ Submodule.span K (Set.range fun b : B => stdVec K b.1) := by
    intro v
    obtain ⟨sv, hv⟩ := vec_eq_sum_stdVec v
    rw [hv]
    clear hv
    induction sv using Finset.induction_on with
    | empty => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | insert p sv hp ih =>
        rw [Finset.sum_insert hp]
        obtain ⟨y₁, hy₁, hr₁⟩ := h_decomp_std p
        obtain ⟨y₂, hy₂, hr₂⟩ := ih
        have hcy₁ : ((v p.1).coeff p.2) • y₁ ∈ spanY := by
          have h1 : MonoidAlgebra.single (1 : F) ((v p.1).coeff p.2) • y₁ ∈ spanY :=
            Submodule.smul_mem _ _ hy₁
          convert h1 using 1
          have hs1 : MonoidAlgebra.single (1 : F) ((v p.1).coeff p.2) = ((v p.1).coeff p.2) • (1 : R) := by
            change MonoidAlgebra.single (1 : F) ((v p.1).coeff p.2) =
              ((v p.1).coeff p.2) • MonoidAlgebra.single (1 : F) (1 : K)
            rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hs1, smul_assoc, one_smul]
        refine ⟨((v p.1).coeff p.2) • y₁ + y₂, Submodule.add_mem _ hcy₁ hy₂, ?_⟩
        have heq : ((v p.1).coeff p.2) • stdVec K p + ∑ x ∈ sv, ((v x.1).coeff x.2) • stdVec K x -
            (((v p.1).coeff p.2) • y₁ + y₂) =
            ((v p.1).coeff p.2) • (stdVec K p - y₁) +
            ((∑ x ∈ sv, ((v x.1).coeff x.2) • stdVec K x) - y₂) := by
          rw [smul_sub]; abel
        rw [heq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hr₁) hr₂
  obtain ⟨y, hy, hz⟩ := hex_decomp t
  have hty_T : t - y ∈ T := Submodule.sub_mem _ ht (hspanY_le hy)
  -- `t - y ∈ T ∩ span_K B`, hence `t - y = 0`!
  have hty_zero : t - y = 0 := by
    have hπ0 : πB (t - y) = 0 := hπB_mem_T _ hty_T
    have hπ_id : ∀ z ∈ Submodule.span K (Set.range fun b : B => stdVec K b.1), πB z = z := by
      intro z hzb
      refine Submodule.span_induction ?_ (map_zero _)
        (fun _ _ _ _ ha hb => by rw [map_add, ha, hb])
        (fun c _ _ ha => by rw [map_smul, ha]) hzb
      rintro _ ⟨b, rfl⟩
      exact hπB_stdVec_of_mem b
    rw [← hπ_id _ hz, hπ0]
  have ht_eq_y : t = y := sub_eq_zero.mp hty_zero
  -- Lift `y ∈ spanY` to `⟨t, ht⟩ ∈ span R (range gen)`
  have hmap_span : (Submodule.span R (Set.range gen)).map T.subtype = spanY := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hmem_map : t ∈ (Submodule.span R (Set.range gen)).map T.subtype := by
    rw [hmap_span, ht_eq_y]; exact hy
  rcases Submodule.mem_map.mp hmem_map with ⟨⟨t', ht'⟩, hsp', hval⟩
  have hsub : (⟨t', ht'⟩ : T) = ⟨t, ht⟩ := Subtype.ext hval
  exact hsub ▸ hsp'

private def lewinTopDist (g : FreeGroup α) : lewinJ T → ℕ
  | Sum.inl _ => g.toWord.length + 1
  | Sum.inr ⟨x, _⟩ =>
      if g.toWord.getLast? = some (x, false) then g.toWord.length else g.toWord.length + 1

private lemma lewinCoeff_stdVec (q p : Fin n × FreeGroup α) :
    (stdVec K q p.1).coeff p.2 = open Classical in if q = p then 1 else 0 := by
  classical
  rcases q with ⟨i₁, w₁⟩; rcases p with ⟨i₂, w₂⟩
  simp only [stdVec]
  by_cases hi : i₂ = i₁
  · rw [hi, Pi.single_eq_same, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hw : w₁ = w₂
    · subst hi hw; simp
    · have hne : (i₁, w₁) ≠ (i₁, w₂) := fun h => hw (congrArg Prod.snd h)
      simp [hw, hne]
  · have hne : (i₁, w₁) ≠ (i₂, w₂) := fun h => hi (congrArg Prod.fst h).symm
    simp [Pi.single_eq_of_ne hi, hne]

private lemma lewinCoeff_liftB_mul (g : FreeGroup α)
    (v : (Fin n → MonoidAlgebra K (FreeGroup α)) ⧸ T) (p : Fin n × FreeGroup α)
    (hlt : g.toWord.length < lewinDist T p) :
    ((MonoidAlgebra.single g (1 : K) • lewinLiftB T v) p.1).coeff p.2 = 0 := by
  classical
  set B := lewinB T; set bV := lewinBasis T; set liftB := lewinLiftB T; set dist := lewinDist T
  have hbV_apply : ∀ b : B, bV b = lewinQ T b.1 := lewinBasis_apply T
  have hbV_sum : ∀ v, ∑ b ∈ (bV.repr v).support, bV.repr v b • bV b = v := lewinBasis_sum T
  have hliftB_q : ∀ b : B, liftB (lewinQ T b.1) = stdVec K b.1 := lewinLiftB_q T
  have hdist_zero : ∀ p, dist p = 0 ↔ p ∈ B := lewinDist_zero T
  have hdist_mul_le : ∀ g p, dist (p.1, g * p.2) ≤ g.toWord.length + dist p := lewinDist_mul_le T
  have hv := hbV_sum v
  conv_lhs => rw [← hv]
  rw [map_sum, Finset.smul_sum, Finset.sum_apply, MonoidAlgebra.coeff_sum,
    Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [map_smul, hbV_apply b, hliftB_q b, smul_comm, single_smul_stdVec, Pi.smul_apply,
    MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hne : (b.1.1, g * b.1.2) ≠ p := by
    intro heq
    have hle := hdist_mul_le g b.1
    have h0 : dist b.1 = 0 := (hdist_zero b.1).mpr b.2
    rw [heq] at hle
    omega
  have hstd0 : (stdVec K (b.1.1, g * b.1.2) p.1).coeff p.2 = 0 := by
    simp only [stdVec]
    by_cases hi : p.1 = b.1.1
    · rw [hi, Pi.single_eq_same, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      have hw : g * b.1.2 ≠ p.2 := fun h => hne (Prod.ext hi.symm h)
      simp [hw]
    · simp [Pi.single_eq_of_ne hi]
  rw [hstd0, mul_zero]

private lemma lewinFactA (i : {i : Fin n // (i, (1 : FreeGroup α)) ∉ lewinB T})
    (g : FreeGroup α) (p : Fin n × FreeGroup α)
    (hle : lewinTopDist T g (Sum.inl i) ≤ lewinDist T p) :
    ((MonoidAlgebra.single g (1 : K) • (lewinGen T (Sum.inl i) : Fin n → MonoidAlgebra K (FreeGroup α))) p.1).coeff p.2 =
      open Classical in if p = (i.1, g) then 1 else 0 := by
  classical
  let P := Fin n → MonoidAlgebra K (FreeGroup α); set liftB := lewinLiftB T
  set topDist := lewinTopDist T; have hcoeff_liftB_mul := lewinCoeff_liftB_mul T
  have hcoeff_stdVec := lewinCoeff_stdVec (K := K) (α := α) (n := n)
  change ((MonoidAlgebra.single g (1 : K) • ((stdVec K (i.1, 1) -
    liftB (T.mkQ (stdVec K (i.1, 1)))) : P)) p.1).coeff p.2 = _
  rw [smul_sub, single_smul_stdVec, mul_one, Pi.sub_apply, MonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, hcoeff_liftB_mul g _ p (by dsimp only [topDist, lewinTopDist] at hle; omega),
    sub_zero, hcoeff_stdVec]
  by_cases h : p = (i.1, g)
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma lewinFactB (x : α) (b : lewinRx T x) (g : FreeGroup α) (p : Fin n × FreeGroup α)
    (hlast : g.toWord.getLast? ≠ some (x, false))
    (hle : lewinTopDist T g (Sum.inr ⟨x, b⟩) ≤ lewinDist T p) :
    ((MonoidAlgebra.single g (1 : K) • (lewinGen T (Sum.inr ⟨x, b⟩) : Fin n → MonoidAlgebra K (FreeGroup α))) p.1).coeff p.2 =
      open Classical in if p = (b.1.1.1, g * (FreeGroup.of x * b.1.1.2)) then 1 else 0 := by
  classical
  let P := Fin n → MonoidAlgebra K (FreeGroup α); set liftB := lewinLiftB T
  set topDist := lewinTopDist T; have hcoeff_liftB_mul := lewinCoeff_liftB_mul T
  have hcoeff_stdVec := lewinCoeff_stdVec (K := K) (α := α) (n := n)
  have htd : topDist g (Sum.inr ⟨x, b⟩) = g.toWord.length + 1 := by
    dsimp only [topDist, lewinTopDist]; rw [if_neg hlast]
  change ((MonoidAlgebra.single g (1 : K) • ((stdVec K (b.1.1.1, FreeGroup.of x * b.1.1.2) -
    liftB (T.mkQ (stdVec K (b.1.1.1, FreeGroup.of x * b.1.1.2)))) : P)) p.1).coeff p.2 = _
  rw [smul_sub, single_smul_stdVec, Pi.sub_apply, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    hcoeff_liftB_mul g _ p (by omega), sub_zero, hcoeff_stdVec]
  by_cases h : p = (b.1.1.1, g * (FreeGroup.of x * b.1.1.2))
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma lewinFactC (x : α) (b : lewinRx T x) (g : FreeGroup α) (p : Fin n × FreeGroup α)
    (hlast : g.toWord.getLast? = some (x, false))
    (hle : lewinTopDist T g (Sum.inr ⟨x, b⟩) ≤ lewinDist T p) :
    ((MonoidAlgebra.single g (1 : K) • (lewinGen T (Sum.inr ⟨x, b⟩) : Fin n → MonoidAlgebra K (FreeGroup α))) p.1).coeff p.2 =
      open Classical in if hmem : (p.1, g⁻¹ * p.2) ∈ lewinB T then
        if (⟨(p.1, g⁻¹ * p.2), hmem⟩ : lewinB T) ∈ lewinLx T x then
          -((lewinBasis T).repr (lewinActV T (FreeGroup.of x) (lewinQ T b.1.1)) ⟨(p.1, g⁻¹ * p.2), hmem⟩)
        else 0
      else 0 := by
  classical
  let F := FreeGroup α; let R := MonoidAlgebra K F; let P := Fin n → R; let V := P ⧸ T
  set q := lewinQ T; set B := lewinB T; set bV := lewinBasis T; set liftB := lewinLiftB T
  set Lx := lewinLx T; set actV := lewinActV T; set gen := lewinGen T; set dist := lewinDist T
  set topDist := lewinTopDist T
  have hbV_apply : ∀ b : B, bV b = q b.1 := lewinBasis_apply T
  have hbV_sum : ∀ v : V, ∑ b ∈ (bV.repr v).support, bV.repr v b • bV b = v := lewinBasis_sum T
  have hliftB_q : ∀ b : B, liftB (q b.1) = stdVec K b.1 := lewinLiftB_q T
  have hactV_q : ∀ (g : F) (p : Fin n × F), actV g (q p) = q (p.1, g * p.2) := lewinActV_q T
  have hdist_zero : ∀ p, dist p = 0 ↔ p ∈ B := lewinDist_zero T
  have hdist_mul_le : ∀ g p, dist (p.1, g * p.2) ≤ g.toWord.length + dist p := lewinDist_mul_le T
  have hcoeff_stdVec := lewinCoeff_stdVec (K := K) (α := α) (n := n)
  have htd : topDist g (Sum.inr ⟨x, b⟩) = g.toWord.length := by
    dsimp only [topDist, lewinTopDist]; rw [if_pos hlast]
  -- Write `g = g' * (of x)⁻¹` with `g'.toWord.length + 1 = g.toWord.length`
  let g' : F := g * FreeGroup.of x
  have hg_eq : g = g' * (FreeGroup.of x)⁻¹ := by
    dsimp only [g']; rw [mul_inv_cancel_right]
  have hg'_len : g'.toWord.length + 1 = g.toWord.length := by
    have h1 : g'.toWord = g.toWord.dropLast := by
      dsimp only [g']
      rw [show FreeGroup.of x = FreeGroup.mk [(x, true)] from rfl,
        FreeGroup.toWord_mul_mk_eq, Bool.not_true, if_pos hlast]
    rw [h1, List.length_dropLast]
    cases hw : g.toWord with
    | nil => simp [hw] at hlast
    | cons _ _ => simp
  have hgen_eq : MonoidAlgebra.single g (1 : K) • (gen (Sum.inr ⟨x, b⟩) : P) =
      stdVec K (b.1.1.1, g' * b.1.1.2) -
      MonoidAlgebra.single g' (1 : K) •
        (MonoidAlgebra.single (FreeGroup.of x)⁻¹ (1 : K) •
          liftB (actV (FreeGroup.of x) (q b.1.1))) := by
    change MonoidAlgebra.single g (1 : K) • (stdVec K (b.1.1.1, FreeGroup.of x * b.1.1.2) -
      liftB (q (b.1.1.1, FreeGroup.of x * b.1.1.2))) = _
    rw [smul_sub, single_smul_stdVec, ← hactV_q, hg_eq, mul_assoc, inv_mul_cancel_left]
    congr 1
    rw [smul_smul, MonoidAlgebra.single_mul_single, one_mul]
  rw [hgen_eq, Pi.sub_apply, MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  have hfirst0 : (stdVec K (b.1.1.1, g' * b.1.1.2) p.1).coeff p.2 = 0 := by
    rw [hcoeff_stdVec]
    refine if_neg fun heq => ?_
    have h1 := hdist_mul_le g' b.1.1
    have h0 : dist b.1.1 = 0 := (hdist_zero b.1.1).mpr b.1.2
    rw [heq] at h1
    omega
  rw [hfirst0, zero_sub]
  -- Expand `liftB (actV (of x) (q b))` over `b' ∈ B`
  let v0 := actV (FreeGroup.of x) (q b.1.1)
  have hv0 := hbV_sum v0
  have hexpand : MonoidAlgebra.single g' (1 : K) •
      (MonoidAlgebra.single (FreeGroup.of x)⁻¹ (1 : K) • liftB v0) =
      ∑ b' ∈ (bV.repr v0).support, bV.repr v0 b' • stdVec K (b'.1.1, g * b'.1.2) := by
    conv_lhs => rw [← hv0]
    rw [map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [map_smul, hbV_apply b', hliftB_q b',
      smul_comm (MonoidAlgebra.single (FreeGroup.of x)⁻¹ (1 : K)),
      smul_comm (MonoidAlgebra.single g' (1 : K)),
      single_smul_stdVec, single_smul_stdVec, ← mul_assoc, ← hg_eq]
  rw [hexpand, Finset.sum_apply, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
    Finset.sum_apply]
  -- Each term `b'` vanishes unless `b'.1 = (p.1, g⁻¹ * p.2)` AND `b' ∈ Lx x`!
  have hterm : ∀ b' : B, ((bV.repr v0 b' • stdVec K (b'.1.1, g * b'.1.2)) p.1).coeff p.2 =
      if b'.1 = (p.1, g⁻¹ * p.2) ∧ b' ∈ Lx x then bV.repr v0 b' else 0 := by
    intro b'
    simp only [Pi.smul_apply, MonoidAlgebra.coeff_smul, Finsupp.coe_smul, smul_eq_mul,
      hcoeff_stdVec]
    by_cases heq : (b'.1.1, g * b'.1.2) = p
    · have hb'eq : b'.1 = (p.1, g⁻¹ * p.2) := by
        cases heq; ext <;> simp
      by_cases hL : b' ∈ Lx x
      · simp [heq, hb'eq, hL]
      · -- If `b' ∉ Lx x`, then `(b'.1.1, (of x)⁻¹ * b'.1.2) ∈ B`, so `dist p ≤ g'.toWord.length`, contradiction!
        exfalso
        have hb'B : (b'.1.1, (FreeGroup.of x)⁻¹ * b'.1.2) ∈ B := not_not.mp hL
        have h1 := hdist_mul_le g' (b'.1.1, (FreeGroup.of x)⁻¹ * b'.1.2)
        have h0 : dist (b'.1.1, (FreeGroup.of x)⁻¹ * b'.1.2) = 0 := (hdist_zero _).mpr hb'B
        have hmul_eq : g' * ((FreeGroup.of x)⁻¹ * b'.1.2) = g * b'.1.2 := by
          rw [← mul_assoc, ← hg_eq]
        rw [hmul_eq, heq] at h1
        omega
    · have hb'ne : b'.1 ≠ (p.1, g⁻¹ * p.2) := fun h => heq (by
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact Prod.ext h1 (by simp [h2]))
      simp [heq, hb'ne]
  rw [Finset.sum_congr rfl fun b' _ => hterm b']
  split_ifs with hmem hL
  · congr 1
    rw [Finset.sum_eq_single ⟨(p.1, g⁻¹ * p.2), hmem⟩]
    · rw [if_pos ⟨rfl, hL⟩]
    · intro b' _ hne
      have hne1 : b'.1 ≠ (p.1, g⁻¹ * p.2) := fun h => hne (Subtype.ext h)
      rw [if_neg (fun h => hne1 h.1)]
    · intro hnot
      rw [if_pos ⟨rfl, hL⟩]
      exact Finsupp.notMem_support_iff.mp hnot
  · rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun b' _ => ?_
    by_cases h1 : b'.1 = (p.1, g⁻¹ * p.2)
    · have heq : b' = ⟨(p.1, g⁻¹ * p.2), hmem⟩ := Subtype.ext h1
      subst heq
      rw [if_neg (fun h => hL h.2)]
    · rw [if_neg (fun h => h1 h.1)]
  · rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun b' _ => ?_
    have h1 : b'.1 ≠ (p.1, g⁻¹ * p.2) := fun h => hmem (h ▸ b'.2)
    rw [if_neg (fun h => h1 h.1)]

private lemma freeGroup_mk_append {α : Type*} (l₁ l₂ : List (α × Bool)) :
    FreeGroup.mk (l₁ ++ l₂) = FreeGroup.mk l₁ * FreeGroup.mk l₂ := rfl

private lemma lewinGen_li_case1
    (c : lewinJ T →₀ MonoidAlgebra K (FreeGroup α))
    (Spairs : Finset (lewinJ T × FreeGroup α))
    (j₀ : lewinJ T) (g₀ : FreeGroup α) (i₀ : {i : Fin n // (i, (1 : FreeGroup α)) ∉ lewinB T})
    (hj₀ : j₀ = Sum.inl i₀)
    (hj₀g₀_mem : (j₀, g₀) ∈ Spairs)
    (hj₀g₀_max : ∀ p ∈ Spairs, lewinTopDist T p.2 p.1 ≤ lewinTopDist T g₀ j₀)
    (hcj₀g₀ : (c j₀).coeff g₀ ≠ 0)
    (hcoord_sum : ∀ p : Fin n × FreeGroup α,
      ∑ pair ∈ Spairs, ((c pair.1).coeff pair.2) *
        ((MonoidAlgebra.single pair.2 (1 : K) • (lewinGen T pair.1 : Fin n → MonoidAlgebra K (FreeGroup α))) p.1).coeff p.2 = 0) :
    False := by
  classical
  let F := FreeGroup α; let R := MonoidAlgebra K F; let P := Fin n → R; let V := P ⧸ T
  have hdist_zero := lewinDist_zero T; have hdist_cons := lewinDist_cons T
  have hdist_append := lewinDist_append T; have hfrontier_reduced := lewinFrontier_reduced T
  have hFactA := lewinFactA T; have hFactB := lewinFactB T; have hFactC := lewinFactC T
  let q := lewinQ T; let B := lewinB T; let bV := lewinBasis T; let liftB := lewinLiftB T
  let Rx := lewinRx T; let Lx := lewinLx T; let actV := lewinActV T; let φx := lewinPhiX T
  let J := lewinJ T; let gen := lewinGen T; let dist := lewinDist T; let topDist := lewinTopDist T
  let Dmax : ℕ := topDist g₀ j₀
  -- Case 1: evaluate at `p_star = (i₀.1, g₀)`, where `dist p_star = g₀.toWord.length + 1 = Dmax`
  let p_star : Fin n × F := (i₀.1, g₀)
  have hdist_star : lewinDist T p_star = Dmax := by
    have h1 := hdist_append g₀.toWord [] i₀.1 (by simpa using FreeGroup.isReduced_toWord) i₀.2
    have h0 : lewinDist T (i₀.1, FreeGroup.mk []) = 1 := by
      dsimp only [lewinDist]
      rw [show FreeGroup.mk ([] : List (α × Bool)) = 1 from rfl, FreeGroup.toWord_one,
        distList_nil, if_neg i₀.2]
    have hmk : FreeGroup.mk (g₀.toWord ++ []) = g₀ := by simp [FreeGroup.mk_toWord]
    rw [hmk, h0] at h1
    simpa [p_star, Dmax, hj₀, topDist, lewinTopDist] using h1
  have hlen_star : p_star.2.toWord.length = Dmax - 1 := by
    have htd : Dmax = g₀.toWord.length + 1 := by
      dsimp only [Dmax, topDist]; rw [hj₀]; rfl
    dsimp only [p_star]; omega
  have h0 := hcoord_sum p_star
  rw [Finset.sum_eq_single (j₀, g₀)] at h0
  · dsimp only at h0
    rw [hj₀, hFactA i₀ g₀ p_star (by rw [hdist_star]; dsimp only [Dmax, topDist]; rw [hj₀]),
      if_pos rfl, mul_one] at h0
    exact hcj₀g₀ (by rw [hj₀]; exact h0)
  · rintro ⟨j, g⟩ hmem hne
    have hle : lewinTopDist T g j ≤ lewinDist T p_star := by
      rw [hdist_star]; exact hj₀g₀_max (j, g) hmem
    cases j with
    | inl i =>
      dsimp only
      rw [hFactA i g p_star hle]
      split_ifs with heq
      · exfalso
        have hi : i = i₀ := Subtype.ext (congrArg Prod.fst heq).symm
        have hg : g = g₀ := (congrArg Prod.snd heq).symm
        exact hne (Prod.ext (by rw [hj₀, hi]) hg)
      · rw [mul_zero]
    | inr xb =>
      rcases xb with ⟨x, b⟩
      dsimp only
      by_cases hlast : g.toWord.getLast? = some (x, false)
      · rw [hFactC x b g p_star hlast hle]
        split_ifs with hmemB hL
        · -- Impossible: `p_star = g * b'` would have `dist p_star = Dmax` AND `p_star.2.toWord.length ≥ Dmax`!
          exfalso
          let b' : B := ⟨(p_star.1, g⁻¹ * p_star.2), hmemB⟩
          have hred_inv : ((FreeGroup.of x)⁻¹ * b'.1.2).toWord = (x, false) :: b'.1.2.toWord := by
            have h := hfrontier_reduced (x, false) b'.1.1 b'.1.2 b'.2 hL
            rw [show FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ from by
              rw [show (FreeGroup.of x)⁻¹ = (FreeGroup.mk [(x, true)])⁻¹ from rfl, letter_inv_eq]; rfl] at h
            exact h
          let g' := g * FreeGroup.of x
          have hg'_tw : g'.toWord = g.toWord.dropLast := by
            dsimp only [g']
            rw [show FreeGroup.of x = FreeGroup.mk [(x, true)] from rfl,
              FreeGroup.toWord_mul_mk_eq, Bool.not_true, if_pos hlast]
          have hg_tw : g.toWord = g'.toWord ++ [(x, false)] := by
            rw [hg'_tw]
            cases hw : g.toWord with
            | nil => simp [hw] at hlast
            | cons a t =>
              have := List.dropLast_append_getLast (List.cons_ne_nil a t)
              have hgl : (a :: t).getLast (List.cons_ne_nil a t) = (x, false) := by
                rw [hw, List.getLast?_eq_some_getLast (List.cons_ne_nil a t)] at hlast
                exact Option.some.inj hlast
              rw [← hgl]; exact this.symm
          have hred_full : FreeGroup.IsReduced (g'.toWord ++ ((x, false) :: b'.1.2.toWord)) :=
            isReduced_append_cons_of_singleton FreeGroup.isReduced_toWord
              (hred_inv ▸ FreeGroup.isReduced_toWord) (hg_tw ▸ FreeGroup.isReduced_toWord)
          have hp_eq : p_star.2 = FreeGroup.mk (g'.toWord ++ ((x, false) :: b'.1.2.toWord)) := by
            have h1 : FreeGroup.mk (g'.toWord ++ ((x, false) :: b'.1.2.toWord)) =
                g' * ((FreeGroup.of x)⁻¹ * b'.1.2) := by
              rw [freeGroup_mk_append, FreeGroup.mk_toWord, ← hred_inv, FreeGroup.mk_toWord]
            rw [h1, ← mul_assoc, show g' * (FreeGroup.of x)⁻¹ = g from by simp [g']]
            simp [b']
          have hlen_p : p_star.2.toWord.length = g'.toWord.length + 1 + b'.1.2.toWord.length := by
            rw [hp_eq, FreeGroup.toWord_mk, hred_full.reduce_eq]
            simp; omega
          have hdist_p : lewinDist T p_star = g'.toWord.length + 1 := by
            have h1 := hdist_append g'.toWord ((x, false) :: b'.1.2.toWord) p_star.1 hred_full
              (by rw [← hred_inv, FreeGroup.mk_toWord]; exact hL)
            have h0 : lewinDist T (p_star.1, FreeGroup.mk ((x, false) :: b'.1.2.toWord)) = 1 := by
              have hred2 : (FreeGroup.mk [(x, false)] * b'.1.2).toWord =
                  (x, false) :: b'.1.2.toWord := by
                rw [show FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ from by
                  rw [show (FreeGroup.of x)⁻¹ = (FreeGroup.mk [(x, true)])⁻¹ from rfl,
                    letter_inv_eq]; rfl]
                exact hred_inv
              have hmk2 : FreeGroup.mk ((x, false) :: b'.1.2.toWord) =
                  FreeGroup.mk [(x, false)] * b'.1.2 := by
                rw [← hred2, FreeGroup.mk_toWord]
              rw [hmk2, hdist_cons (x, false) p_star.1 b'.1.2 hred2,
                if_neg (by
                  rw [show FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ from by
                    rw [show (FreeGroup.of x)⁻¹ = (FreeGroup.mk [(x, true)])⁻¹ from rfl,
                      letter_inv_eq]; rfl]
                  exact hL),
                (hdist_zero _).mpr b'.2]
            rw [← hp_eq, h0] at h1
            exact h1
          omega
        · rw [mul_zero]
        · rw [mul_zero]
      · rw [hFactB x b g p_star hlast hle]
        split_ifs with heq
        · exfalso
          have hred_pos : (FreeGroup.of x * b.1.1.2).toWord = (x, true) :: b.1.1.2.toWord :=
            hfrontier_reduced (x, true) b.1.1.1 b.1.1.2 b.1.2 b.2
          have hred_full : FreeGroup.IsReduced (g.toWord ++ ((x, true) :: b.1.1.2.toWord)) := by
            apply isReduced_append g.toWord ((x, true) :: b.1.1.2.toWord)
              FreeGroup.isReduced_toWord (hred_pos ▸ FreeGroup.isReduced_toWord)
            intro a c ha hc
            simp only [List.head?_cons, Option.some.injEq] at hc; subst hc
            intro ⟨h1, h2⟩
            apply hlast
            rw [ha]; congr 1; exact Prod.ext h1 h2
          have hp_eq : p_star.2 = FreeGroup.mk (g.toWord ++ ((x, true) :: b.1.1.2.toWord)) := by
            have h1 : FreeGroup.mk (g.toWord ++ ((x, true) :: b.1.1.2.toWord)) =
                g * (FreeGroup.of x * b.1.1.2) := by
              rw [freeGroup_mk_append, FreeGroup.mk_toWord, ← hred_pos, FreeGroup.mk_toWord]
            rw [h1]; exact congrArg Prod.snd heq
          have hlen_p : p_star.2.toWord.length = g.toWord.length + 1 + b.1.1.2.toWord.length := by
            rw [hp_eq, FreeGroup.toWord_mk, hred_full.reduce_eq]; simp; omega
          have hdist_p : lewinDist T p_star = g.toWord.length + 1 := by
            have h1 := hdist_append g.toWord ((x, true) :: b.1.1.2.toWord) p_star.1 hred_full
              (by rw [← hred_pos, FreeGroup.mk_toWord,
                show p_star.1 = b.1.1.1 from by rw [heq]]; exact b.2)
            have h0 : lewinDist T (p_star.1, FreeGroup.mk ((x, true) :: b.1.1.2.toWord)) = 1 := by
              have hmk2 : FreeGroup.mk ((x, true) :: b.1.1.2.toWord) =
                  FreeGroup.of x * b.1.1.2 := by rw [← hred_pos, FreeGroup.mk_toWord]
              rw [hmk2, show p_star.1 = b.1.1.1 from by rw [heq],
                show FreeGroup.of x = FreeGroup.mk [(x, true)] from rfl,
                hdist_cons (x, true) b.1.1.1 b.1.1.2 hred_pos, if_neg (show (b.1.1.1, FreeGroup.mk [(x, true)] * b.1.1.2) ∉ lewinB T from b.2),
                (hdist_zero _).mpr b.1.2]
            rw [← hp_eq, h0] at h1; exact h1
          omega
        · rw [mul_zero]
  · intro hnot; exact (hnot hj₀g₀_mem).elim

private lemma lewinGen_li_case3
    (c : lewinJ T →₀ MonoidAlgebra K (FreeGroup α))
    (Spairs : Finset (lewinJ T × FreeGroup α))
    (hmem_Spairs : ∀ j g, (c j).coeff g ≠ 0 → (j, g) ∈ Spairs)
    (j₀ : lewinJ T) (g₀ : FreeGroup α) (x₀ : α) (b₀ : lewinRx T x₀)
    (hj₀ : j₀ = Sum.inr ⟨x₀, b₀⟩)
    (hlast₀ : g₀.toWord.getLast? = some (x₀, false))
    (hj₀g₀_mem : (j₀, g₀) ∈ Spairs)
    (hj₀g₀_max : ∀ p ∈ Spairs, lewinTopDist T p.2 p.1 ≤ lewinTopDist T g₀ j₀)
    (hcj₀g₀ : (c j₀).coeff g₀ ≠ 0)
    (hcoord_sum : ∀ p : Fin n × FreeGroup α,
      ∑ pair ∈ Spairs, ((c pair.1).coeff pair.2) *
        ((MonoidAlgebra.single pair.2 (1 : K) • (lewinGen T pair.1 : Fin n → MonoidAlgebra K (FreeGroup α))) p.1).coeff p.2 = 0) :
    False := by
  classical
  let F := FreeGroup α; let R := MonoidAlgebra K F; let P := Fin n → R; let V := P ⧸ T
  have hdist_zero := lewinDist_zero T; have hdist_cons := lewinDist_cons T
  have hdist_append := lewinDist_append T; have hfrontier_reduced := lewinFrontier_reduced T
  have hFactA := lewinFactA T; have hFactB := lewinFactB T; have hFactC := lewinFactC T
  let q := lewinQ T; let B := lewinB T; let bV := lewinBasis T; let liftB := lewinLiftB T
  let Rx := lewinRx T; let Lx := lewinLx T; let actV := lewinActV T; let φx := lewinPhiX T
  let J := lewinJ T; let gen := lewinGen T; let dist := lewinDist T; let topDist := lewinTopDist T
  let Dmax : ℕ := topDist g₀ j₀
  let g' : F := g₀ * FreeGroup.of x₀
  have hg₀_eq : g₀ = g' * (FreeGroup.of x₀)⁻¹ := by
    dsimp only [g']; rw [mul_inv_cancel_right]
  have hg'_tw : g'.toWord = g₀.toWord.dropLast := by
    dsimp only [g']
    rw [show FreeGroup.of x₀ = FreeGroup.mk [(x₀, true)] from rfl,
      FreeGroup.toWord_mul_mk_eq, Bool.not_true, if_pos hlast₀]
  have hg₀_tw : g₀.toWord = g'.toWord ++ [(x₀, false)] := by
    rw [hg'_tw]
    cases hw : g₀.toWord with
    | nil => simp [hw] at hlast₀
    | cons a t =>
      have := List.dropLast_append_getLast (List.cons_ne_nil a t)
      have hgl : (a :: t).getLast (List.cons_ne_nil a t) = (x₀, false) := by
        rw [hw, List.getLast?_eq_some_getLast (List.cons_ne_nil a t)] at hlast₀
        exact Option.some.inj hlast₀
      rw [← hgl]; exact this.symm
  have hDmax_eq : Dmax = g'.toWord.length + 1 := by
    have h1 := congrArg List.length hg₀_tw
    simp only [List.length_append, List.length_singleton] at h1
    have htd : Dmax = g₀.toWord.length := by
      dsimp only [Dmax, topDist]; rw [hj₀]; simp [lewinTopDist, hlast₀]
    omega
  have hg'_len : g'.toWord.length = Dmax - 1 := by omega
  -- Build `u₀ : Rx x₀ →₀ K` given by `b ↦ (c (Sum.inr ⟨x₀, b⟩)).coeff g₀`
  let u₀ : Rx x₀ →₀ K :=
    Finsupp.onFinset
      (c.support.biUnion fun j => match j with
        | Sum.inl _ => ∅
        | Sum.inr ⟨x, b⟩ => if hx : x = x₀ then {hx ▸ b} else ∅)
      (fun b => (c (Sum.inr ⟨x₀, b⟩)).coeff g₀)
      (by
        intro b hb
        refine Finset.mem_biUnion.mpr ⟨Sum.inr ⟨x₀, b⟩, ?_, by simp⟩
        rw [Finsupp.mem_support_iff]
        intro h0; rw [h0] at hb; exact hb rfl)
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have := congrArg (fun f => f b₀) h0
    change (c (Sum.inr ⟨x₀, b₀⟩)).coeff g₀ = 0 at this
    exact hcj₀g₀ (by rw [hj₀]; exact this)
  have hφu₀_ne : φx x₀ u₀ ≠ 0 := fun h0 =>
    hu₀_ne ((φx x₀).injective (h0.trans (map_zero _).symm))
  obtain ⟨b', hb'⟩ : ∃ b' : Lx x₀, φx x₀ u₀ b' ≠ 0 := by
    by_contra h; push Not at h; exact hφu₀_ne (Finsupp.ext h)
  -- Evaluate `hcoord_sum` at `p_star = (b'.1.1.1, g₀ * b'.1.1.2)`
  let p_star : Fin n × F := (b'.1.1.1, g₀ * b'.1.1.2)
  have hred_inv' : ((FreeGroup.of x₀)⁻¹ * b'.1.1.2).toWord = (x₀, false) :: b'.1.1.2.toWord := by
    have h := hfrontier_reduced (x₀, false) b'.1.1.1 b'.1.1.2 b'.1.2 b'.2
    rw [show FreeGroup.mk [(x₀, false)] = (FreeGroup.of x₀)⁻¹ from by
      rw [show (FreeGroup.of x₀)⁻¹ = (FreeGroup.mk [(x₀, true)])⁻¹ from rfl,
        letter_inv_eq]; rfl] at h
    exact h
  have hred_star : FreeGroup.IsReduced (g'.toWord ++ ((x₀, false) :: b'.1.1.2.toWord)) :=
    isReduced_append_cons_of_singleton FreeGroup.isReduced_toWord
      (hred_inv' ▸ FreeGroup.isReduced_toWord) (hg₀_tw ▸ FreeGroup.isReduced_toWord)
  have hp_star_tw : p_star.2.toWord = g'.toWord ++ ((x₀, false) :: b'.1.1.2.toWord) := by
    have h1 : p_star.2 = FreeGroup.mk (g'.toWord ++ ((x₀, false) :: b'.1.1.2.toWord)) := by
      rw [freeGroup_mk_append, FreeGroup.mk_toWord, ← hred_inv', FreeGroup.mk_toWord,
        ← mul_assoc, ← hg₀_eq]
    rw [h1, FreeGroup.toWord_mk, hred_star.reduce_eq]
  have hdist_star : lewinDist T p_star = Dmax := by
    have h1 := hdist_append g'.toWord ((x₀, false) :: b'.1.1.2.toWord) p_star.1 hred_star
      (by rw [← hred_inv', FreeGroup.mk_toWord]; exact b'.2)
    have h0 : lewinDist T (p_star.1, FreeGroup.mk ((x₀, false) :: b'.1.1.2.toWord)) = 1 := by
      have hmk2 : FreeGroup.mk ((x₀, false) :: b'.1.1.2.toWord) =
          (FreeGroup.of x₀)⁻¹ * b'.1.1.2 := by rw [← hred_inv', FreeGroup.mk_toWord]
      rw [hmk2, show (FreeGroup.of x₀)⁻¹ = FreeGroup.mk [(x₀, false)] from by
        rw [show (FreeGroup.of x₀)⁻¹ = (FreeGroup.mk [(x₀, true)])⁻¹ from rfl,
          letter_inv_eq]; rfl,
        hdist_cons (x₀, false) p_star.1 b'.1.1.2 (by
          rw [show FreeGroup.mk [(x₀, false)] = (FreeGroup.of x₀)⁻¹ from by
            rw [show (FreeGroup.of x₀)⁻¹ = (FreeGroup.mk [(x₀, true)])⁻¹ from rfl,
              letter_inv_eq]; rfl]
          exact hred_inv'),
        if_neg (by
          rw [show FreeGroup.mk [(x₀, false)] = (FreeGroup.of x₀)⁻¹ from by
            rw [show (FreeGroup.of x₀)⁻¹ = (FreeGroup.mk [(x₀, true)])⁻¹ from rfl,
              letter_inv_eq]; rfl]
          exact b'.2),
        (hdist_zero _).mpr b'.1.2]
    have hmk_full : FreeGroup.mk (g'.toWord ++ ((x₀, false) :: b'.1.1.2.toWord)) = p_star.2 := by
      rw [← hp_star_tw, FreeGroup.mk_toWord]
    rw [hmk_full, h0] at h1
    exact h1.trans hDmax_eq.symm
  -- Evaluate `hcoord_sum p_star`: only `(Sum.inr ⟨x₀, b⟩, g₀)` can be nonzero!
  have hsum_zero := hcoord_sum p_star
  have honly_x₀ : ∀ pair ∈ Spairs,
      ((c pair.1).coeff pair.2) *
        ((MonoidAlgebra.single pair.2 (1 : K) • (gen pair.1 : P)) p_star.1).coeff p_star.2 =
      match pair.1 with
      | Sum.inr ⟨x, b⟩ =>
          if hx : x = x₀ then
            if pair.2 = g₀ then
              -(((c (Sum.inr ⟨x₀, hx ▸ b⟩)).coeff g₀) *
                bV.repr (actV (FreeGroup.of x₀) (q (hx ▸ b).1.1)) b'.1)
            else 0
          else 0
      | Sum.inl _ => 0 := by
    rintro ⟨j, g⟩ hmem
    have hle : lewinTopDist T g j ≤ lewinDist T p_star := by
      rw [hdist_star]; exact hj₀g₀_max (j, g) hmem
    cases j with
    | inl i =>
      dsimp only
      rw [hFactA i g p_star hle]
      split_ifs with heq
      · exfalso
        have h1 := hdist_append g.toWord [] i.1 (by simpa using FreeGroup.isReduced_toWord) i.2
        have h0 : lewinDist T (i.1, FreeGroup.mk []) = 1 := by
          dsimp only [lewinDist]
          rw [show FreeGroup.mk ([] : List (α × Bool)) = 1 from rfl, FreeGroup.toWord_one,
            distList_nil, if_neg i.2]
        have hmk : FreeGroup.mk (g.toWord ++ []) = g := by simp [FreeGroup.mk_toWord]
        rw [hmk, h0] at h1
        have hlen_eq : g.toWord.length = p_star.2.toWord.length := by
          rw [congrArg Prod.snd heq]
        have hlen_ge : Dmax ≤ p_star.2.toWord.length := by
          rw [hp_star_tw]; simp; omega
        have hdist_eq : lewinDist T p_star = g.toWord.length + 1 := by rw [heq]; exact h1
        omega
      · rw [mul_zero]
    | inr xb =>
      rcases xb with ⟨x, b⟩
      dsimp only
      by_cases hlast : g.toWord.getLast? = some (x, false)
      · rw [hFactC x b g p_star hlast hle]
        by_cases hmemB : (p_star.1, g⁻¹ * p_star.2) ∈ B
        · rw [dif_pos hmemB]
          by_cases hL : (⟨(p_star.1, g⁻¹ * p_star.2), hmemB⟩ : lewinB T) ∈ lewinLx T x
          · rw [if_pos hL]
            -- Extract exact `g` and `x` from `p_star.2.toWord`!
            let b'' : B := ⟨(p_star.1, g⁻¹ * p_star.2), hmemB⟩
            have hred_inv'' : ((FreeGroup.of x)⁻¹ * b''.1.2).toWord = (x, false) :: b''.1.2.toWord := by
              have h := hfrontier_reduced (x, false) b''.1.1 b''.1.2 b''.2 hL
              rw [show FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ from by
                rw [show (FreeGroup.of x)⁻¹ = (FreeGroup.mk [(x, true)])⁻¹ from rfl,
                  letter_inv_eq]; rfl] at h
              exact h
            let g1 := g * FreeGroup.of x
            have hg1_tw : g1.toWord = g.toWord.dropLast := by
              dsimp only [g1]
              rw [show FreeGroup.of x = FreeGroup.mk [(x, true)] from rfl,
                FreeGroup.toWord_mul_mk_eq, Bool.not_true, if_pos hlast]
            have hg_tw : g.toWord = g1.toWord ++ [(x, false)] := by
              rw [hg1_tw]
              cases hw : g.toWord with
              | nil => simp [hw] at hlast
              | cons a t =>
                have := List.dropLast_append_getLast (List.cons_ne_nil a t)
                have hgl : (a :: t).getLast (List.cons_ne_nil a t) = (x, false) := by
                  rw [hw, List.getLast?_eq_some_getLast (List.cons_ne_nil a t)] at hlast
                  exact Option.some.inj hlast
                rw [← hgl]; exact this.symm
            have hred_full : FreeGroup.IsReduced (g1.toWord ++ ((x, false) :: b''.1.2.toWord)) :=
              isReduced_append_cons_of_singleton FreeGroup.isReduced_toWord
                (hred_inv'' ▸ FreeGroup.isReduced_toWord) (hg_tw ▸ FreeGroup.isReduced_toWord)
            have hp_tw2 : p_star.2.toWord = g1.toWord ++ ((x, false) :: b''.1.2.toWord) := by
              have h1 : p_star.2 = FreeGroup.mk (g1.toWord ++ ((x, false) :: b''.1.2.toWord)) := by
                rw [freeGroup_mk_append, FreeGroup.mk_toWord, ← hred_inv'', FreeGroup.mk_toWord,
                  ← mul_assoc, show g1 * (FreeGroup.of x)⁻¹ = g from by simp [g1]]
                simp [b'']
              rw [h1, FreeGroup.toWord_mk, hred_full.reduce_eq]
            have hdist_eq2 : lewinDist T p_star = g1.toWord.length + 1 := by
              have h1 := hdist_append g1.toWord ((x, false) :: b''.1.2.toWord) p_star.1 hred_full
                (by rw [← hred_inv'', FreeGroup.mk_toWord]; exact hL)
              have h0 : lewinDist T (p_star.1, FreeGroup.mk ((x, false) :: b''.1.2.toWord)) = 1 := by
                have hmk2 : FreeGroup.mk ((x, false) :: b''.1.2.toWord) =
                    (FreeGroup.of x)⁻¹ * b''.1.2 := by rw [← hred_inv'', FreeGroup.mk_toWord]
                rw [hmk2, show (FreeGroup.of x)⁻¹ = FreeGroup.mk [(x, false)] from by
                  rw [show (FreeGroup.of x)⁻¹ = (FreeGroup.mk [(x, true)])⁻¹ from rfl,
                    letter_inv_eq]; rfl,
                  hdist_cons (x, false) p_star.1 b''.1.2 (by
                    rw [show FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ from by
                      rw [show (FreeGroup.of x)⁻¹ = (FreeGroup.mk [(x, true)])⁻¹ from rfl,
                        letter_inv_eq]; rfl]
                    exact hred_inv''),
                  if_neg (by
                    rw [show FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ from by
                      rw [show (FreeGroup.of x)⁻¹ = (FreeGroup.mk [(x, true)])⁻¹ from rfl,
                        letter_inv_eq]; rfl]
                    exact hL),
                  (hdist_zero _).mpr b''.2]
              have hmk_full : FreeGroup.mk (g1.toWord ++ ((x, false) :: b''.1.2.toWord)) = p_star.2 := by
                rw [← hp_tw2, FreeGroup.mk_toWord]
              rw [hmk_full, h0] at h1; exact h1
            have hg1_len : g1.toWord.length = g'.toWord.length := by omega
            have htw_eq : g1.toWord ++ ((x, false) :: b''.1.2.toWord) =
                g'.toWord ++ ((x₀, false) :: b'.1.1.2.toWord) := hp_tw2.symm.trans hp_star_tw
            have hpre_eq : g1.toWord = g'.toWord := by
              have := congrArg (List.take g1.toWord.length) htw_eq
              rw [List.take_left, hg1_len, List.take_left] at this
              exact this
            have hsuf_eq : (x, false) :: b''.1.2.toWord = (x₀, false) :: b'.1.1.2.toWord := by
              have := congrArg (List.drop g1.toWord.length) htw_eq
              rw [List.drop_left, hg1_len, List.drop_left] at this
              exact this
            have hx_eq : x = x₀ := by
              have := (List.cons.inj hsuf_eq).1
              exact congrArg Prod.fst this
            rcases hx_eq with rfl
            have hg_eq : g = g₀ := by
              apply FreeGroup.toWord_injective
              rw [hg_tw, hg₀_tw, hpre_eq]
            rcases hg_eq with rfl
            have hb''_eq : (⟨(p_star.1, g⁻¹ * p_star.2), hmemB⟩ : B) = b'.1 := by
              apply Subtype.ext; ext <;> simp [p_star]
            simp only [↓reduceDIte, ↓reduceIte, mul_neg]
            change -((c (Sum.inr ⟨x, b⟩)).coeff g *
              bV.repr (actV (FreeGroup.of x) (q b.1.1)) (⟨(p_star.1, g⁻¹ * p_star.2), hmemB⟩ : B)) =
              -((c (Sum.inr ⟨x, b⟩)).coeff g * bV.repr (actV (FreeGroup.of x) (q b.1.1)) b'.1)
            rw [hb''_eq]
          · rw [if_neg hL, mul_zero]
            -- `hL` false, so `0`: check RHS is also `0` (cannot have `x = x₀ ∧ g = g₀` since `b' ∈ Lx x₀`!)
            split_ifs with hx hg
            · exfalso
              rcases hx with rfl; rcases hg with rfl
              have hb''_eq : (⟨(p_star.1, g⁻¹ * p_star.2), hmemB⟩ : B) = b'.1 := by
                apply Subtype.ext; ext <;> simp [p_star]
              exact hL (hb''_eq ▸ b'.2)
            · rfl
            · rfl
        · rw [dif_neg hmemB, mul_zero]
          -- `hmemB` false, so `0`: cannot have `x = x₀ ∧ g = g₀` since `(p_star.1, g₀⁻¹ * p_star.2) = b'.1.1 ∈ B`!
          split_ifs with hx hg
          · exfalso
            rcases hx with rfl; rcases hg with rfl
            apply hmemB
            simpa [p_star] using b'.1.2
          · rfl
          · rfl
      · rw [hFactB x b g p_star hlast hle]
        by_cases heq : p_star = (b.1.1.1, g * (FreeGroup.of x * b.1.1.2))
        · -- Impossible: the `(Dmax - 1)`-th letter of `p_star.2.toWord` is `(x₀, false)`, NOT `(x, true)`!
          exfalso
          have hred_pos : (FreeGroup.of x * b.1.1.2).toWord = (x, true) :: b.1.1.2.toWord :=
            hfrontier_reduced (x, true) b.1.1.1 b.1.1.2 b.1.2 b.2
          have hred_full : FreeGroup.IsReduced (g.toWord ++ ((x, true) :: b.1.1.2.toWord)) := by
            apply isReduced_append g.toWord ((x, true) :: b.1.1.2.toWord)
              FreeGroup.isReduced_toWord (hred_pos ▸ FreeGroup.isReduced_toWord)
            intro a e ha he
            simp only [List.head?_cons, Option.some.injEq] at he; subst he
            intro ⟨h1, h2⟩; apply hlast; rw [ha]; congr 1; exact Prod.ext h1 h2
          have hp_tw2 : p_star.2.toWord = g.toWord ++ ((x, true) :: b.1.1.2.toWord) := by
            have h1 : p_star.2 = FreeGroup.mk (g.toWord ++ ((x, true) :: b.1.1.2.toWord)) := by
              rw [freeGroup_mk_append, FreeGroup.mk_toWord, ← hred_pos, FreeGroup.mk_toWord]
              exact congrArg Prod.snd heq
            rw [h1, FreeGroup.toWord_mk, hred_full.reduce_eq]
          have hdist_eq2 : lewinDist T p_star = g.toWord.length + 1 := by
            have h1 := hdist_append g.toWord ((x, true) :: b.1.1.2.toWord) p_star.1 hred_full
              (by rw [← hred_pos, FreeGroup.mk_toWord,
                show p_star.1 = b.1.1.1 from by rw [heq]]; exact b.2)
            have h0 : lewinDist T (p_star.1, FreeGroup.mk ((x, true) :: b.1.1.2.toWord)) = 1 := by
              have hmk2 : FreeGroup.mk ((x, true) :: b.1.1.2.toWord) =
                  FreeGroup.of x * b.1.1.2 := by rw [← hred_pos, FreeGroup.mk_toWord]
              rw [hmk2, show p_star.1 = b.1.1.1 from by rw [heq],
                show FreeGroup.of x = FreeGroup.mk [(x, true)] from rfl,
                hdist_cons (x, true) b.1.1.1 b.1.1.2 hred_pos,
                if_neg (show (b.1.1.1, FreeGroup.mk [(x, true)] * b.1.1.2) ∉ lewinB T from b.2),
                (hdist_zero _).mpr b.1.2]
            have hmk_full : FreeGroup.mk (g.toWord ++ ((x, true) :: b.1.1.2.toWord)) = p_star.2 := by
              rw [← hp_tw2, FreeGroup.mk_toWord]
            rw [hmk_full, h0] at h1; exact h1
          have hg_len : g.toWord.length = g'.toWord.length := by omega
          have htw_eq : g.toWord ++ ((x, true) :: b.1.1.2.toWord) =
              g'.toWord ++ ((x₀, false) :: b'.1.1.2.toWord) := hp_tw2.symm.trans hp_star_tw
          have hsuf_eq : (x, true) :: b.1.1.2.toWord = (x₀, false) :: b'.1.1.2.toWord := by
            have := congrArg (List.drop g.toWord.length) htw_eq
            rw [List.drop_left, hg_len, List.drop_left] at this
            exact this
          have hbool : true = false := congrArg Prod.snd (List.cons.inj hsuf_eq).1
          cases hbool
        · rw [if_neg heq, mul_zero]
          -- `0`: also RHS is `0` since `hlast` is false while `hlast₀` is true!
          split_ifs with hx hg
          · rcases hx with rfl; rcases hg with rfl; exact (hlast hlast₀).elim
          · rfl
          · rfl
  -- Now sum `honly_x₀` over `Spairs`: equals `-(φx x₀ u₀ b')`, contradicting `hb'`!
  rw [Finset.sum_congr rfl honly_x₀] at hsum_zero
  have hφ_eq : φx x₀ u₀ b' =
      ∑ b ∈ u₀.support, u₀ b * bV.repr (actV (FreeGroup.of x₀) (q b.1.1)) b'.1 := by
    change lewinPhiX T x₀ u₀ b' = _
    rw [lewinPhiX_apply, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hsum_eq : (∑ pair ∈ Spairs, match pair.1 with
      | Sum.inr ⟨x, b⟩ =>
          if hx : x = x₀ then
            if pair.2 = g₀ then
              -(((c (Sum.inr ⟨x₀, hx ▸ b⟩)).coeff g₀) *
                bV.repr (actV (FreeGroup.of x₀) (q (hx ▸ b).1.1)) b'.1)
            else 0
          else 0
      | Sum.inl _ => 0) = -(φx x₀ u₀ b') := by
    rw [hφ_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij_ne_zero (fun pair _ _ => match h : pair.1 with
      | Sum.inr ⟨x, b⟩ => if hx : x = x₀ then hx ▸ b else b₀
      | Sum.inl _ => b₀) ?_ ?_ ?_ ?_
    · rintro ⟨j, g⟩ hmem hnz
      cases j with
      | inl _ => exact (hnz rfl).elim
      | inr xb =>
        rcases xb with ⟨x, b⟩
        dsimp only at hnz ⊢
        split_ifs at hnz with hx hg
        · rcases hx with rfl; rcases hg with rfl
          dsimp only at hnz ⊢
          simp only [Finsupp.mem_support_iff, u₀, Finsupp.onFinset_apply, ↓reduceDIte]
          intro h0; apply hnz; rw [h0, zero_mul, neg_zero]
        · exact (hnz rfl).elim
        · exact (hnz rfl).elim
    · rintro ⟨j₁, g₁⟩ _ hnz₁ ⟨j₂, g₂⟩ _ hnz₂ heq
      cases j₁ with
      | inl _ => exact (hnz₁ rfl).elim
      | inr xb₁ =>
        cases j₂ with
        | inl _ => exact (hnz₂ rfl).elim
        | inr xb₂ =>
          rcases xb₁ with ⟨x₁, b₁⟩; rcases xb₂ with ⟨x₂, b₂⟩
          dsimp only at hnz₁ hnz₂ heq
          split_ifs at hnz₁ with hx₁ hg₁
          · split_ifs at hnz₂ with hx₂ hg₂
            · subst hx₁ hg₁ hx₂ hg₂
              simp only [dif_pos rfl] at heq
              subst heq; rfl
            · exact (hnz₂ rfl).elim
            · exact (hnz₂ rfl).elim
          · exact (hnz₁ rfl).elim
          · exact (hnz₁ rfl).elim
    · intro b hb hnz
      have hcb : (c (Sum.inr ⟨x₀, b⟩)).coeff g₀ ≠ 0 := by
        simpa [u₀, Finsupp.mem_support_iff] using hb
      have hmem : (Sum.inr ⟨x₀, b⟩, g₀) ∈ Spairs := hmem_Spairs _ _ hcb
      exact ⟨(Sum.inr ⟨x₀, b⟩, g₀), hmem, by simpa [u₀] using hnz, by simp⟩
    · rintro ⟨j, g⟩ _ hnz
      cases j with
      | inl _ => exact (hnz rfl).elim
      | inr xb =>
        rcases xb with ⟨x, b⟩
        dsimp only at hnz ⊢
        split_ifs at hnz with hx hg
        · subst hx hg; simp [u₀]
        · exact (hnz rfl).elim
        · exact (hnz rfl).elim
  rw [hsum_eq, neg_eq_zero] at hsum_zero
  exact hb' hsum_zero

private lemma lewinGen_li_case2
    (c : lewinJ T →₀ MonoidAlgebra K (FreeGroup α))
    (Spairs : Finset (lewinJ T × FreeGroup α))
    (j₀ : lewinJ T) (g₀ : FreeGroup α) (x₀ : α) (b₀ : lewinRx T x₀)
    (hj₀ : j₀ = Sum.inr ⟨x₀, b₀⟩)
    (hlast₀ : g₀.toWord.getLast? ≠ some (x₀, false))
    (hj₀g₀_mem : (j₀, g₀) ∈ Spairs)
    (hj₀g₀_max : ∀ p ∈ Spairs, lewinTopDist T p.2 p.1 ≤ lewinTopDist T g₀ j₀)
    (hcj₀g₀ : (c j₀).coeff g₀ ≠ 0)
    (hcoord_sum : ∀ p : Fin n × FreeGroup α,
      ∑ pair ∈ Spairs, ((c pair.1).coeff pair.2) *
        ((MonoidAlgebra.single pair.2 (1 : K) • (lewinGen T pair.1 : Fin n → MonoidAlgebra K (FreeGroup α))) p.1).coeff p.2 = 0) :
    False := by
  classical
  let F := FreeGroup α; let R := MonoidAlgebra K F; let P := Fin n → R; let V := P ⧸ T
  have hdist_zero := lewinDist_zero T; have hdist_cons := lewinDist_cons T
  have hdist_append := lewinDist_append T; have hfrontier_reduced := lewinFrontier_reduced T
  have hFactA := lewinFactA T; have hFactB := lewinFactB T; have hFactC := lewinFactC T
  let q := lewinQ T; let B := lewinB T; let bV := lewinBasis T; let liftB := lewinLiftB T
  let Rx := lewinRx T; let Lx := lewinLx T; let actV := lewinActV T; let φx := lewinPhiX T
  let J := lewinJ T; let gen := lewinGen T; let dist := lewinDist T; let topDist := lewinTopDist T
  let Dmax : ℕ := topDist g₀ j₀
  -- Evaluate at `p_star = (b₀.1.1.1, g₀ * (of x₀ * b₀.1.1.2))`
  let p_star : Fin n × F := (b₀.1.1.1, g₀ * (FreeGroup.of x₀ * b₀.1.1.2))
  have hred_pos₀ : (FreeGroup.of x₀ * b₀.1.1.2).toWord = (x₀, true) :: b₀.1.1.2.toWord :=
    hfrontier_reduced (x₀, true) b₀.1.1.1 b₀.1.1.2 b₀.1.2 b₀.2
  have hred_star : FreeGroup.IsReduced (g₀.toWord ++ ((x₀, true) :: b₀.1.1.2.toWord)) := by
    apply isReduced_append g₀.toWord ((x₀, true) :: b₀.1.1.2.toWord)
      FreeGroup.isReduced_toWord (hred_pos₀ ▸ FreeGroup.isReduced_toWord)
    intro a e ha he
    simp only [List.head?_cons, Option.some.injEq] at he; subst he
    intro ⟨h1, h2⟩; apply hlast₀; rw [ha]; congr 1; exact Prod.ext h1 h2
  have hp_star_tw : p_star.2.toWord = g₀.toWord ++ ((x₀, true) :: b₀.1.1.2.toWord) := by
    have h1 : p_star.2 = FreeGroup.mk (g₀.toWord ++ ((x₀, true) :: b₀.1.1.2.toWord)) := by
      rw [freeGroup_mk_append, FreeGroup.mk_toWord, ← hred_pos₀, FreeGroup.mk_toWord]
    rw [h1, FreeGroup.toWord_mk, hred_star.reduce_eq]
  have hdist_star : lewinDist T p_star = Dmax := by
    have h1 := hdist_append g₀.toWord ((x₀, true) :: b₀.1.1.2.toWord) p_star.1 hred_star
      (by rw [← hred_pos₀, FreeGroup.mk_toWord]; exact b₀.2)
    have h0 : lewinDist T (p_star.1, FreeGroup.mk ((x₀, true) :: b₀.1.1.2.toWord)) = 1 := by
      have hmk2 : FreeGroup.mk ((x₀, true) :: b₀.1.1.2.toWord) =
          FreeGroup.of x₀ * b₀.1.1.2 := by rw [← hred_pos₀, FreeGroup.mk_toWord]
      rw [hmk2, show FreeGroup.of x₀ = FreeGroup.mk [(x₀, true)] from rfl,
        hdist_cons (x₀, true) b₀.1.1.1 b₀.1.1.2 hred_pos₀, if_neg (show (b₀.1.1.1, FreeGroup.mk [(x₀, true)] * b₀.1.1.2) ∉ lewinB T from b₀.2),
        (hdist_zero _).mpr b₀.1.2]
    have hmk_full : FreeGroup.mk (g₀.toWord ++ ((x₀, true) :: b₀.1.1.2.toWord)) = p_star.2 := by
      rw [← hp_star_tw, FreeGroup.mk_toWord]
    rw [hmk_full, h0] at h1
    have htd : Dmax = g₀.toWord.length + 1 := by
      dsimp only [Dmax, topDist]; rw [hj₀]; simp [lewinTopDist, hlast₀]
    exact h1.trans htd.symm
  have h0 := hcoord_sum p_star
  rw [Finset.sum_eq_single (j₀, g₀)] at h0
  · dsimp only at h0
    rw [hj₀, hFactB x₀ b₀ g₀ p_star hlast₀ (by rw [hdist_star]; dsimp only [Dmax, topDist]; rw [hj₀]),
      if_pos rfl, mul_one] at h0
    exact hcj₀g₀ (by rw [hj₀]; exact h0)
  · rintro ⟨j, g⟩ hmem hne
    have hle : lewinTopDist T g j ≤ lewinDist T p_star := by
      rw [hdist_star]; exact hj₀g₀_max (j, g) hmem
    cases j with
    | inl i =>
      rw [hFactA i g p_star hle]
      split_ifs with heq
      · exfalso
        have h1 := hdist_append g.toWord [] i.1 (by simpa using FreeGroup.isReduced_toWord) i.2
        have h0' : lewinDist T (i.1, FreeGroup.mk []) = 1 := by
          dsimp only [lewinDist]
          rw [show FreeGroup.mk ([] : List (α × Bool)) = 1 from rfl, FreeGroup.toWord_one,
            distList_nil, if_neg i.2]
        have hmk : FreeGroup.mk (g.toWord ++ []) = g := by simp [FreeGroup.mk_toWord]
        rw [hmk, h0'] at h1
        have hlen_eq : g.toWord.length = p_star.2.toWord.length := by
          rw [congrArg Prod.snd heq]
        have htd : Dmax = g₀.toWord.length + 1 := by
          dsimp only [Dmax, topDist]; rw [hj₀]; simp [lewinTopDist, hlast₀]
        have hlen_ge : Dmax ≤ p_star.2.toWord.length := by
          rw [hp_star_tw]; simp; omega
        have hdist_eq : lewinDist T p_star = g.toWord.length + 1 := by rw [heq]; exact h1
        omega
      · rw [mul_zero]
    | inr xb =>
      rcases xb with ⟨x, b⟩
      dsimp only
      by_cases hlast : g.toWord.getLast? = some (x, false)
      · rw [hFactC x b g p_star hlast hle]
        split_ifs with hmemB hL
        · -- Impossible: `(Dmax - 1)`-th letter is `(x₀, true)`, not `(x, false)`!
          exfalso
          let b'' : B := ⟨(p_star.1, g⁻¹ * p_star.2), hmemB⟩
          have hred_inv'' : ((FreeGroup.of x)⁻¹ * b''.1.2).toWord =
              (x, false) :: b''.1.2.toWord := by
            have h := hfrontier_reduced (x, false) b''.1.1 b''.1.2 b''.2 hL
            rw [show FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ from by
              rw [show (FreeGroup.of x)⁻¹ = (FreeGroup.mk [(x, true)])⁻¹ from rfl,
                letter_inv_eq]; rfl] at h
            exact h
          let g1 := g * FreeGroup.of x
          have hg1_tw : g1.toWord = g.toWord.dropLast := by
            dsimp only [g1]
            rw [show FreeGroup.of x = FreeGroup.mk [(x, true)] from rfl,
              FreeGroup.toWord_mul_mk_eq, Bool.not_true, if_pos hlast]
          have hg_tw : g.toWord = g1.toWord ++ [(x, false)] := by
            rw [hg1_tw]
            cases hw : g.toWord with
            | nil => simp [hw] at hlast
            | cons a t =>
              have := List.dropLast_append_getLast (List.cons_ne_nil a t)
              have hgl : (a :: t).getLast (List.cons_ne_nil a t) = (x, false) := by
                rw [hw, List.getLast?_eq_some_getLast (List.cons_ne_nil a t)] at hlast
                exact Option.some.inj hlast
              rw [← hgl]; exact this.symm
          have hred_full : FreeGroup.IsReduced (g1.toWord ++ ((x, false) :: b''.1.2.toWord)) :=
            isReduced_append_cons_of_singleton FreeGroup.isReduced_toWord
              (hred_inv'' ▸ FreeGroup.isReduced_toWord) (hg_tw ▸ FreeGroup.isReduced_toWord)
          have hp_tw2 : p_star.2.toWord = g1.toWord ++ ((x, false) :: b''.1.2.toWord) := by
            have h1 : p_star.2 = FreeGroup.mk (g1.toWord ++ ((x, false) :: b''.1.2.toWord)) := by
              rw [freeGroup_mk_append, FreeGroup.mk_toWord, ← hred_inv'', FreeGroup.mk_toWord,
                ← mul_assoc, show g1 * (FreeGroup.of x)⁻¹ = g from by simp [g1]]
              simp [b'']
            rw [h1, FreeGroup.toWord_mk, hred_full.reduce_eq]
          have hdist_eq2 : lewinDist T p_star = g1.toWord.length + 1 := by
            have h1 := hdist_append g1.toWord ((x, false) :: b''.1.2.toWord) p_star.1 hred_full
              (by rw [← hred_inv'', FreeGroup.mk_toWord]; exact hL)
            have h0' : lewinDist T (p_star.1, FreeGroup.mk ((x, false) :: b''.1.2.toWord)) = 1 := by
              have hmk2 : FreeGroup.mk ((x, false) :: b''.1.2.toWord) =
                  (FreeGroup.of x)⁻¹ * b''.1.2 := by rw [← hred_inv'', FreeGroup.mk_toWord]
              rw [hmk2, show (FreeGroup.of x)⁻¹ = FreeGroup.mk [(x, false)] from by
                rw [show (FreeGroup.of x)⁻¹ = (FreeGroup.mk [(x, true)])⁻¹ from rfl,
                  letter_inv_eq]; rfl,
                hdist_cons (x, false) p_star.1 b''.1.2 (by
                  rw [show FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ from by
                    rw [show (FreeGroup.of x)⁻¹ = (FreeGroup.mk [(x, true)])⁻¹ from rfl,
                      letter_inv_eq]; rfl]
                  exact hred_inv''),
                if_neg (by
                  rw [show FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ from by
                    rw [show (FreeGroup.of x)⁻¹ = (FreeGroup.mk [(x, true)])⁻¹ from rfl,
                      letter_inv_eq]; rfl]
                  exact hL),
                (hdist_zero _).mpr b''.2]
            have hmk_full : FreeGroup.mk (g1.toWord ++ ((x, false) :: b''.1.2.toWord)) = p_star.2 := by
              rw [← hp_tw2, FreeGroup.mk_toWord]
            rw [hmk_full, h0'] at h1; exact h1
          have htd : Dmax = g₀.toWord.length + 1 := by
            dsimp only [Dmax, topDist]; rw [hj₀]; simp [lewinTopDist, hlast₀]
          have hg1_len : g1.toWord.length = g₀.toWord.length := by omega
          have htw_eq : g1.toWord ++ ((x, false) :: b''.1.2.toWord) =
              g₀.toWord ++ ((x₀, true) :: b₀.1.1.2.toWord) := hp_tw2.symm.trans hp_star_tw
          have hsuf_eq : (x, false) :: b''.1.2.toWord = (x₀, true) :: b₀.1.1.2.toWord := by
            have := congrArg (List.drop g1.toWord.length) htw_eq
            rw [List.drop_left, hg1_len, List.drop_left] at this
            exact this
          have hbool : false = true := congrArg Prod.snd (List.cons.inj hsuf_eq).1
          cases hbool
        · rw [mul_zero]
        · rw [mul_zero]
      · rw [hFactB x b g p_star hlast hle]
        split_ifs with heq
        · exfalso
          have hred_pos : (FreeGroup.of x * b.1.1.2).toWord = (x, true) :: b.1.1.2.toWord :=
            hfrontier_reduced (x, true) b.1.1.1 b.1.1.2 b.1.2 b.2
          have hred_full : FreeGroup.IsReduced (g.toWord ++ ((x, true) :: b.1.1.2.toWord)) := by
            apply isReduced_append g.toWord ((x, true) :: b.1.1.2.toWord)
              FreeGroup.isReduced_toWord (hred_pos ▸ FreeGroup.isReduced_toWord)
            intro a e ha he
            simp only [List.head?_cons, Option.some.injEq] at he; subst he
            intro ⟨h1, h2⟩; apply hlast; rw [ha]; congr 1; exact Prod.ext h1 h2
          have hp_tw2 : p_star.2.toWord = g.toWord ++ ((x, true) :: b.1.1.2.toWord) := by
            have h1 : p_star.2 = FreeGroup.mk (g.toWord ++ ((x, true) :: b.1.1.2.toWord)) := by
              rw [freeGroup_mk_append, FreeGroup.mk_toWord, ← hred_pos, FreeGroup.mk_toWord]
              exact congrArg Prod.snd heq
            rw [h1, FreeGroup.toWord_mk, hred_full.reduce_eq]
          have hdist_eq2 : lewinDist T p_star = g.toWord.length + 1 := by
            have h1 := hdist_append g.toWord ((x, true) :: b.1.1.2.toWord) p_star.1 hred_full
              (by rw [← hred_pos, FreeGroup.mk_toWord,
                show p_star.1 = b.1.1.1 from by rw [heq]]; exact b.2)
            have h0' : lewinDist T (p_star.1, FreeGroup.mk ((x, true) :: b.1.1.2.toWord)) = 1 := by
              have hmk2 : FreeGroup.mk ((x, true) :: b.1.1.2.toWord) =
                  FreeGroup.of x * b.1.1.2 := by rw [← hred_pos, FreeGroup.mk_toWord]
              rw [hmk2, show p_star.1 = b.1.1.1 from by rw [heq],
                show FreeGroup.of x = FreeGroup.mk [(x, true)] from rfl,
                hdist_cons (x, true) b.1.1.1 b.1.1.2 hred_pos, if_neg (show (b.1.1.1, FreeGroup.mk [(x, true)] * b.1.1.2) ∉ lewinB T from b.2),
                (hdist_zero _).mpr b.1.2]
            have hmk_full : FreeGroup.mk (g.toWord ++ ((x, true) :: b.1.1.2.toWord)) = p_star.2 := by
              rw [← hp_tw2, FreeGroup.mk_toWord]
            rw [hmk_full, h0'] at h1; exact h1
          have htd : Dmax = g₀.toWord.length + 1 := by
            dsimp only [Dmax, topDist]; rw [hj₀]; simp [lewinTopDist, hlast₀]
          have hg_len : g.toWord.length = g₀.toWord.length := by omega
          have htw_eq : g.toWord ++ ((x, true) :: b.1.1.2.toWord) =
              g₀.toWord ++ ((x₀, true) :: b₀.1.1.2.toWord) := hp_tw2.symm.trans hp_star_tw
          have hpre_eq : g.toWord = g₀.toWord := by
            have := congrArg (List.take g.toWord.length) htw_eq
            rw [List.take_left, hg_len, List.take_left] at this
            exact this
          have hsuf_eq : (x, true) :: b.1.1.2.toWord = (x₀, true) :: b₀.1.1.2.toWord := by
            have := congrArg (List.drop g.toWord.length) htw_eq
            rw [List.drop_left, hg_len, List.drop_left] at this
            exact this
          have hx_eq : x = x₀ := congrArg Prod.fst (List.cons.inj hsuf_eq).1
          rcases hx_eq with rfl
          have hg_eq : g = g₀ := FreeGroup.toWord_injective hpre_eq
          have hb_eq : b = b₀ := Subtype.ext (Subtype.ext (Prod.ext
            (congrArg Prod.fst heq).symm
            (FreeGroup.toWord_injective (List.cons.inj hsuf_eq).2)))
          exact hne (Prod.ext (by rw [hj₀, hb_eq]) hg_eq)
        · rw [mul_zero]
  · intro hnot; exact (hnot hj₀g₀_mem).elim

private lemma lewinGen_li :
    LinearIndependent (MonoidAlgebra K (FreeGroup α)) (lewinGen T) := by
  classical
  let F := FreeGroup α; let R := MonoidAlgebra K F; let P := Fin n → R
  set J := lewinJ T; set gen := lewinGen T; set topDist := lewinTopDist T
  rw [linearIndependent_iff]
  intro c hc
  by_contra hc_ne
  have hsum0 : ∑ j ∈ c.support, c j • (gen j : P) = 0 := by
    have := congrArg Subtype.val hc
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, Submodule.coe_zero] using this
  let Spairs : Finset (J × F) :=
    c.support.biUnion fun j => (c j).coeff.support.image fun g => (j, g)
  have hSpairs_ne : Spairs.Nonempty := by
    obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
      by_contra h; push Not at h; exact hc_ne (Finsupp.ext h)
    obtain ⟨g, hg⟩ : ∃ g, (c j).coeff g ≠ 0 := by
      by_contra h; push Not at h; exact hj (MonoidAlgebra.ext (Finsupp.ext h))
    exact ⟨(j, g), Finset.mem_biUnion.mpr ⟨j, Finsupp.mem_support_iff.mpr hj,
      Finset.mem_image.mpr ⟨g, Finsupp.mem_support_iff.mpr hg, rfl⟩⟩⟩
  obtain ⟨⟨j₀, g₀⟩, hj₀g₀_mem, hj₀g₀_max⟩ :=
    Finset.exists_max_image Spairs (fun p => topDist p.2 p.1) hSpairs_ne
  have hcoord_sum : ∀ p : Fin n × F,
      ∑ pair ∈ Spairs, ((c pair.1).coeff pair.2) *
        ((MonoidAlgebra.single pair.2 (1 : K) • (gen pair.1 : P)) p.1).coeff p.2 = 0 := by
    intro p
    have h0 : ((∑ j ∈ c.support, c j • (gen j : P)) p.1).coeff p.2 = 0 := by
      rw [hsum0]; rfl
    rw [Finset.sum_apply, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at h0
    rw [← h0]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_image (by intro a _ b _ h; exact congrArg Prod.snd h)]
      have hcj : c j = ∑ g ∈ (c j).coeff.support,
          ((c j).coeff g) • MonoidAlgebra.single g (1 : K) := by
        apply MonoidAlgebra.ext
        rw [MonoidAlgebra.coeff_sum]
        conv_lhs => rw [← Finsupp.sum_single (c j).coeff]
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.coeff_single]
      conv_rhs => rw [hcj]
      rw [Finset.sum_smul, Finset.sum_apply, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [smul_assoc]
      simp only [Pi.smul_apply, MonoidAlgebra.coeff_smul, Finsupp.coe_smul, smul_eq_mul]
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨_, _, h2⟩
      exact hne (congrArg Prod.fst h2).symm
  have hcj₀g₀ : (c j₀).coeff g₀ ≠ 0 := by
    rcases Finset.mem_biUnion.mp hj₀g₀_mem with ⟨j, _, him⟩
    rcases Finset.mem_image.mp him with ⟨g, hg, heq⟩
    cases heq
    exact Finsupp.mem_support_iff.mp hg
  cases hj₀ : j₀ with
  | inl i₀ => exact lewinGen_li_case1 T c Spairs j₀ g₀ i₀ hj₀ hj₀g₀_mem hj₀g₀_max hcj₀g₀ hcoord_sum
  | inr xb₀ =>
    rcases xb₀ with ⟨x₀, b₀⟩
    by_cases hlast₀ : g₀.toWord.getLast? = some (x₀, false)
    · have hmem_Spairs : ∀ j g, (c j).coeff g ≠ 0 → (j, g) ∈ Spairs := fun j g hne => by
        refine Finset.mem_biUnion.mpr ⟨j, ?_,
          Finset.mem_image.mpr ⟨g, Finsupp.mem_support_iff.mpr hne, rfl⟩⟩
        rw [Finsupp.mem_support_iff]
        intro h0; rw [h0] at hne; exact hne rfl
      exact lewinGen_li_case3 T c Spairs hmem_Spairs j₀ g₀ x₀ b₀ hj₀ hlast₀ hj₀g₀_mem hj₀g₀_max hcj₀g₀ hcoord_sum
    · exact lewinGen_li_case2 T c Spairs j₀ g₀ x₀ b₀ hj₀ hlast₀ hj₀g₀_mem hj₀g₀_max hcj₀g₀ hcoord_sum

end LewinProof

/-- **Lewin's 1969 Schreier Theorem (`K[FreeGroup α]` is a left fir):**
Every left `K[F]`-submodule `T` of `Fin n → K[F]` is a free left `K[F]`-module. -/
theorem freeGroup_submodule_free.{u, v} {K : Type u} {α : Type v} [Field K] {n : ℕ}
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (Fin n → MonoidAlgebra K (FreeGroup α))) :
    ∃ (J : Type v), Nonempty (T ≃ₗ[MonoidAlgebra K (FreeGroup α)]
      (J →₀ MonoidAlgebra K (FreeGroup α))) := by
  classical
  exact ⟨lewinJ T, ⟨(Module.Basis.mk (lewinGen_li T) (lewinGen_span T)).repr⟩⟩

end LewinFir

end JaikinZapirain2403
