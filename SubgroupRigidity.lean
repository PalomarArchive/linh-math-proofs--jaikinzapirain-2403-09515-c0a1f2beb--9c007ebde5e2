module

public import MalcevUniversal
public import Mathlib.LinearAlgebra.Finsupp.SumProd
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# SubgroupRigidity: the Malcev–Neumann subgroup rigidity criterion (Proposition 3)

For a free group `F`, a field `K`, a division `K[F]`-ring `𝒟 ⊆ 𝓜 = K((F, ≺))` and a subgroup
`H ≤ F`, put `I = I_{K[F]}`, `L = ^F I_{K[H]}` and `T = ker(I → I/L → 𝒟 ⊗_R (I/L))`.

* Part 1 — the diagonal left `K[F]`-action on tensor products over `K`.
* Part 2 — Fell-type absorption: `𝓜 ⊗_K 𝓜` (diagonal action) is `𝒟`-torsion-free, via the
  orbit-slice functionals `Ψ` (point separation in Proposition 3).
* Part 3 — Dedekind's lemma: distinct group-like elements of a coalgebra are linearly independent.
* Part 4 — the coproduct `f = (π_T ⊗ π_T) ∘ Δ` vanishes on `T`, so `V = R/T` is a coalgebra whose
  group-likes are the cosets `gU`; hence `T = ^F I_{K[U]}` for `U = {g : g - 1 ∈ T} ⊇ H`
  (`torsionPreimage_eq_relAugSubmodule`).
-/

@[expose] public section

namespace JaikinZapirain2403

open scoped TensorProduct

/-! ### Part 1: Diagonal Left `K[F]`-Action on Tensor Products over `K` -/

section DiagTensor

variable (K α : Type*) [Field K]

/-- Left action of a single group element `g : FreeGroup α` on a `K[F]`-module `X` as a `K`-linear map. -/
noncomputable def groupActionLin {X : Type*} [AddCommGroup X]
    [Module (MonoidAlgebra K (FreeGroup α)) X] [Module K X]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) X] (g : FreeGroup α) : X →ₗ[K] X where
  toFun x := MonoidAlgebra.single g (1 : K) • x
  map_add' x y := smul_add _ x y
  map_smul' c x := by
    simp only [RingHom.id_apply]
    have h1 : ∀ y : X, MonoidAlgebra.single (1 : FreeGroup α) c • y = c • y := fun y => by
      have hc : MonoidAlgebra.single (1 : FreeGroup α) c = c • (1 : MonoidAlgebra K (FreeGroup α)) := by
        rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hc, smul_assoc, one_smul]
    rw [← h1 x, ← h1, smul_smul, smul_smul, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, mul_one, one_mul, mul_one, one_mul]

/-- Diagonal group homomorphism `FreeGroup α →* Module.End K (X ⊗[K] Y)`. -/
noncomputable def diagGroupHom {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module (MonoidAlgebra K (FreeGroup α)) X] [Module K X]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) X]
    [Module (MonoidAlgebra K (FreeGroup α)) Y] [Module K Y]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) Y] :
    FreeGroup α →* Module.End K (X ⊗[K] Y) where
  toFun g := TensorProduct.map (groupActionLin K α g) (groupActionLin K α g)
  map_one' := by
    apply TensorProduct.ext'
    intro x y
    simp only [TensorProduct.map_tmul, groupActionLin, LinearMap.coe_mk, AddHom.coe_mk,
      ← MonoidAlgebra.one_def, one_smul, Module.End.one_apply]
  map_mul' g₁ g₂ := by
    apply TensorProduct.ext'
    intro x y
    simp only [TensorProduct.map_tmul, Module.End.mul_apply, groupActionLin, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [smul_smul, smul_smul, MonoidAlgebra.single_mul_single, mul_one]

/-- Diagonal ring homomorphism `K[FreeGroup α] →+* Module.End K (X ⊗[K] Y)`. -/
noncomputable def diagRingHom {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module (MonoidAlgebra K (FreeGroup α)) X] [Module K X]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) X]
    [Module (MonoidAlgebra K (FreeGroup α)) Y] [Module K Y]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) Y] :
    MonoidAlgebra K (FreeGroup α) →+* Module.End K (X ⊗[K] Y) :=
  MonoidAlgebra.liftNCRingHom (algebraMap K (Module.End K (X ⊗[K] Y)))
    (diagGroupHom K α) (fun c g => Algebra.commutes c (diagGroupHom K α g))

end DiagTensor

section DiagTensorStruct

variable {K α : Type*} [Field K]

/-- Wrapper type for `X ⊗[K] Y` equipped with the unique diagonal left `K[FreeGroup α]`-module
structure (avoiding any diamond with Mathlib's `TensorProduct.leftModule`). -/
structure DiagTensor (K : Type*) (X Y : Type*) [Field K]
    [AddCommGroup X] [AddCommGroup Y] [Module K X] [Module K Y] where
  val : X ⊗[K] Y

lemma DiagTensor.ext {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module K X] [Module K Y]
    {a b : DiagTensor K X Y} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg DiagTensor.mk h

instance instZeroDiagTensor {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module K X] [Module K Y] : Zero (DiagTensor K X Y) := ⟨⟨0⟩⟩

instance instAddDiagTensor {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module K X] [Module K Y] : Add (DiagTensor K X Y) := ⟨fun a b => ⟨a.val + b.val⟩⟩

instance instNegDiagTensor {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module K X] [Module K Y] : Neg (DiagTensor K X Y) := ⟨fun a => ⟨-a.val⟩⟩

instance instAddCommGroupDiagTensor {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module K X] [Module K Y] : AddCommGroup (DiagTensor K X Y) where
  add_assoc a b c := DiagTensor.ext (add_assoc a.val b.val c.val)
  zero_add a := DiagTensor.ext (zero_add a.val)
  add_zero a := DiagTensor.ext (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := DiagTensor.ext (neg_add_cancel a.val)
  add_comm a b := DiagTensor.ext (add_comm a.val b.val)

instance instSMulKDiagTensor {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module K X] [Module K Y] : SMul K (DiagTensor K X Y) := ⟨fun c a => ⟨c • a.val⟩⟩

instance instModuleKDiagTensor {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module K X] [Module K Y] : Module K (DiagTensor K X Y) where
  one_smul a := DiagTensor.ext (one_smul K a.val)
  mul_smul c₁ c₂ a := DiagTensor.ext (mul_smul c₁ c₂ a.val)
  smul_zero c := DiagTensor.ext (smul_zero c)
  smul_add c a b := DiagTensor.ext (smul_add c a.val b.val)
  add_smul c₁ c₂ a := DiagTensor.ext (add_smul c₁ c₂ a.val)
  zero_smul a := DiagTensor.ext (zero_smul K a.val)

noncomputable instance instSMulRDiagTensor {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module (MonoidAlgebra K (FreeGroup α)) X] [Module K X]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) X]
    [Module (MonoidAlgebra K (FreeGroup α)) Y] [Module K Y]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) Y] :
    SMul (MonoidAlgebra K (FreeGroup α)) (DiagTensor K X Y) :=
  ⟨fun r a => ⟨diagRingHom K α (X := X) (Y := Y) r a.val⟩⟩

noncomputable instance instModuleRDiagTensor {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module (MonoidAlgebra K (FreeGroup α)) X] [Module K X]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) X]
    [Module (MonoidAlgebra K (FreeGroup α)) Y] [Module K Y]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) Y] :
    Module (MonoidAlgebra K (FreeGroup α)) (DiagTensor K X Y) where
  one_smul a := DiagTensor.ext (by change diagRingHom K α 1 a.val = a.val; rw [map_one]; rfl)
  mul_smul r₁ r₂ a := DiagTensor.ext (by
    change diagRingHom K α (r₁ * r₂) a.val = diagRingHom K α r₁ (diagRingHom K α r₂ a.val)
    rw [map_mul]; rfl)
  smul_zero r := DiagTensor.ext (map_zero _)
  smul_add r a b := DiagTensor.ext (map_add _ a.val b.val)
  add_smul r₁ r₂ a := DiagTensor.ext (by
    change diagRingHom K α (r₁ + r₂) a.val = diagRingHom K α r₁ a.val + diagRingHom K α r₂ a.val
    rw [map_add]; rfl)
  zero_smul a := DiagTensor.ext (by
    change diagRingHom K α 0 a.val = 0; rw [map_zero]; rfl)

end DiagTensorStruct

section DiagTensorMaps

variable (K α : Type*) [Field K]

lemma diagRingHom_single_tmul {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module (MonoidAlgebra K (FreeGroup α)) X] [Module K X]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) X]
    [Module (MonoidAlgebra K (FreeGroup α)) Y] [Module K Y]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) Y]
    (g : FreeGroup α) (c : K) (x : X) (y : Y) :
    diagRingHom K α (X := X) (Y := Y) (MonoidAlgebra.single g c) (x ⊗ₜ[K] y) =
      c • ((MonoidAlgebra.single g (1 : K) • x) ⊗ₜ[K] (MonoidAlgebra.single g (1 : K) • y)) := by
  simp [diagRingHom, MonoidAlgebra.liftNCRingHom_single, diagGroupHom, groupActionLin,
    Algebra.algebraMap_eq_smul_one]

/-- `TensorProduct.map` of two `K[F]`-linear maps is `K[F]`-linear on `DiagTensor`. -/
noncomputable def diagTensorMap {X₁ Y₁ X₂ Y₂ : Type*}
    [AddCommGroup X₁] [AddCommGroup Y₁] [AddCommGroup X₂] [AddCommGroup Y₂]
    [Module (MonoidAlgebra K (FreeGroup α)) X₁] [Module K X₁]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) X₁]
    [Module (MonoidAlgebra K (FreeGroup α)) Y₁] [Module K Y₁]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) Y₁]
    [Module (MonoidAlgebra K (FreeGroup α)) X₂] [Module K X₂]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) X₂]
    [Module (MonoidAlgebra K (FreeGroup α)) Y₂] [Module K Y₂]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) Y₂]
    (f₁ : X₁ →ₗ[MonoidAlgebra K (FreeGroup α)] X₂)
    (f₂ : Y₁ →ₗ[MonoidAlgebra K (FreeGroup α)] Y₂) :
    DiagTensor K X₁ Y₁ →ₗ[MonoidAlgebra K (FreeGroup α)] DiagTensor K X₂ Y₂ :=
  let tmap := TensorProduct.map (f₁.restrictScalars K) (f₂.restrictScalars K)
  { toFun := fun z => ⟨tmap z.val⟩
    map_add' := fun z₁ z₂ => DiagTensor.ext (tmap.map_add z₁.val z₂.val)
    map_smul' := fun r z => by
      rcases z with ⟨z⟩
      apply DiagTensor.ext
      change tmap (diagRingHom K α r z) = diagRingHom K α r (tmap z)
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add r₁ r₂ ih₁ ih₂ =>
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ih₁, ih₂]
      | single g c =>
        induction z using TensorProduct.inductionOn with
        | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
        | tmul x y =>
          rw [diagRingHom_single_tmul, map_smul]
          change c • (f₁ (MonoidAlgebra.single g (1 : K) • x) ⊗ₜ[K]
            f₂ (MonoidAlgebra.single g (1 : K) • y)) =
            diagRingHom K α (MonoidAlgebra.single g c) (f₁ x ⊗ₜ[K] f₂ y)
          rw [diagRingHom_single_tmul, map_smul, map_smul] }

/-- Over a field `K`, the tensor product of two injective `K`-linear maps is injective. -/
lemma tensorProduct_map_injective {X₁ Y₁ X₂ Y₂ : Type*}
    [AddCommGroup X₁] [AddCommGroup Y₁] [AddCommGroup X₂] [AddCommGroup Y₂]
    [Module K X₁] [Module K Y₁] [Module K X₂] [Module K Y₂]
    (f₁ : X₁ →ₗ[K] X₂) (f₂ : Y₁ →ₗ[K] Y₂)
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    Function.Injective (TensorProduct.map f₁ f₂) := by
  obtain ⟨r₁, hr₁⟩ := f₁.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf₁)
  obtain ⟨r₂, hr₂⟩ := f₂.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf₂)
  have hcomp : (TensorProduct.map r₁ r₂).comp (TensorProduct.map f₁ f₂) = LinearMap.id := by
    rw [← TensorProduct.map_comp, hr₁, hr₂, TensorProduct.map_id]
  exact Function.LeftInverse.injective (fun z => congrArg (fun L => L z) hcomp)

end DiagTensorMaps

/-! ### Part 2: Fell-Type Absorption — `MN ⊗[K] MN` Is `D`-Torsion-Free via `Φ_h` -/

section Step2

variable (K α : Type*) [Field K]

noncomputable local instance : Module K (MNSeries K (OrderedFreeGroup α)) := mnModuleK K (OrderedFreeGroup α)
noncomputable local instance : Module (MonoidAlgebra K (FreeGroup α)) (MNSeries K (OrderedFreeGroup α)) := mnModuleR K α
noncomputable local instance : IsScalarTower K (MonoidAlgebra K (FreeGroup α)) (MNSeries K (OrderedFreeGroup α)) := mnScalarTower K α

/-- For fixed `h : OrderedFreeGroup α`, the shifted Hadamard product
`Φ_h(a ⊗ b) = ∑_g a_g b_{gh} g : MN ⊗[K] MN →ₗ[K] MN`. -/
noncomputable def orbitSlice (h : OrderedFreeGroup α) :
    (MNSeries K (OrderedFreeGroup α) ⊗[K] MNSeries K (OrderedFreeGroup α)) →ₗ[K]
      MNSeries K (OrderedFreeGroup α) :=
  let bil : MNSeries K (OrderedFreeGroup α) →ₗ[K]
      MNSeries K (OrderedFreeGroup α) →ₗ[K] MNSeries K (OrderedFreeGroup α) :=
    { toFun := fun a =>
        { toFun := fun b =>
            ⟨fun g => a.coeff g * b.coeff (g * h),
             a.isWF_support.mono (fun g hg => left_ne_zero_of_mul hg)⟩
          map_add' := fun b₁ b₂ => by ext g; exact mul_add _ _ _
          map_smul' := fun c b => by
            ext g
            change a.coeff g * (MNSeries.single (1 : OrderedFreeGroup α) c * b).coeff (g * h) =
              (MNSeries.single (1 : OrderedFreeGroup α) c *
                (⟨fun g => a.coeff g * b.coeff (g * h),
                  a.isWF_support.mono (fun g hg => left_ne_zero_of_mul hg)⟩ :
                  MNSeries K (OrderedFreeGroup α))).coeff g
            rw [MNSeries.coeff_single_mul, MNSeries.coeff_single_mul, inv_one, one_mul, one_mul]
            ring }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => by ext g; exact add_mul _ _ _
      map_smul' := fun c a => LinearMap.ext fun b => by
        ext g
        change (MNSeries.single (1 : OrderedFreeGroup α) c * a).coeff g * b.coeff (g * h) =
          (MNSeries.single (1 : OrderedFreeGroup α) c *
            (⟨fun g => a.coeff g * b.coeff (g * h),
              a.isWF_support.mono (fun g hg => left_ne_zero_of_mul hg)⟩ :
              MNSeries K (OrderedFreeGroup α))).coeff g
        rw [MNSeries.coeff_single_mul, MNSeries.coeff_single_mul, inv_one, one_mul]
        ring }
  TensorProduct.lift bil

lemma orbitSlice_tmul (h : OrderedFreeGroup α) (a b : MNSeries K (OrderedFreeGroup α))
    (g : OrderedFreeGroup α) :
    (orbitSlice K α h (a ⊗ₜ[K] b)).coeff g = a.coeff g * b.coeff (g * h) := rfl

lemma orbitSlice_smul_R (h : OrderedFreeGroup α)
    (r : MonoidAlgebra K (FreeGroup α))
    (z : MNSeries K (OrderedFreeGroup α) ⊗[K] MNSeries K (OrderedFreeGroup α)) :
    orbitSlice K α h (diagRingHom K α r z) = r • orbitSlice K α h z := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r₁ r₂ ih₁ ih₂ =>
    rw [map_add, LinearMap.add_apply, map_add, add_smul, ih₁, ih₂]
  | single x c =>
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, map_add, smul_add, ih₁, ih₂]
    | tmul a b =>
      rw [diagRingHom_single_tmul, map_smul]
      ext g
      change (MNSeries.single (1 : OrderedFreeGroup α) c * orbitSlice K α h
        ((MNSeries.ofFreeGroupAlgebra K α (MonoidAlgebra.single x (1 : K)) * a) ⊗ₜ[K]
         (MNSeries.ofFreeGroupAlgebra K α (MonoidAlgebra.single x (1 : K)) * b))).coeff g =
        (MNSeries.ofFreeGroupAlgebra K α (MonoidAlgebra.single x c) * orbitSlice K α h (a ⊗ₜ[K] b)).coeff g
      rw [MNSeries.ofFreeGroupAlgebra_single, MNSeries.ofFreeGroupAlgebra_single,
        MNSeries.coeff_single_mul, inv_one, one_mul, orbitSlice_tmul,
        MNSeries.coeff_single_mul, MNSeries.coeff_single_mul, one_mul, one_mul,
        MNSeries.coeff_single_mul, orbitSlice_tmul, mul_assoc]

/-- Point separation of `{Φ_h}_{h ∈ F}` on `MN ⊗[K] MN`. -/
lemma orbitSlice_separates
    (z : MNSeries K (OrderedFreeGroup α) ⊗[K] MNSeries K (OrderedFreeGroup α))
    (hz : ∀ h : OrderedFreeGroup α, orbitSlice K α h z = 0) : z = 0 := by
  let M := MNSeries K (OrderedFreeGroup α)
  let bM := Module.Basis.ofVectorSpace K M
  -- Express `z = ∑ i ∈ w.support, bM i ⊗ₜ w i` via `eL : M ⊗[K] M ≃ₗ[K] (_ →₀ M)`
  let eL_to : (M ⊗[K] M) →ₗ[K] (_ →₀ M) :=
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun b => (bM.repr a).mapRange (fun c => c • b) (by simp)
            map_add' := fun b₁ b₂ => Finsupp.ext fun i => by simp [smul_add]
            map_smul' := fun c b => Finsupp.ext fun i => by
              simp only [Finsupp.mapRange_apply, Finsupp.coe_smul, Pi.smul_apply, RingHom.id_apply]
              exact smul_comm _ _ _ }
        map_add' := fun a₁ a₂ => LinearMap.ext fun b => Finsupp.ext fun i => by simp [add_smul]
        map_smul' := fun c a => LinearMap.ext fun b => Finsupp.ext fun i => by simp [mul_smul] }
  let eL_inv : (_ →₀ M) →ₗ[K] (M ⊗[K] M) :=
    Finsupp.lsum K fun i => TensorProduct.mk K M M (bM i)
  have hinv_to : ∀ u : M ⊗[K] M, eL_inv (eL_to u) = u := by
    intro u
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | tmul a b =>
      change Finsupp.lsum K (fun i => TensorProduct.mk K M M (bM i))
        ((bM.repr a).mapRange (fun c => c • b) (by simp)) = a ⊗ₜ[K] b
      rw [Finsupp.lsum_apply, Finsupp.sum_mapRange_index (by intro _; simp)]
      simp only [TensorProduct.mk_apply]
      have h1 : (bM.repr a).sum (fun i c => bM i ⊗ₜ[K] (c • b)) =
          ((bM.repr a).sum (fun i c => c • bM i)) ⊗ₜ[K] b := by
        rw [Finsupp.sum, Finsupp.sum, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rw [h1, ← Finsupp.linearCombination_apply, bM.linearCombination_repr]
  set w := eL_to z
  have hz_sum : z = ∑ i ∈ w.support, bM i ⊗ₜ[K] w i := by
    have h1 := (hinv_to z).symm
    simpa [w, eL_inv, Finsupp.lsum_apply, Finsupp.sum] using h1
  suffices hw : w = 0 by rw [hz_sum, hw, Finsupp.support_zero, Finset.sum_empty]
  refine Finsupp.ext fun i₀ => ?_
  rw [Finsupp.zero_apply]
  ext y
  rw [MNSeries.coeff_zero]
  by_cases hi₀ : i₀ ∈ w.support
  · have hlin0 : ∑ i ∈ w.support, (w i).coeff y • bM i = 0 := by
      ext g
      have hsum_c : ∀ (S : Finset (Module.Basis.ofVectorSpaceIndex K M))
          (F : Module.Basis.ofVectorSpaceIndex K M → M),
          (∑ i ∈ S, F i).coeff g = ∑ i ∈ S, (F i).coeff g := by
        intro S F
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, MNSeries.coeff_add, ih]
      rw [hsum_c, MNSeries.coeff_zero]
      have h0 := congrArg (fun f => f.coeff g) (hz (g⁻¹ * y))
      rw [hz_sum, map_sum, hsum_c, MNSeries.coeff_zero] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [orbitSlice_tmul, mul_inv_cancel_left]
      change (MNSeries.single (1 : OrderedFreeGroup α) ((w i).coeff y) * bM i).coeff g = _
      rw [MNSeries.coeff_single_mul, inv_one, one_mul, mul_comm]
    have hli := Fintype.linearIndependent_iff.mp (bM.linearIndependent.comp (Subtype.val : w.support → _) Subtype.val_injective)
    have hsum_sub : ∑ i : w.support, (w i.1).coeff y • bM i.1 = 0 := by
      rw [← Finset.sum_attach w.support (fun i => (w i).coeff y • bM i)] at hlin0
      exact hlin0
    exact hli (fun i : w.support => (w i.1).coeff y) hsum_sub ⟨i₀, hi₀⟩
  · rw [Finsupp.notMem_support_iff.mp hi₀, MNSeries.coeff_zero]

/-- **Fell-type absorption (Proposition 3)**: Given a `K[F]`-ring embedding `θ : D →+* MN`, the diagonal left
`K[F]`-module `MN ⊗[K] MN` is `D`-torsion-free! -/
theorem torSubmodule_MN_tensor_eq_bot {D : Type*} [DivisionRing D]
    (φ : MonoidAlgebra K (FreeGroup α) →+* D)
    (θ : D →+* MNSeries K (OrderedFreeGroup α))
    (hθ : θ.comp φ = MNSeries.ofFreeGroupAlgebra K α) :
    torSubmodule φ (DiagTensor K (MNSeries K (OrderedFreeGroup α)) (MNSeries K (OrderedFreeGroup α))) = ⊥ := by
  rw [torSubmodule_eq_bot_iff_forall_hom]
  intro z hz
  have hz_val : z.val ≠ 0 := fun h0 => hz (DiagTensor.ext h0)
  have hex_h : ∃ h : OrderedFreeGroup α, orbitSlice K α h z.val ≠ 0 := by
    by_contra hall; push Not at hall; exact hz_val (orbitSlice_separates K α z.val hall)
  obtain ⟨h, hh⟩ := hex_h
  -- Left `D`-vector space structure on `MN` via `θ`
  let : Module D (MNSeries K (OrderedFreeGroup α)) :=
    Module.compHom (MNSeries K (OrderedFreeGroup α)) θ
  let bD := Module.Basis.ofVectorSpace D (MNSeries K (OrderedFreeGroup α))
  have hrepr : bD.repr (orbitSlice K α h z.val) ≠ 0 := fun h0 =>
    hh (bD.repr.injective (by rw [h0, map_zero]))
  obtain ⟨i₀, hi₀⟩ : ∃ i, bD.repr (orbitSlice K α h z.val) i ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hrepr (Finsupp.ext hnone)
  let lam : MNSeries K (OrderedFreeGroup α) →ₗ[D] D := bD.coord i₀
  let sliceHom : DiagTensor K (MNSeries K (OrderedFreeGroup α)) (MNSeries K (OrderedFreeGroup α)) →+ D :=
    { toFun := fun w => lam (orbitSlice K α h w.val)
      map_zero' := by change lam (orbitSlice K α h 0) = 0; simp
      map_add' := fun w₁ w₂ => by
        change lam (orbitSlice K α h (w₁.val + w₂.val)) = _
        rw [map_add, map_add] }
  refine ⟨sliceHom, ?_, hi₀⟩
  intro r w
  change lam (orbitSlice K α h (diagRingHom K α r w.val)) = φ r * lam (orbitSlice K α h w.val)
  rw [orbitSlice_smul_R K α h r w.val]
  have hsmul : r • orbitSlice K α h w.val = (φ r) • orbitSlice K α h w.val := by
    change MNSeries.ofFreeGroupAlgebra K α r * orbitSlice K α h w.val =
      θ (φ r) * orbitSlice K α h w.val
    rw [← RingHom.comp_apply, hθ]
  rw [hsmul, map_smul, smul_eq_mul]

/-- Canonical evaluation map `(ι → MN) ⊗[K] (ι → MN) →ₗ[K] (ι × ι → MN ⊗[K] MN)`. -/
noncomputable def diagTensorPiEval (ι : Type*) :
    ((ι → MNSeries K (OrderedFreeGroup α)) ⊗[K] (ι → MNSeries K (OrderedFreeGroup α))) →ₗ[K]
      (ι × ι → MNSeries K (OrderedFreeGroup α) ⊗[K] MNSeries K (OrderedFreeGroup α)) :=
  let mkG (f : ι → MNSeries K (OrderedFreeGroup α)) :
      (ι → MNSeries K (OrderedFreeGroup α)) →ₗ[K]
      (ι × ι → MNSeries K (OrderedFreeGroup α) ⊗[K] MNSeries K (OrderedFreeGroup α)) :=
    { toFun := fun g p => f p.1 ⊗ₜ[K] g p.2
      map_add' := fun g₁ g₂ => funext fun p => TensorProduct.tmul_add _ _ _
      map_smul' := fun c g => funext fun p => by
        change f p.1 ⊗ₜ[K] (c • g p.2) = c • (f p.1 ⊗ₜ[K] g p.2)
        exact TensorProduct.tmul_smul _ _ _ }
  let bil : (ι → MNSeries K (OrderedFreeGroup α)) →ₗ[K]
      (ι → MNSeries K (OrderedFreeGroup α)) →ₗ[K]
      (ι × ι → MNSeries K (OrderedFreeGroup α) ⊗[K] MNSeries K (OrderedFreeGroup α)) :=
    { toFun := mkG
      map_add' := fun f₁ f₂ => LinearMap.ext fun g => funext fun p => TensorProduct.add_tmul _ _ _
      map_smul' := fun c f => LinearMap.ext fun g => funext fun p => by
        change (c • f p.1) ⊗ₜ[K] g p.2 = c • (f p.1 ⊗ₜ[K] g p.2)
        exact (TensorProduct.smul_tmul' _ _ _).symm }
  TensorProduct.lift bil

private lemma diagTensorPiEval_tmul {ι : Type*}
    (f g : ι → MNSeries K (OrderedFreeGroup α)) (p : ι × ι) :
    diagTensorPiEval K α ι (f ⊗ₜ[K] g) p = f p.1 ⊗ₜ[K] g p.2 := by
  simp [diagTensorPiEval]

/-- Any `K`-tensor product `(ι → MN) ⊗[K] (ι → MN)` embeds `R`-linearly into `(ι × ι) → (MN ⊗[K] MN)`,
and hence is `D`-torsion-free! -/
lemma diagTensor_pi_MN_embed_injective {ι : Type*} :
    Function.Injective (diagTensorPiEval K α ι) := by
  let M := MNSeries K (OrderedFreeGroup α)
  let bF := Module.Basis.ofVectorSpace K (ι → M)
  let eL_to : ((ι → M) ⊗[K] (ι → M)) →ₗ[K] (_ →₀ (ι → M)) :=
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun b => (bF.repr a).mapRange (fun c => c • b) (by simp)
            map_add' := fun b₁ b₂ => Finsupp.ext fun k => by simp [smul_add]
            map_smul' := fun c b => Finsupp.ext fun k => by
              simp only [Finsupp.mapRange_apply, Finsupp.coe_smul, Pi.smul_apply, RingHom.id_apply]
              exact smul_comm _ _ _ }
        map_add' := fun a₁ a₂ => LinearMap.ext fun b => Finsupp.ext fun k => by simp [add_smul]
        map_smul' := fun c a => LinearMap.ext fun b => Finsupp.ext fun k => by simp [mul_smul] }
  let eL_inv : (_ →₀ (ι → M)) →ₗ[K] ((ι → M) ⊗[K] (ι → M)) :=
    Finsupp.lsum K fun k => TensorProduct.mk K (ι → M) (ι → M) (bF k)
  have hinv_to : ∀ u : (ι → M) ⊗[K] (ι → M), eL_inv (eL_to u) = u := by
    intro u
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | tmul a b =>
      change Finsupp.lsum K (fun k => TensorProduct.mk K (ι → M) (ι → M) (bF k))
        ((bF.repr a).mapRange (fun c => c • b) (by simp)) = a ⊗ₜ[K] b
      rw [Finsupp.lsum_apply, Finsupp.sum_mapRange_index (by intro _; simp)]
      simp only [TensorProduct.mk_apply]
      have h1 : (bF.repr a).sum (fun k c => bF k ⊗ₜ[K] (c • b)) =
          ((bF.repr a).sum (fun k c => c • bF k)) ⊗ₜ[K] b := by
        rw [Finsupp.sum, Finsupp.sum, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rw [h1, ← Finsupp.linearCombination_apply, bF.linearCombination_repr]
  rw [injective_iff_map_eq_zero]
  intro z hz
  set w := eL_to z
  have hz_sum : z = ∑ k ∈ w.support, bF k ⊗ₜ[K] w k := by
    have h1 := (hinv_to z).symm
    simpa [w, eL_inv, Finsupp.lsum_apply, Finsupp.sum] using h1
  suffices hw : w = 0 by rw [hz_sum, hw, Finsupp.support_zero, Finset.sum_empty]
  refine Finsupp.ext fun k₀ => ?_
  rw [Finsupp.zero_apply]
  refine funext fun j => ?_
  by_cases hk₀ : k₀ ∈ w.support
  · -- Show `w k₀ j = 0` by testing every `K`-linear functional `μ : M →ₗ[K] K`
    let bM := Module.Basis.ofVectorSpace K M
    apply bM.repr.injective
    rw [Pi.zero_apply, map_zero]
    ext m
    rw [Finsupp.zero_apply]
    let μ : M →ₗ[K] K := bM.coord m
    let proj : (M ⊗[K] M) →ₗ[K] M :=
      TensorProduct.lift
        { toFun := fun a =>
            { toFun := fun b => μ b • a
              map_add' := fun b₁ b₂ => by simp [add_smul]
              map_smul' := fun c b => by simp [mul_smul] }
          map_add' := fun a₁ a₂ => LinearMap.ext fun b => by simp [smul_add]
          map_smul' := fun c a => LinearMap.ext fun b => by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
            exact smul_comm _ _ _ }
    have hlin0 : ∑ k ∈ w.support, μ (w k j) • bF k = 0 := by
      refine funext fun i => ?_
      have h0 : (∑ k ∈ w.support, bF k i ⊗ₜ[K] w k j) = 0 := by
        have hzij := congrArg (fun F => F (i, j)) hz
        rw [hz_sum, map_sum, Finset.sum_apply, Pi.zero_apply] at hzij
        simp_rw [diagTensorPiEval_tmul] at hzij
        exact hzij
      have hp := congrArg proj h0
      rw [map_sum, map_zero] at hp
      simpa [proj, Finset.sum_apply] using hp
    have hli := Fintype.linearIndependent_iff.mp
      (bF.linearIndependent.comp (Subtype.val : w.support → _) Subtype.val_injective)
    have hsum_sub : ∑ k : w.support, μ (w k.1 j) • bF k.1 = 0 := by
      rw [← Finset.sum_attach w.support (fun k => μ (w k j) • bF k)] at hlin0
      exact hlin0
    exact hli (fun k : w.support => μ (w k.1 j)) hsum_sub ⟨k₀, hk₀⟩
  · rw [Finsupp.notMem_support_iff.mp hk₀]

end Step2

/-! ### Part 3: Step 6 — Dedekind's Lemma for Group-Like Elements (Any Field `K`) -/

section DedekindCoalgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Dedekind's Lemma for Group-Like Elements (Sweedler 1969, Prop. 3.2.1):**
In any vector space `V` over any field `K` equipped with a `K`-linear map `Δ : V →ₗ[K] V ⊗[K] V`,
any finite set of pairwise distinct nonzero elements `v` satisfying `Δ v = v ⊗ₜ v` is
`K`-linearly independent! -/
lemma linearIndependent_grouplike (Δ : V →ₗ[K] (V ⊗[K] V))
    (S : Finset V) (hne0 : ∀ v ∈ S, v ≠ 0) (hgl : ∀ v ∈ S, Δ v = v ⊗ₜ[K] v) :
    LinearIndependent K (Subtype.val : S → V) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Fintype.linearIndependent_iff]
    intro _ _ x
    exact (Finset.notMem_empty x.1 x.2).elim
  | @insert v₀ S hv₀ ih =>
    have hS_li : LinearIndependent K (Subtype.val : S → V) :=
      ih (fun v hv => hne0 v (Finset.mem_insert_of_mem hv))
        (fun v hv => hgl v (Finset.mem_insert_of_mem hv))
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- First show `c ⟨v₀, _⟩ = 0`!
    have hc0 : c ⟨v₀, Finset.mem_insert_self v₀ S⟩ = 0 := by
      by_contra hne
      let c₀ := c ⟨v₀, Finset.mem_insert_self v₀ S⟩
      -- Write `v₀ = ∑_{v ∈ S} d v • v` where `d v = -(c₀⁻¹ * c v)`
      let d : S → K := fun v => -(c₀⁻¹ * c ⟨v.1, Finset.mem_insert_of_mem v.2⟩)
      have hv0_eq : v₀ = ∑ v : S, d v • v.1 := by
        let cExt : V → K := fun v => if hv : v ∈ insert v₀ S then c ⟨v, hv⟩ else 0
        have hsum_ins : ∑ x : (insert v₀ S : Finset V), c x • x.1 =
            c ⟨v₀, Finset.mem_insert_self v₀ S⟩ • v₀ +
            ∑ v : S, c ⟨v.1, Finset.mem_insert_of_mem v.2⟩ • v.1 := by
          have h1 : ∑ x : (insert v₀ S : Finset V), c x • x.1 =
              ∑ v ∈ insert v₀ S, cExt v • v := by
            rw [← Finset.sum_attach (insert v₀ S) (fun v => cExt v • v)]
            refine Finset.sum_congr rfl fun x _ => by dsimp only [cExt]; rw [dif_pos x.2]
          rw [h1, Finset.sum_insert hv₀]
          congr 1
          · simp [cExt]
          · rw [← Finset.sum_attach S (fun v => cExt v • v)]
            refine Finset.sum_congr rfl fun v _ => by
              dsimp only [cExt]; rw [dif_pos (Finset.mem_insert_of_mem v.2)]
        rw [hsum_ins] at hc
        have hmul := congrArg (fun u : V => c₀⁻¹ • u) hc
        rw [smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero, Finset.smul_sum] at hmul
        have hneg := eq_neg_of_add_eq_zero_left hmul
        rw [hneg, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => by simp [d, smul_smul]
      -- Apply `Δ` to `v₀ = ∑ v : S, d v • v.1`:
      have hrel : ∑ v : S, v.1 ⊗ₜ[K] (d v • (v₀ - v.1)) = 0 := by
        have h1 : Δ v₀ = ∑ v : S, v.1 ⊗ₜ[K] (d v • v.1) := by
          conv_lhs => rw [hv0_eq]
          rw [map_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [map_smul, hgl v.1 (Finset.mem_insert_of_mem v.2), ← TensorProduct.tmul_smul]
        have h2 : Δ v₀ = ∑ v : S, v.1 ⊗ₜ[K] (d v • v₀) := by
          rw [hgl v₀ (Finset.mem_insert_self v₀ S)]
          conv_lhs => rw [hv0_eq]
          rw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [TensorProduct.smul_tmul, ← hv0_eq]
        have hdiff : (∑ v : S, v.1 ⊗ₜ[K] (d v • v₀)) - (∑ v : S, v.1 ⊗ₜ[K] (d v • v.1)) = 0 := by
          rw [← h2, ← h1, sub_self]
        rw [← Finset.sum_sub_distrib] at hdiff
        convert hdiff using 2 with v
        rw [smul_sub, TensorProduct.tmul_sub]
      -- Since `S` is linearly independent over `K`, every `d v • (v₀ - v.1) = 0`!
      have hall0 : ∀ v : S, d v = 0 := by
        intro v
        by_contra hdv
        -- Build a `K`-linear functional `λ : V →ₗ[K] K` with `λ v.1 = 1` and `λ w.1 = 0` for `w ≠ v`!
        let W := Submodule.span K (Set.range (Subtype.val : S → V))
        let bW : Module.Basis S K W := Module.Basis.span hS_li
        let fW : W →ₗ[K] K := bW.coord v
        obtain ⟨ret, hret⟩ := W.subtype.exists_leftInverse_of_injective
          (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
        let lam : V →ₗ[K] K := fW.comp ret
        have hlam_self : lam v.1 = 1 := by
          have : ret (W.subtype (bW v)) = bW v := congrArg (fun L => L (bW v)) hret
          have hbv : (W.subtype (bW v) : V) = v.1 := by
            change (bW v : V) = v.1; rw [Module.Basis.span_apply]
          rw [← hbv]; change fW (ret (W.subtype (bW v))) = 1; rw [this]; simp [fW]
        have hlam_ne : ∀ w : S, w ≠ v → lam w.1 = 0 := fun w hne => by
          have : ret (W.subtype (bW w)) = bW w := congrArg (fun L => L (bW w)) hret
          have hbw : (W.subtype (bW w) : V) = w.1 := by
            change (bW w : V) = w.1; rw [Module.Basis.span_apply]
          rw [← hbw]; change fW (ret (W.subtype (bW w))) = 0; rw [this]
          simp [fW, hne]
        let proj : (V ⊗[K] V) →ₗ[K] V :=
          TensorProduct.lift
            { toFun := fun a =>
                { toFun := fun b => lam a • b
                  map_add' := fun b₁ b₂ => smul_add _ _ _
                  map_smul' := fun c b => smul_comm _ _ _ }
              map_add' := fun a₁ a₂ => LinearMap.ext fun b => by simp [add_smul]
              map_smul' := fun c a => LinearMap.ext fun b => by simp [mul_smul] }
        have h0 := congrArg proj hrel
        rw [map_sum, map_zero] at h0
        have hsingle : ∑ w : S, proj (w.1 ⊗ₜ[K] (d w • (v₀ - w.1))) = d v • (v₀ - v.1) := by
          rw [Finset.sum_eq_single v]
          · change lam v.1 • (d v • (v₀ - v.1)) = _; rw [hlam_self, one_smul]
          · intro w _ hne; change lam w.1 • (d w • (v₀ - w.1)) = 0; rw [hlam_ne w hne, zero_smul]
          · intro hv; exact (hv (Finset.mem_univ v)).elim
        rw [hsingle] at h0
        have hveq : v₀ = v.1 := sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hdv)
        exact hv₀ (hveq ▸ v.2)
      -- Then `v₀ = ∑ v : S, 0 • v.1 = 0`, contradicting `hne0 v₀`!
      have hv0_0 : v₀ = 0 := by rw [hv0_eq]; exact Finset.sum_eq_zero fun v _ => by rw [hall0 v, zero_smul]
      exact hne0 v₀ (Finset.mem_insert_self v₀ S) hv0_0
    -- Now conclude `c x = 0` for all `x : insert v₀ S` using `hS_li`!
    intro x
    by_cases hx : x.1 = v₀
    · have : x = ⟨v₀, Finset.mem_insert_self v₀ S⟩ := Subtype.ext hx
      rw [this]; exact hc0
    · have hxS : x.1 ∈ S := (Finset.mem_insert.mp x.2).resolve_left hx
      have hsumS : ∑ v : S, c ⟨v.1, Finset.mem_insert_of_mem v.2⟩ • v.1 = 0 := by
        let cExt : V → K := fun v => if hv : v ∈ insert v₀ S then c ⟨v, hv⟩ else 0
        have hsum_ins : ∑ x : (insert v₀ S : Finset V), c x • x.1 =
            c ⟨v₀, Finset.mem_insert_self v₀ S⟩ • v₀ +
            ∑ v : S, c ⟨v.1, Finset.mem_insert_of_mem v.2⟩ • v.1 := by
          have h1 : ∑ x : (insert v₀ S : Finset V), c x • x.1 =
              ∑ v ∈ insert v₀ S, cExt v • v := by
            rw [← Finset.sum_attach (insert v₀ S) (fun v => cExt v • v)]
            refine Finset.sum_congr rfl fun x _ => by dsimp only [cExt]; rw [dif_pos x.2]
          rw [h1, Finset.sum_insert hv₀]
          congr 1
          · simp [cExt]
          · rw [← Finset.sum_attach S (fun v => cExt v • v)]
            refine Finset.sum_congr rfl fun v _ => by
              dsimp only [cExt]; rw [dif_pos (Finset.mem_insert_of_mem v.2)]
        rw [hsum_ins, hc0, zero_smul, zero_add] at hc
        exact hc
      exact Fintype.linearIndependent_iff.mp hS_li
        (fun v : S => c ⟨v.1, Finset.mem_insert_of_mem v.2⟩) hsumS ⟨x.1, hxS⟩

end DedekindCoalgebra

/-! ### Part 4: Main Theorem — Free Groups Are `D_{K[F]}`-Subgroup Rigid (All Fields `K`) -/

section MainRigidity

private lemma baseChangeProdEquiv_injective {R D A B : Type*} [Ring R] [DivisionRing D]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (φ : R →+* D) {A' B' : Type*} [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
    (f : A →ₗ[R] A') (g : B →ₗ[R] B')
    (hf : Function.Injective (baseChangeMap φ f))
    (hg : Function.Injective (baseChangeMap φ g)) :
    Function.Injective (baseChangeMap φ (f.prodMap g)) := by
  -- Use projections `fst`, `snd` and inclusions `inl`, `inr`
  have h1 : (baseChangeMap φ (LinearMap.fst R A' B')).comp (baseChangeMap φ (f.prodMap g)) =
      (baseChangeMap φ f).comp (baseChangeMap φ (LinearMap.fst R A B)) := by
    rw [← baseChangeMap_comp, ← baseChangeMap_comp]; rfl
  have h2 : (baseChangeMap φ (LinearMap.snd R A' B')).comp (baseChangeMap φ (f.prodMap g)) =
      (baseChangeMap φ g).comp (baseChangeMap φ (LinearMap.snd R A B)) := by
    rw [← baseChangeMap_comp, ← baseChangeMap_comp]; rfl
  have hsplit : (baseChangeMap φ (LinearMap.inl R A B)).comp (baseChangeMap φ (LinearMap.fst R A B)) +
      (baseChangeMap φ (LinearMap.inr R A B)).comp (baseChangeMap φ (LinearMap.snd R A B)) = LinearMap.id := by
    rw [← baseChangeMap_comp, ← baseChangeMap_comp, ← baseChangeMap_add, ← baseChangeMap_id]
    congr 1
    apply LinearMap.ext; rintro ⟨a, b⟩; simp
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hfst0 : baseChangeMap φ (LinearMap.fst R A B) u = 0 := by
    apply hf
    rw [map_zero, ← LinearMap.comp_apply, ← h1, LinearMap.comp_apply, hu, map_zero]
  have hsnd0 : baseChangeMap φ (LinearMap.snd R A B) u = 0 := by
    apply hg
    rw [map_zero, ← LinearMap.comp_apply, ← h2, LinearMap.comp_apply, hu, map_zero]
  have hid := congrArg (fun L => L u) hsplit
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hfst0, hsnd0,
    map_zero, add_zero] at hid
  exact hid.symm

private lemma baseChangeMap_equiv_injective {R E M N : Type*} [Ring R] [DivisionRing E]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (ψ : R →+* E) (e : M ≃ₗ[R] N) :
    Function.Injective (baseChangeMap ψ e.toLinearMap) :=
  (baseChangeEquiv ψ e).injective

/-- Split `augIdeal K (FreeGroup α) ≃ₗ[R] (S → R) × ({a : α // a ∉ S} →₀ R)` via Fox derivatives. -/
private noncomputable def augSplitEquiv (K α : Type*) [Field K] (S : Finset α) :
    augIdeal K (FreeGroup α) ≃ₗ[MonoidAlgebra K (FreeGroup α)]
      (S → MonoidAlgebra K (FreeGroup α)) × ({a : α // a ∉ S} →₀ MonoidAlgebra K (FreeGroup α)) := by
  classical
  let R := MonoidAlgebra K (FreeGroup α)
  let I := augIdeal K (FreeGroup α)
  let Sc := {a : α // a ∉ S}
  let toF : I →ₗ[R] (S → R) × (Sc →₀ R) :=
    { toFun := fun x => (fun a => augIdealEquivFinsupp K α x a.1,
        Finsupp.subtypeDomain (· ∉ S) (augIdealEquivFinsupp K α x))
      map_add' := fun x y => Prod.ext
        (funext fun a => by simp [map_add])
        (Finsupp.ext fun ⟨a, ha⟩ => by
          change augIdealEquivFinsupp K α (x + y) a =
            augIdealEquivFinsupp K α x a + augIdealEquivFinsupp K α y a
          rw [map_add, Finsupp.add_apply])
      map_smul' := fun r x => Prod.ext
        (funext fun a => by simp [map_smul])
        (Finsupp.ext fun ⟨a, ha⟩ => by
          change augIdealEquivFinsupp K α (r • x) a = r • augIdealEquivFinsupp K α x a
          rw [map_smul, Finsupp.coe_smul, Pi.smul_apply]) }
  let invF : (S → R) × (Sc →₀ R) →ₗ[R] I :=
    { toFun := fun p => (augIdealEquivFinsupp K α).symm
        ((∑ a : S, Finsupp.single a.1 (p.1 a)) + Finsupp.mapDomain Subtype.val p.2)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finsupp.single_add,
          Finset.sum_add_distrib, Finsupp.mapDomain_add, ← map_add]
        congr 1; abel
      map_smul' := fun r p => by
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          ← map_smul, smul_add, Finset.smul_sum, Finsupp.smul_single,
          Finsupp.mapDomain_smul] }
  exact LinearEquiv.ofLinearMap toF invF
    (by
      apply LinearMap.ext; rintro ⟨u, v⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.coe_mk,
        AddHom.coe_mk, LinearEquiv.apply_symm_apply]
      apply Prod.ext
      · refine funext fun ⟨a, ha⟩ => ?_
        simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
        have hmap0 : Finsupp.mapDomain Subtype.val v a = 0 := by
          by_cases hmem : a ∈ (Finsupp.mapDomain Subtype.val v).support
          · rcases Finset.mem_image.mp (Finsupp.mapDomain_support hmem) with ⟨⟨b, hb⟩, _, rfl⟩
            exact (hb ha).elim
          · exact Finsupp.notMem_support_iff.mp hmem
        rw [hmap0, add_zero, Finset.sum_eq_single ⟨a, ha⟩]
        · simp
        · intro b _ hne; have : b.1 ≠ a := fun h => hne (Subtype.ext h); simp [this]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · refine Finsupp.ext fun ⟨a, ha⟩ => ?_
        change ((∑ b : S, Finsupp.single b.1 (u b)) + Finsupp.mapDomain Subtype.val v) a = v ⟨a, ha⟩
        rw [Finsupp.add_apply, Finsupp.finsetSum_apply]
        simp only [Finsupp.single_apply]
        have hsum0 : ∑ b : S, (if b.1 = a then u b else 0) = 0 :=
          Finset.sum_eq_zero fun b _ => by
            have : b.1 ≠ a := fun h => ha (h ▸ b.2)
            simp [this]
        rw [hsum0, zero_add]
        change Finsupp.mapDomain Subtype.val v (⟨a, ha⟩ : Sc).1 = v ⟨a, ha⟩
        exact Finsupp.mapDomain_apply' Set.univ v (Set.subset_univ _)
          Subtype.val_injective.injOn (Set.mem_univ _))
    (by
      apply LinearMap.ext; intro x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.coe_mk,
        AddHom.coe_mk]
      apply (augIdealEquivFinsupp K α).injective
      rw [LinearEquiv.apply_symm_apply]
      refine Finsupp.ext fun a => ?_
      simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
      by_cases ha : a ∈ S
      · have hmap0 : Finsupp.mapDomain Subtype.val
            (Finsupp.subtypeDomain (· ∉ S) (augIdealEquivFinsupp K α x)) a = 0 := by
          by_cases hmem : a ∈ (Finsupp.mapDomain Subtype.val
              (Finsupp.subtypeDomain (· ∉ S) (augIdealEquivFinsupp K α x))).support
          · rcases Finset.mem_image.mp (Finsupp.mapDomain_support hmem) with ⟨⟨b, hb⟩, _, rfl⟩
            exact (hb ha).elim
          · exact Finsupp.notMem_support_iff.mp hmem
        rw [hmap0, add_zero, Finset.sum_eq_single ⟨a, ha⟩]
        · simp
        · intro b _ hne; have : b.1 ≠ a := fun h => hne (Subtype.ext h); simp [this]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · have hsum0 : ∑ b : S, (if b.1 = a then augIdealEquivFinsupp K α x b.1 else 0) = 0 :=
          Finset.sum_eq_zero fun b _ => by
            have : b.1 ≠ a := fun h => ha (h ▸ b.2)
            simp [this]
        rw [hsum0, zero_add]
        change Finsupp.mapDomain Subtype.val
          (Finsupp.subtypeDomain (· ∉ S) (augIdealEquivFinsupp K α x)) (⟨a, ha⟩ : Sc).1 = _
        rw [Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _)
          Subtype.val_injective.injOn (Set.mem_univ _), Finsupp.subtypeDomain_apply])

section Step3Aux

private noncomputable local instance (K α : Type*) [Field K] :
    Module K (MNSeries K (OrderedFreeGroup α)) :=
  mnModuleK K (OrderedFreeGroup α)

private noncomputable local instance (K α : Type*) [Field K] :
    Module (MonoidAlgebra K (FreeGroup α)) (MNSeries K (OrderedFreeGroup α)) :=
  mnModuleR K α

private local instance (K α : Type*) [Field K] :
    IsScalarTower K (MonoidAlgebra K (FreeGroup α)) (MNSeries K (OrderedFreeGroup α)) :=
  mnScalarTower K α

private lemma injective_baseChangeMap_of_comp_equiv {R E M₁ M₂ N₁ N₂ : Type*}
    [Ring R] [DivisionRing E]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    (ψ : R →+* E) (eM : M₁ ≃ₗ[R] M₂) (eN : N₁ ≃ₗ[R] N₂)
    (f : M₁ →ₗ[R] N₁) (g : M₂ →ₗ[R] N₂)
    (hcomm : ∀ x, eN (f x) = g (eM x))
    (hg : Function.Injective (baseChangeMap ψ g)) :
    Function.Injective (baseChangeMap ψ f) := by
  have heq : (baseChangeMap ψ eN.toLinearMap).comp (baseChangeMap ψ f) =
      (baseChangeMap ψ g).comp (baseChangeMap ψ eM.toLinearMap) := by
    rw [← baseChangeMap_comp, ← baseChangeMap_comp]
    congr 1; apply LinearMap.ext; exact hcomm
  intro u v huv
  have h1 : baseChangeMap ψ g (baseChangeMap ψ eM.toLinearMap u) =
      baseChangeMap ψ g (baseChangeMap ψ eM.toLinearMap v) := by
    have hL := congrArg (fun L => L u) heq
    have hR := congrArg (fun L => L v) heq
    simp only [LinearMap.comp_apply] at hL hR
    rw [← hL, ← hR, huv]
  exact baseChangeMap_equiv_injective ψ eM (hg h1)

private noncomputable def projS (K α : Type*) [Field K] (S : Finset α) :
    augIdeal K (FreeGroup α) →ₗ[MonoidAlgebra K (FreeGroup α)]
      (S → MonoidAlgebra K (FreeGroup α)) :=
  (LinearMap.fst (MonoidAlgebra K (FreeGroup α)) _ _).comp (augSplitEquiv K α S).toLinearMap

private lemma projS_apply (K α : Type*) [Field K] (S : Finset α) (x : augIdeal K (FreeGroup α)) :
    projS K α S x = (augSplitEquiv K α S x).1 := rfl

private lemma augSplit_snd_eq_zero_of_mem_T (K α D : Type) [Field K] [DivisionRing D]
    (φ : MonoidAlgebra K (FreeGroup α) →+* D)
    (hφ_inj : Function.Injective φ)
    (H : Subgroup (FreeGroup α)) (S : Finset α)
    (hHS : H ≤ Subgroup.closure (FreeGroup.of '' (S : Set α)))
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α)))
    (hT_def : T = Submodule.comap (relAugSubmodule K H).mkQ (torSubmodule φ (AugQuot K H))) :
    ∀ x ∈ T, (augSplitEquiv K α S x).2 = 0 := by
  classical
  set R := MonoidAlgebra K (FreeGroup α)
  let I := augIdeal K (FreeGroup α)
  let L : Submodule R I := relAugSubmodule K H
  let Sc := {a : α // a ∉ S}
  have hL_snd : ∀ x ∈ L, (augSplitEquiv K α S x).2 = 0 := fun x hx => by
    refine Finsupp.ext fun ⟨a, ha⟩ => ?_
    exact relAugSubmodule_foxDeriv_eq_zero K α hHS x hx a ha
  let projSc : AugQuot K H →ₗ[R] (Sc →₀ R) :=
    Submodule.liftQ L ((LinearMap.snd R _ _).comp (augSplitEquiv K α S).toLinearMap) hL_snd
  intro x hx
  rw [hT_def] at hx
  have htor_img : projSc (L.mkQ x) ∈ torSubmodule φ (Sc →₀ R) := by
    change baseChangeMk φ (projSc (L.mkQ x)) = 0
    rw [← baseChangeMap_mk]
    have hx0 : baseChangeMk φ (L.mkQ x) = 0 := hx
    rw [hx0, map_zero]
  rw [torSubmodule_free_eq_bot φ hφ_inj, Submodule.mem_bot] at htor_img
  exact htor_img

private lemma mem_T_iff_projS (K α : Type*) [Field K] (S : Finset α)
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α)))
    (hT_snd : ∀ x ∈ T, (augSplitEquiv K α S x).2 = 0) (x : augIdeal K (FreeGroup α)) :
    x ∈ T ↔ (augSplitEquiv K α S x).1 ∈ T.map (projS K α S) ∧ (augSplitEquiv K α S x).2 = 0 := by
  constructor
  · intro hx; exact ⟨⟨x, hx, rfl⟩, hT_snd x hx⟩
  · rintro ⟨⟨y, hy, hy1⟩, hx2⟩
    have heq : x = y := (augSplitEquiv K α S).injective
      (Prod.ext hy1.symm (hx2.trans (hT_snd y hy).symm))
    exact heq ▸ hy

private noncomputable def quotTSplitEquiv (K α : Type*) [Field K] (S : Finset α)
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α)))
    (hT_snd : ∀ x ∈ T, (augSplitEquiv K α S x).2 = 0) :
    (augIdeal K (FreeGroup α) ⧸ T) ≃ₗ[MonoidAlgebra K (FreeGroup α)]
      ((S → MonoidAlgebra K (FreeGroup α)) ⧸ T.map (projS K α S)) ×
        ({a : α // a ∉ S} →₀ MonoidAlgebra K (FreeGroup α)) := by
  classical
  set R := MonoidAlgebra K (FreeGroup α)
  let eSplit := augSplitEquiv K α S
  let T₀ := T.map (projS K α S)
  let toM : (augIdeal K (FreeGroup α) ⧸ T) →ₗ[R]
      ((S → R) ⧸ T₀) × ({a : α // a ∉ S} →₀ R) :=
    Submodule.liftQ T ((T₀.mkQ.prodMap LinearMap.id).comp eSplit.toLinearMap) (fun x hx => by
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.prodMap_apply,
        LinearMap.id_apply, LinearEquiv.coe_coe]
      exact Prod.ext ((Submodule.Quotient.mk_eq_zero T₀).mpr ((mem_T_iff_projS K α S T hT_snd x).mp hx).1)
        ((mem_T_iff_projS K α S T hT_snd x).mp hx).2)
  exact LinearEquiv.ofLinearMap toM
    ((Submodule.liftQ T₀ (T.mkQ.comp (eSplit.symm.toLinearMap.comp (LinearMap.inl R _ _)))
        (fun u hu => by
          simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.inl_apply,
            LinearEquiv.coe_coe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          rw [mem_T_iff_projS K α S T hT_snd, eSplit.apply_symm_apply]
          exact ⟨hu, rfl⟩)).coprod
      (T.mkQ.comp (eSplit.symm.toLinearMap.comp (LinearMap.inr R _ _))))
    (by
      apply LinearMap.ext; rintro ⟨q, v⟩
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change toM (T.mkQ (eSplit.symm (u, 0)) + T.mkQ (eSplit.symm (0, v))) = (T₀.mkQ u, v)
      rw [map_add]
      change ((T₀.mkQ (eSplit (eSplit.symm (u, 0))).1, (eSplit (eSplit.symm (u, 0))).2) +
        (T₀.mkQ (eSplit (eSplit.symm (0, v))).1, (eSplit (eSplit.symm (0, v))).2)) = (T₀.mkQ u, v)
      rw [eSplit.apply_symm_apply, eSplit.apply_symm_apply]
      apply Prod.ext <;> simp)
    (by
      apply Submodule.linearMap_qext T
      apply LinearMap.ext; intro x
      change T.mkQ (eSplit.symm ((eSplit x).1, 0)) + T.mkQ (eSplit.symm (0, (eSplit x).2)) = T.mkQ x
      have hdecomp : eSplit.symm ((eSplit x).1, 0) + eSplit.symm (0, (eSplit x).2) = x := by
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
        exact eSplit.symm_apply_apply x
      rw [← map_add, hdecomp])

private lemma exists_embed_M0_pi_MN (K α D : Type) [Field K] [DivisionRing D]
    (φ : MonoidAlgebra K (FreeGroup α) →+* D)
    (θ : D →+* MNSeries K (OrderedFreeGroup α))
    (hθ : θ.comp φ = MNSeries.ofFreeGroupAlgebra K α)
    (S : Finset α)
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α)))
    (hT_snd : ∀ x ∈ T, (augSplitEquiv K α S x).2 = 0)
    (hM_tor : torSubmodule φ (augIdeal K (FreeGroup α) ⧸ T) = ⊥) :
    ∃ (d : ℕ) (ι₀ : ((S → MonoidAlgebra K (FreeGroup α)) ⧸ T.map (projS K α S)) →ₗ[MonoidAlgebra K (FreeGroup α)]
      (Fin d → MNSeries K (OrderedFreeGroup α))), Function.Injective ι₀ := by
  classical
  set R := MonoidAlgebra K (FreeGroup α)
  let T₀ := T.map (projS K α S)
  let M₀ := (S → R) ⧸ T₀
  let eM_split := quotTSplitEquiv K α S T hT_snd
  have hM₀_tor : torSubmodule φ M₀ = ⊥ :=
    torSubmodule_of_injective φ (eM_split.symm.toLinearMap.comp (LinearMap.inl R M₀ ({a : α // a ∉ S} →₀ R)))
      (eM_split.symm.injective.comp fun _ _ h => (Prod.mk.inj h).1) hM_tor
  have : Module.Finite D (BaseChange φ M₀) := by
    let eS : (S → R) ≃ₗ[R] (Fin (Fintype.card S) → R) :=
      LinearEquiv.funCongrLeft R R (Fintype.equivFin S).symm
    have : Module.Finite D (BaseChange φ (S → R)) :=
      Module.Finite.equiv ((baseChangeEquiv φ eS).trans (baseChangePiEquiv φ (Fintype.card S))).symm
    exact Module.Finite.of_surjective (baseChangeMap φ T₀.mkQ)
      (baseChangeMap_surjective φ T₀.mkQ_surjective)
  let d := Module.finrank D (BaseChange φ M₀)
  let bM₀ : Module.Basis (Fin d) D (BaseChange φ M₀) := Module.finBasis D (BaseChange φ M₀)
  let ι₀ : M₀ →ₗ[R] (Fin d → MNSeries K (OrderedFreeGroup α)) :=
    { toFun := fun m k => θ (bM₀.repr (baseChangeMk φ m) k)
      map_add' := fun m₁ m₂ => funext fun k => by simp [baseChangeMk_add]
      map_smul' := fun r m => funext fun k => by
        change θ (bM₀.repr (baseChangeMk φ (r • m)) k) =
          MNSeries.ofFreeGroupAlgebra K α r * θ (bM₀.repr (baseChangeMk φ m) k)
        rw [baseChangeMk_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul,
          ← hθ, RingHom.comp_apply] }
  refine ⟨d, ι₀, ?_⟩
  intro m₁ m₂ h12
  apply baseChangeMk_injective_of_tor_eq_bot φ hM₀_tor
  apply bM₀.repr.injective
  refine Finsupp.ext fun k => ?_
  exact θ.injective (congrFun h12 k)

private lemma step3a_T0_bc_inj (K α D : Type) [Field K] [DivisionRing D]
    (φ : MonoidAlgebra K (FreeGroup α) →+* D)
    (θ : D →+* MNSeries K (OrderedFreeGroup α))
    (hθ : θ.comp φ = MNSeries.ofFreeGroupAlgebra K α)
    (S : Finset α)
    (T₀ : Submodule (MonoidAlgebra K (FreeGroup α)) (S → MonoidAlgebra K (FreeGroup α)))
    {d : ℕ}
    (ι₀ : ((S → MonoidAlgebra K (FreeGroup α)) ⧸ T₀) →ₗ[MonoidAlgebra K (FreeGroup α)]
      (Fin d → MNSeries K (OrderedFreeGroup α)))
    (hι₀_inj : Function.Injective ι₀) :
    Function.Injective (baseChangeMap (M := ↥T₀) (N := S → MonoidAlgebra K (FreeGroup α)) φ T₀.subtype) := by
  classical
  set R := MonoidAlgebra K (FreeGroup α)
  let eS : (Fin (Fintype.card S) → R) ≃ₗ[R] (S → R) :=
    LinearEquiv.funCongrLeft R R (Fintype.equivFin S)
  let q₀ : (Fin (Fintype.card S) → R) →ₗ[R] LinearMap.range ι₀ :=
    (ι₀.rangeRestrict).comp (T₀.mkQ.comp eS.toLinearMap)
  have hq₀_surj : Function.Surjective q₀ :=
    (LinearMap.surjective_rangeRestrict ι₀).comp (T₀.mkQ_surjective.comp eS.surjective)
  have hker_q₀ : LinearMap.ker q₀ = T₀.comap eS.toLinearMap := by
    ext v
    change (⟨ι₀ (T₀.mkQ (eS v)), ⟨T₀.mkQ (eS v), rfl⟩⟩ : LinearMap.range ι₀) = 0 ↔ eS v ∈ T₀
    rw [Subtype.ext_iff]
    change ι₀ (T₀.mkQ (eS v)) = 0 ↔ eS v ∈ T₀
    constructor
    · intro hv
      have h0 : T₀.mkQ (eS v) = 0 := hι₀_inj (hv.trans (map_zero ι₀).symm)
      exact (Submodule.Quotient.mk_eq_zero T₀).mp h0
    · intro hv
      have h0 : T₀.mkQ (eS v) = 0 := (Submodule.Quotient.mk_eq_zero T₀).mpr hv
      rw [h0, map_zero]
  have hψ_inj := baseChangeMap_injective_of_fin_presentation_submodule_pi K α rfl
    (LinearMap.range ι₀) q₀ hq₀_surj
  have hφ_ker_inj :
      Function.Injective (baseChangeMap (M := ↥(LinearMap.ker q₀)) (N := Fin (Fintype.card S) → R)
        φ (LinearMap.ker q₀).subtype) :=
    baseChangeMap_injective_of_ringHom θ hθ (LinearMap.ker q₀).subtype hψ_inj
  let eKT : T₀ ≃ₗ[R] LinearMap.ker q₀ :=
    { toFun := fun x => ⟨eS.symm x.1, (SetLike.ext_iff.mp hker_q₀ (eS.symm x.1)).mpr (by simpa using x.2)⟩
      invFun := fun y => ⟨eS y.1, (SetLike.ext_iff.mp hker_q₀ y.1).mp y.2⟩
      left_inv := fun x => Subtype.ext (eS.apply_symm_apply x.1)
      right_inv := fun y => Subtype.ext (eS.symm_apply_apply y.1)
      map_add' := fun _ _ => Subtype.ext (map_add eS.symm _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul eS.symm _ _) }
  exact injective_baseChangeMap_of_comp_equiv φ eKT eS.symm T₀.subtype (LinearMap.ker q₀).subtype
    (fun x => rfl) hφ_ker_inj

private lemma step3b_MM_tor (K α D : Type) [Field K] [DivisionRing D]
    (φ : MonoidAlgebra K (FreeGroup α) →+* D)
    (θ : D →+* MNSeries K (OrderedFreeGroup α))
    (hθ : θ.comp φ = MNSeries.ofFreeGroupAlgebra K α)
    (S : Finset α)
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α)))
    (hT_snd : ∀ x ∈ T, (augSplitEquiv K α S x).2 = 0)
    {d : ℕ}
    (ι₀ : ((S → MonoidAlgebra K (FreeGroup α)) ⧸ T.map (projS K α S)) →ₗ[MonoidAlgebra K (FreeGroup α)]
      (Fin d → MNSeries K (OrderedFreeGroup α)))
    (hι₀_inj : Function.Injective ι₀) :
    torSubmodule φ (DiagTensor K (augIdeal K (FreeGroup α) ⧸ T) (augIdeal K (FreeGroup α) ⧸ T)) = ⊥ := by
  classical
  set R := MonoidAlgebra K (FreeGroup α)
  let MN := MNSeries K (OrderedFreeGroup α)
  let ψ : R →+* MN := MNSeries.ofFreeGroupAlgebra K α
  let M_mod := augIdeal K (FreeGroup α) ⧸ T
  let Sc := {a : α // a ∉ S}
  let eM_split := quotTSplitEquiv K α S T hT_snd
  let idx := Fin d ⊕ Sc
  let ιM : M_mod →ₗ[R] (idx → MN) :=
    { toFun := fun m => Sum.elim (ι₀ (eM_split m).1) (fun a => ψ ((eM_split m).2 a))
      map_add' := fun m₁ m₂ => funext fun i => by cases i <;> simp [map_add]
      map_smul' := fun r m => funext fun i => by
        cases i with
        | inl k => simp [map_smul]
        | inr a =>
          simp only [Sum.elim_inr, RingHom.id_apply, map_smul, Prod.smul_snd, Finsupp.coe_smul,
            Pi.smul_apply, smul_eq_mul, map_mul]
          rfl }
  have hιM_inj : Function.Injective ιM := by
    intro m₁ m₂ h12
    apply eM_split.injective
    apply Prod.ext
    · apply hι₀_inj
      refine funext fun k => ?_
      exact congrFun h12 (Sum.inl k)
    · refine Finsupp.ext fun a => ?_
      have hψa : ψ ((eM_split m₁).2 a) = ψ ((eM_split m₂).2 a) := congrFun h12 (Sum.inr a)
      apply MonoidAlgebra.coeffAddEquiv.injective
      refine Finsupp.ext fun g => ?_
      have hcf := congrArg (fun f : MN => f.coeff (OrderedFreeGroup.equiv.symm g)) hψa
      dsimp only [ψ] at hcf
      rw [MNSeries.coeff_ofFreeGroupAlgebra, MNSeries.coeff_ofFreeGroupAlgebra,
        MulEquiv.apply_symm_apply] at hcf
      exact hcf
  let t1 : DiagTensor K M_mod M_mod →ₗ[R] DiagTensor K (idx → MN) (idx → MN) :=
    diagTensorMap K α ιM ιM
  have ht1_inj : Function.Injective t1 := fun z₁ z₂ h12 =>
    DiagTensor.ext <|
      tensorProduct_map_injective K (ιM.restrictScalars K) (ιM.restrictScalars K) hιM_inj hιM_inj
        (congrArg DiagTensor.val h12)
  let evalK : ((idx → MN) ⊗[K] (idx → MN)) →ₗ[K] (idx × idx → MN ⊗[K] MN) :=
    diagTensorPiEval K α idx
  let evalR : DiagTensor K (idx → MN) (idx → MN) →ₗ[R] (idx × idx → DiagTensor K MN MN) :=
    { toFun := fun z p => ⟨evalK z.val p⟩
      map_add' := fun z₁ z₂ => funext fun p => DiagTensor.ext (by
        change evalK (z₁.val + z₂.val) p = evalK z₁.val p + evalK z₂.val p
        rw [map_add]; rfl)
      map_smul' := fun r z => by
        rcases z with ⟨z⟩
        refine funext fun p => DiagTensor.ext ?_
        change evalK (diagRingHom K α r z) p = diagRingHom K α r (evalK z p)
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add r₁ r₂ ih₁ ih₂ =>
          rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, Pi.add_apply,
            ih₁, ih₂]
        | single g c =>
          induction z using TensorProduct.inductionOn with
          | add z₁ z₂ ih₁ ih₂ =>
            rw [map_add, map_add, Pi.add_apply, map_add, Pi.add_apply, map_add, ih₁, ih₂]
          | tmul f₁ f₂ =>
            rw [diagRingHom_single_tmul, map_smul]
            change c • ((MonoidAlgebra.single g (1 : K) • f₁ p.1) ⊗ₜ[K]
              (MonoidAlgebra.single g (1 : K) • f₂ p.2)) =
              diagRingHom K α (MonoidAlgebra.single g c) (f₁ p.1 ⊗ₜ[K] f₂ p.2)
            rw [diagRingHom_single_tmul] }
  have hevalR_inj : Function.Injective evalR := fun z₁ z₂ h12 =>
    DiagTensor.ext <| diagTensor_pi_MN_embed_injective K α <|
      funext fun p => congrArg DiagTensor.val (congrFun h12 p)
  have hpi_tor : torSubmodule φ (idx × idx → DiagTensor K MN MN) = ⊥ :=
    torSubmodule_pi_eq_bot φ (fun _ => torSubmodule_MN_tensor_eq_bot K α φ θ hθ)
  exact torSubmodule_of_injective φ (evalR.comp t1) (hevalR_inj.comp ht1_inj) hpi_tor

/-- **Tor-vanishing over `𝓜` (Step 1 of Theorem 1)**: For `T = comap L.mkQ (tor (I/L))` where `H ≤ ⟨S⟩` (finite `S`),
`T₀ := T.map (projS K α S)` satisfies `Tor_1 = 0`, `(augSplitEquiv K α S x).2 = 0` on `T`, and
`DiagTensor K (I ⧸ T) (I ⧸ T)` is `D`-torsion-free. -/
private lemma step3_tor_and_flat (K α D : Type) [Field K] [DivisionRing D]
    (φ : MonoidAlgebra K (FreeGroup α) →+* D)
    (hφ_inj : Function.Injective φ)
    (θ : D →+* MNSeries K (OrderedFreeGroup α))
    (hθ : θ.comp φ = MNSeries.ofFreeGroupAlgebra K α)
    (H : Subgroup (FreeGroup α)) (S : Finset α)
    (hHS : H ≤ Subgroup.closure (FreeGroup.of '' (S : Set α)))
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α)))
    (hT_def : T = Submodule.comap (relAugSubmodule K H).mkQ (torSubmodule φ (AugQuot K H)))
    (hM_tor : torSubmodule φ (augIdeal K (FreeGroup α) ⧸ T) = ⊥) :
    Function.Injective (baseChangeMap (M := ↥(T.map (projS K α S)))
      (N := S → MonoidAlgebra K (FreeGroup α)) φ (T.map (projS K α S)).subtype) ∧
    (∀ x ∈ T, (augSplitEquiv K α S x).2 = 0) ∧
    torSubmodule φ (DiagTensor K (augIdeal K (FreeGroup α) ⧸ T) (augIdeal K (FreeGroup α) ⧸ T)) = ⊥ := by
  have hT_snd := augSplit_snd_eq_zero_of_mem_T K α D φ hφ_inj H S hHS T hT_def
  obtain ⟨d, ι₀, hι₀_inj⟩ := exists_embed_M0_pi_MN K α D φ θ hθ S T hT_snd hM_tor
  exact ⟨step3a_T0_bc_inj K α D φ θ hθ S (T.map (projS K α S)) ι₀ hι₀_inj,
    hT_snd, step3b_MM_tor K α D φ θ hθ S T hT_snd ι₀ hι₀_inj⟩

end Step3Aux

/-- Induced augmentation functional `ε̄ : (R ⧸ T_ideal) →ₗ[K] K` for `T ≤ augIdeal K (FreeGroup α)`. -/
private noncomputable def epsBarMap (K α : Type) [Field K]
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α))) :
    (MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype) →ₗ[K] K :=
  let T_ideal : Ideal (MonoidAlgebra K (FreeGroup α)) := T.map (augIdeal K (FreeGroup α)).subtype
  have hT_ideal_le : T_ideal ≤ augIdeal K (FreeGroup α) := by rintro _ ⟨x, _, rfl⟩; exact x.2
  { toFun := QuotientAddGroup.lift T_ideal.toAddSubgroup (augHom K (FreeGroup α)).toAddMonoidHom
      (fun r hr => hT_ideal_le hr)
    map_add' := (QuotientAddGroup.lift T_ideal.toAddSubgroup (augHom K (FreeGroup α)).toAddMonoidHom
      (fun r hr => hT_ideal_le hr)).map_add
    map_smul' := fun c v => by
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      change augHom K (FreeGroup α) (c • r) = c * augHom K (FreeGroup α) r
      rw [Algebra.smul_def, map_mul]
      simp [augHom, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def,
        MonoidAlgebra.smul_single, MonoidAlgebra.liftNCRingHom_single] }

private lemma epsBarMap_mk (K α : Type) [Field K]
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α)))
    (r : MonoidAlgebra K (FreeGroup α)) :
    epsBarMap K α T ((T.map (augIdeal K (FreeGroup α)).subtype).mkQ r) =
      augHom K (FreeGroup α) r := rfl

private lemma epsBarMap_single (K α : Type) [Field K]
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α)))
    (g : FreeGroup α) (v : MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype) :
    epsBarMap K α T (MonoidAlgebra.single g (1 : K) • v) = epsBarMap K α T v := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change epsBarMap K α T ((T.map (augIdeal K (FreeGroup α)).subtype).mkQ (MonoidAlgebra.single g (1 : K) * r)) =
    epsBarMap K α T ((T.map (augIdeal K (FreeGroup α)).subtype).mkQ r)
  rw [epsBarMap_mk, epsBarMap_mk, map_mul]
  simp [augHom, MonoidAlgebra.liftNCRingHom_single]

/-- `ε̄ ⊗ ε̄ : (V ⊗[K] V) →ₗ[K] K`. -/
private noncomputable def epsTensorMap (K α : Type) [Field K]
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α))) :
    ((MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype) ⊗[K]
     (MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype)) →ₗ[K] K :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v => epsBarMap K α T u * epsBarMap K α T v
          map_add' := fun v₁ v₂ => by rw [map_add, mul_add]
          map_smul' := fun c v => by simp [smul_eq_mul, mul_left_comm] }
      map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
        change epsBarMap K α T (u₁ + u₂) * epsBarMap K α T v =
          epsBarMap K α T u₁ * epsBarMap K α T v + epsBarMap K α T u₂ * epsBarMap K α T v
        rw [map_add, add_mul]
      map_smul' := fun c u => LinearMap.ext fun v => by simp [smul_eq_mul, mul_assoc] }

/-- `Q := ker (ε̄ ⊗ ε̄) ≤ DiagTensor K V V` as a left `K[F]`-submodule. -/
private noncomputable def kerEpsSubmodule (K α : Type) [Field K]
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α))) :
    Submodule (MonoidAlgebra K (FreeGroup α))
      (DiagTensor K (MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype)
        (MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype)) :=
  let V := MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype
  { carrier := {z | epsTensorMap K α T z.val = 0}
    zero_mem' := map_zero (epsTensorMap K α T)
    add_mem' := fun {a b} ha hb => by
      change epsTensorMap K α T (a.val + b.val) = 0; rw [map_add, ha, hb, add_zero]
    smul_mem' := fun r {z} hz => by
      change epsTensorMap K α T (diagRingHom K α r z.val) = 0
      have hε_smul : ∀ (r' : MonoidAlgebra K (FreeGroup α)) (w : V ⊗[K] V),
          epsTensorMap K α T (diagRingHom K α r' w) =
            augHom K (FreeGroup α) r' * epsTensorMap K α T w := by
        intro r' w
        induction r' using MonoidAlgebra.induction_linear with
        | zero => simp
        | add r₁ r₂ ih₁ ih₂ =>
          rw [map_add, LinearMap.add_apply, map_add, map_add, add_mul, ih₁, ih₂]
        | single g c =>
          induction w using TensorProduct.inductionOn with
          | add w₁ w₂ ih₁ ih₂ => rw [map_add, map_add, map_add, mul_add, ih₁, ih₂]
          | tmul u v =>
            rw [diagRingHom_single_tmul, map_smul]
            change c * (epsBarMap K α T (MonoidAlgebra.single g (1 : K) • u) *
              epsBarMap K α T (MonoidAlgebra.single g (1 : K) • v)) =
              augHom K (FreeGroup α) (MonoidAlgebra.single g c) *
                (epsBarMap K α T u * epsBarMap K α T v)
            rw [epsBarMap_single, epsBarMap_single]
            simp [augHom, MonoidAlgebra.liftNCRingHom_single]
      rw [hε_smul, hz, mul_zero] }

private lemma step4_inc_bc_inj (K α D : Type) [Field K] [DivisionRing D]
    (φ : MonoidAlgebra K (FreeGroup α) →+* D)
    (S : Finset α)
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α)))
    (hT_snd : ∀ x ∈ T, (augSplitEquiv K α S x).2 = 0)
    (hT₀_bc_inj : Function.Injective (baseChangeMap (M := ↥(T.map (projS K α S)))
      (N := S → MonoidAlgebra K (FreeGroup α)) φ (T.map (projS K α S)).subtype))
    {A B : Type} [AddCommGroup A] [Module (MonoidAlgebra K (FreeGroup α)) A]
    [AddCommGroup B] [Module (MonoidAlgebra K (FreeGroup α)) B]
    (inc : A →ₗ[MonoidAlgebra K (FreeGroup α)] B)
    (α_map : B →ₗ[MonoidAlgebra K (FreeGroup α)]
      (augIdeal K (FreeGroup α) ⧸ T) × (augIdeal K (FreeGroup α) ⧸ T))
    (hinc_inj : Function.Injective inc)
    (hα_surj : Function.Surjective α_map)
    (hses_ex : ∀ q : B, α_map q = 0 ↔ q ∈ LinearMap.range inc) :
    Function.Injective (baseChangeMap φ inc) := by
  classical
  set R := MonoidAlgebra K (FreeGroup α)
  let Sc := {a : α // a ∉ S}
  let T₀ : Submodule R (S → R) := T.map (projS K α S)
  let F₁ := (S → R) × (Sc →₀ R)
  let eF₁ : F₁ ≃ₗ[R] (α →₀ R) := (augSplitEquiv K α S).symm.trans (augIdealEquivFinsupp K α)
  let eFF : (F₁ × F₁) ≃ₗ[R] ((α ⊕ α) →₀ R) :=
    (eF₁.prodCongr eF₁).trans (Finsupp.sumFinsuppLEquivProdFinsupp R).symm
  let j₁ : ↥T₀ →ₗ[R] F₁ := (LinearMap.inl R (S → R) (Sc →₀ R)).comp T₀.subtype
  let eM_split := quotTSplitEquiv K α S T hT_snd
  let q₁ : F₁ →ₗ[R] (augIdeal K (FreeGroup α) ⧸ T) :=
    eM_split.symm.toLinearMap.comp (T₀.mkQ.prodMap LinearMap.id)
  have hq₁_surj : Function.Surjective q₁ :=
    eM_split.symm.surjective.comp (T₀.mkQ_surjective.prodMap Function.surjective_id)
  have hq₁_ker : ∀ u : F₁, q₁ u = 0 ↔ u ∈ LinearMap.range j₁ := by
    rintro ⟨a, b⟩
    change eM_split.symm (T₀.mkQ a, b) = 0 ↔ (a, b) ∈ LinearMap.range j₁
    constructor
    · intro h0
      have hp : (T₀.mkQ a, b) = 0 := eM_split.symm.injective (h0.trans (map_zero eM_split.symm).symm)
      have ha : a ∈ T₀ := (Submodule.Quotient.mk_eq_zero T₀).mp (congrArg Prod.fst hp)
      have hb : b = 0 := congrArg Prod.snd hp
      exact ⟨⟨a, ha⟩, Prod.ext rfl hb.symm⟩
    · rintro ⟨⟨x, hx⟩, hxy⟩
      have ha : x = a := congrArg Prod.fst hxy
      have hb : 0 = b := congrArg Prod.snd hxy
      rw [← ha, ← hb, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero T₀).mpr hx]
      exact map_zero eM_split.symm
  have hinl_inj : Function.Injective (baseChangeMap φ (LinearMap.inl R (S → R) (Sc →₀ R))) := by
    have hcomp : (baseChangeMap φ (LinearMap.fst R (S → R) (Sc →₀ R))).comp
        (baseChangeMap φ (LinearMap.inl R (S → R) (Sc →₀ R))) = LinearMap.id := by
      rw [← baseChangeMap_comp, ← baseChangeMap_id]; congr 1
    exact Function.LeftInverse.injective (fun u => congrArg (fun L => L u) hcomp)
  have hj₁_bc_inj : Function.Injective (baseChangeMap (M := ↥T₀) (N := F₁) φ j₁) := by
    dsimp only [j₁]
    rw [baseChangeMap_comp, LinearMap.coe_comp]
    exact hinl_inj.comp hT₀_bc_inj
  refine baseChangeMap_injective_of_ses_tor_zero φ inc α_map hinc_inj hα_surj hses_ex eFF
    (j₁.prodMap j₁) (q₁.prodMap q₁)
    (hq₁_surj.prodMap hq₁_surj)
    (fun v => by
      simp only [Prod.ext_iff, LinearMap.prodMap_apply, Prod.fst_zero, Prod.snd_zero,
        LinearMap.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨x, hx⟩ := (hq₁_ker v.1).mp h1
        obtain ⟨y, hy⟩ := (hq₁_ker v.2).mp h2
        exact ⟨(x, y), ⟨hx, hy⟩⟩
      · rintro ⟨⟨x, y⟩, hxy⟩
        exact ⟨(hq₁_ker v.1).mpr ⟨x, hxy.1⟩,
          (hq₁_ker v.2).mpr ⟨y, hxy.2⟩⟩)
    (baseChangeProdEquiv_injective φ (A := ↥T₀) (B := ↥T₀) (A' := F₁) (B' := F₁)
      j₁ j₁ hj₁_bc_inj hj₁_bc_inj)

private noncomputable def step4_alpha1_raw (K α : Type) [Field K]
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α))) :
    ((MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype) ⊗[K]
     (MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype)) →ₗ[K]
      (MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype) :=
  let ε_bar := epsBarMap K α T
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v => ε_bar v • u
          map_add' := fun v₁ v₂ => by rw [map_add, add_smul]
          map_smul' := fun c v => by simp [mul_smul] }
      map_add' := fun u₁ u₂ => LinearMap.ext fun v => by simp [smul_add]
      map_smul' := fun c u => LinearMap.ext fun v => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        exact smul_comm _ _ _ }

private noncomputable def step4_alpha2_raw (K α : Type) [Field K]
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α))) :
    ((MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype) ⊗[K]
     (MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype)) →ₗ[K]
      (MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype) :=
  let ε_bar := epsBarMap K α T
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v => ε_bar u • v
          map_add' := fun v₁ v₂ => by simp [smul_add]
          map_smul' := fun c v => by
            simp only [RingHom.id_apply]
            exact smul_comm _ _ _ }
      map_add' := fun u₁ u₂ => LinearMap.ext fun v => by simp [map_add, add_smul]
      map_smul' := fun c u => LinearMap.ext fun v => by simp [mul_smul] }

private lemma step4_alpha1_eps (K α : Type) [Field K]
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α)))
    (z : (MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype) ⊗[K]
      (MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype)) :
    epsBarMap K α T (step4_alpha1_raw K α T z) = epsTensorMap K α T z := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | tmul u v =>
    change epsBarMap K α T (epsBarMap K α T v • u) = epsBarMap K α T u * epsBarMap K α T v
    simp [mul_comm]

private lemma step4_alpha2_eps (K α : Type) [Field K]
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α)))
    (z : (MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype) ⊗[K]
      (MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype)) :
    epsBarMap K α T (step4_alpha2_raw K α T z) = epsTensorMap K α T z := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | tmul u v =>
    change epsBarMap K α T (epsBarMap K α T u • v) = epsBarMap K α T u * epsBarMap K α T v
    simp

private lemma step4_alpha1_smul (K α : Type) [Field K]
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α)))
    (r : MonoidAlgebra K (FreeGroup α))
    (z : (MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype) ⊗[K]
      (MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype)) :
    step4_alpha1_raw K α T (diagRingHom K α r z) = r • step4_alpha1_raw K α T z := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r₁ r₂ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, map_add, add_smul, ih₁, ih₂]
  | single g c =>
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, map_add, smul_add, ih₁, ih₂]
    | tmul u v =>
      rw [diagRingHom_single_tmul, map_smul]
      change c • (epsBarMap K α T (MonoidAlgebra.single g (1 : K) • v) •
          (MonoidAlgebra.single g (1 : K) • u)) =
        MonoidAlgebra.single g c • (epsBarMap K α T v • u)
      rw [epsBarMap_single]
      have hgc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : K) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hgc, smul_assoc]
      congr 1
      rw [← smul_assoc, Algebra.smul_def, Algebra.commutes, mul_smul, algebraMap_smul]

private lemma step4_alpha2_smul (K α : Type) [Field K]
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α)))
    (r : MonoidAlgebra K (FreeGroup α))
    (z : (MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype) ⊗[K]
      (MonoidAlgebra K (FreeGroup α) ⧸ T.map (augIdeal K (FreeGroup α)).subtype)) :
    step4_alpha2_raw K α T (diagRingHom K α r z) = r • step4_alpha2_raw K α T z := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r₁ r₂ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, map_add, add_smul, ih₁, ih₂]
  | single g c =>
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, map_add, smul_add, ih₁, ih₂]
    | tmul u v =>
      rw [diagRingHom_single_tmul, map_smul]
      change c • (epsBarMap K α T (MonoidAlgebra.single g (1 : K) • u) •
          (MonoidAlgebra.single g (1 : K) • v)) =
        MonoidAlgebra.single g c • (epsBarMap K α T u • v)
      rw [epsBarMap_single]
      have hgc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : K) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hgc, smul_assoc]
      congr 1
      rw [← smul_assoc, Algebra.smul_def, Algebra.commutes, mul_smul, algebraMap_smul]

private lemma tensor_proj_identity {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (v₀ : V) (ε : V →ₗ[K] K)
    (p : V →ₗ[K] V) (hp : ∀ v, p v = v - ε v • v₀)
    (α₁ α₂ : (V ⊗[K] V) →ₗ[K] V) (εT : (V ⊗[K] V) →ₗ[K] K)
    (hα₁ : ∀ u v, α₁ (u ⊗ₜ[K] v) = ε v • u)
    (hα₂ : ∀ u v, α₂ (u ⊗ₜ[K] v) = ε u • v)
    (hεT : ∀ u v, εT (u ⊗ₜ[K] v) = ε u * ε v)
    (z : V ⊗[K] V) :
    TensorProduct.map p p z =
      z - α₁ z ⊗ₜ[K] v₀ - v₀ ⊗ₜ[K] α₂ z + εT z • (v₀ ⊗ₜ[K] v₀) := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ ih₁ ih₂ =>
    rw [map_add, ih₁, ih₂, map_add, map_add, map_add,
      TensorProduct.add_tmul, TensorProduct.tmul_add, add_smul]
    abel
  | tmul u v =>
    rw [TensorProduct.map_tmul, hα₁, hα₂, hεT, hp u, hp v,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_sub,
      TensorProduct.smul_tmul_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
    abel

/-- Construct the short exact sequence `0 → M_mod ⊗ M_mod → Q → M_mod × M_mod → 0` for Step 4. -/
private lemma step4_exists_ses (K α : Type) [Field K]
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α))) :
    ∃ (inc : DiagTensor K (augIdeal K (FreeGroup α) ⧸ T) (augIdeal K (FreeGroup α) ⧸ T) →ₗ[MonoidAlgebra K (FreeGroup α)]
          kerEpsSubmodule K α T)
      (α_map : kerEpsSubmodule K α T →ₗ[MonoidAlgebra K (FreeGroup α)]
          (augIdeal K (FreeGroup α) ⧸ T) × (augIdeal K (FreeGroup α) ⧸ T)),
      Function.Injective inc ∧ Function.Surjective α_map ∧
        (∀ q, α_map q = 0 ↔ q ∈ LinearMap.range inc) := by
  classical
  set R := MonoidAlgebra K (FreeGroup α)
  let I := augIdeal K (FreeGroup α)
  let M_mod := I ⧸ T
  let T_ideal : Ideal R := T.map I.subtype
  let V := R ⧸ T_ideal
  let π_T : R →ₗ[R] V := T_ideal.mkQ
  let ε_bar : V →ₗ[K] K := epsBarMap K α T
  let εTensor : (V ⊗[K] V) →ₗ[K] K := epsTensorMap K α T
  let Q : Submodule R (DiagTensor K V V) := kerEpsSubmodule K α T
  have hε_bar_one : ε_bar (π_T 1) = 1 := by rw [epsBarMap_mk, map_one]
  let mToV : M_mod →ₗ[R] V :=
    Submodule.liftQ T (π_T.comp I.subtype) (fun x hx =>
      (Submodule.Quotient.mk_eq_zero T_ideal).mpr ⟨x, hx, rfl⟩)
  have hmToV_inj : Function.Injective mToV := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    have hmem : x.1 ∈ T_ideal := (Submodule.Quotient.mk_eq_zero T_ideal).mp hm
    rcases hmem with ⟨y, hy, hyx⟩
    have : x = y := Subtype.ext hyx.symm
    exact (Submodule.Quotient.mk_eq_zero T).mpr (this ▸ hy)
  have hmToV_range : ∀ v : V, ε_bar v = 0 ↔ v ∈ LinearMap.range mToV := by
    intro v
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    constructor
    · intro hr; refine ⟨T.mkQ ⟨r, hr⟩, rfl⟩
    · rintro ⟨m, hm⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      rw [← hm]; exact x.2
  let toK : V →ₗ[K] V :=
    { toFun := fun v => v - ε_bar v • π_T 1
      map_add' := fun u v => by rw [map_add, add_smul]; abel
      map_smul' := fun c v => by simp only [RingHom.id_apply, map_smul, smul_sub, smul_assoc] }
  have hpM_ex : ∀ v : V, ∃ m : M_mod, mToV m = toK v := fun v =>
    (hmToV_range (toK v)).mp (by simp [toK, hε_bar_one])
  let pM : V →ₗ[K] M_mod :=
    { toFun := fun v => Classical.choose (hpM_ex v)
      map_add' := fun u v => hmToV_inj <| by
        rw [Classical.choose_spec (hpM_ex (u + v)), map_add mToV, Classical.choose_spec (hpM_ex u),
          Classical.choose_spec (hpM_ex v), map_add]
      map_smul' := fun c v => hmToV_inj <| by
        simp only [RingHom.id_apply]
        have hsm : mToV (c • Classical.choose (hpM_ex v)) = c • mToV (Classical.choose (hpM_ex v)) :=
          (mToV.restrictScalars K).map_smul c _
        rw [Classical.choose_spec (hpM_ex (c • v)), hsm, Classical.choose_spec (hpM_ex v), map_smul] }
  have hmToV_pM : ∀ v : V, mToV (pM v) = v - ε_bar v • π_T 1 := fun v =>
    Classical.choose_spec (hpM_ex v)
  let α₁_raw := step4_alpha1_raw K α T
  let α₂_raw := step4_alpha2_raw K α T
  have hα_ex : ∀ q : Q, (∃ m₁ : M_mod, mToV m₁ = α₁_raw q.1.val) ∧ (∃ m₂ : M_mod, mToV m₂ = α₂_raw q.1.val) :=
    fun q => ⟨(hmToV_range _).mp (by rw [step4_alpha1_eps]; exact q.2),
      (hmToV_range _).mp (by rw [step4_alpha2_eps]; exact q.2)⟩
  let α_map : Q →ₗ[R] M_mod × M_mod :=
    { toFun := fun q => (Classical.choose (hα_ex q).1, Classical.choose (hα_ex q).2)
      map_add' := fun q₁ q₂ => Prod.ext
        (hmToV_inj <| by
          simp only [Prod.fst_add]
          rw [Classical.choose_spec (hα_ex (q₁ + q₂)).1, map_add mToV, Classical.choose_spec (hα_ex q₁).1,
            Classical.choose_spec (hα_ex q₂).1]; exact map_add α₁_raw q₁.1.val q₂.1.val)
        (hmToV_inj <| by
          simp only [Prod.snd_add]
          rw [Classical.choose_spec (hα_ex (q₁ + q₂)).2, map_add mToV, Classical.choose_spec (hα_ex q₁).2,
            Classical.choose_spec (hα_ex q₂).2]; exact map_add α₂_raw q₁.1.val q₂.1.val)
      map_smul' := fun r q => Prod.ext
        (hmToV_inj <| by
          simp only [Prod.smul_fst, RingHom.id_apply]
          rw [Classical.choose_spec (hα_ex (r • q)).1, map_smul mToV, Classical.choose_spec (hα_ex q).1]
          exact step4_alpha1_smul K α T r q.1.val)
        (hmToV_inj <| by
          simp only [Prod.smul_snd, RingHom.id_apply]
          rw [Classical.choose_spec (hα_ex (r • q)).2, map_smul mToV, Classical.choose_spec (hα_ex q).2]
          exact step4_alpha2_smul K α T r q.1.val) }
  have hα_surj : Function.Surjective α_map := by
    rintro ⟨m₁, m₂⟩
    have hm₁0 : ε_bar (mToV m₁) = 0 := (hmToV_range _).mpr ⟨m₁, rfl⟩
    have hm₂0 : ε_bar (mToV m₂) = 0 := (hmToV_range _).mpr ⟨m₂, rfl⟩
    let z : DiagTensor K V V := ⟨mToV m₁ ⊗ₜ[K] π_T 1 + π_T 1 ⊗ₜ[K] mToV m₂⟩
    have hzQ : z ∈ Q := by
      change εTensor (mToV m₁ ⊗ₜ[K] π_T 1 + π_T 1 ⊗ₜ[K] mToV m₂) = 0
      rw [map_add]
      change ε_bar (mToV m₁) * ε_bar (π_T 1) + ε_bar (π_T 1) * ε_bar (mToV m₂) = 0
      rw [hm₁0, hm₂0, zero_mul, mul_zero, add_zero]
    refine ⟨⟨z, hzQ⟩, Prod.ext (hmToV_inj ?_) (hmToV_inj ?_)⟩
    · change mToV (Classical.choose (hα_ex ⟨z, hzQ⟩).1) = mToV m₁
      rw [Classical.choose_spec (hα_ex ⟨z, hzQ⟩).1]
      change α₁_raw (mToV m₁ ⊗ₜ[K] π_T 1 + π_T 1 ⊗ₜ[K] mToV m₂) = mToV m₁
      rw [map_add]
      change ε_bar (π_T 1) • mToV m₁ + ε_bar (mToV m₂) • π_T 1 = mToV m₁
      rw [hε_bar_one, one_smul, hm₂0, zero_smul, add_zero]
    · change mToV (Classical.choose (hα_ex ⟨z, hzQ⟩).2) = mToV m₂
      rw [Classical.choose_spec (hα_ex ⟨z, hzQ⟩).2]
      change α₂_raw (mToV m₁ ⊗ₜ[K] π_T 1 + π_T 1 ⊗ₜ[K] mToV m₂) = mToV m₂
      rw [map_add]
      change ε_bar (mToV m₁) • π_T 1 + ε_bar (π_T 1) • mToV m₂ = mToV m₂
      rw [hε_bar_one, one_smul, hm₁0, zero_smul, zero_add]
  let incRaw : DiagTensor K M_mod M_mod →ₗ[R] DiagTensor K V V := diagTensorMap K α mToV mToV
  have hincRaw_Q : ∀ w : DiagTensor K M_mod M_mod, incRaw w ∈ Q := fun w => by
    rcases w with ⟨w⟩
    change εTensor ((TensorProduct.map (mToV.restrictScalars K) (mToV.restrictScalars K)) w) = 0
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, add_zero]
    | tmul m₁ m₂ =>
      change ε_bar (mToV m₁) * ε_bar (mToV m₂) = 0
      rw [(hmToV_range _).mpr ⟨m₁, rfl⟩, zero_mul]
  let inc : DiagTensor K M_mod M_mod →ₗ[R] Q :=
    { toFun := fun w => ⟨incRaw w, hincRaw_Q w⟩
      map_add' := fun w₁ w₂ => Subtype.ext (map_add incRaw w₁ w₂)
      map_smul' := fun r w => Subtype.ext (map_smul incRaw r w) }
  have hinc_inj : Function.Injective inc := by
    intro w₁ w₂ h12
    exact DiagTensor.ext <|
      tensorProduct_map_injective K (mToV.restrictScalars K) (mToV.restrictScalars K)
        hmToV_inj hmToV_inj (congrArg (fun q : Q => q.1.val) h12)
  have hses_ex : ∀ q : Q, α_map q = 0 ↔ q ∈ LinearMap.range inc := by
    intro q
    constructor
    · intro hq0
      have h1 : α₁_raw q.1.val = 0 := by
        rw [← Classical.choose_spec (hα_ex q).1]
        have : Classical.choose (hα_ex q).1 = 0 := congrArg Prod.fst hq0
        rw [this, map_zero]
      have h2 : α₂_raw q.1.val = 0 := by
        rw [← Classical.choose_spec (hα_ex q).2]
        have : Classical.choose (hα_ex q).2 = 0 := congrArg Prod.snd hq0
        rw [this, map_zero]
      refine ⟨⟨TensorProduct.map pM pM q.1.val⟩, Subtype.ext (DiagTensor.ext ?_)⟩
      have hid : (incRaw ⟨TensorProduct.map pM pM q.1.val⟩).val =
          q.1.val - α₁_raw q.1.val ⊗ₜ[K] π_T 1 - π_T 1 ⊗ₜ[K] α₂_raw q.1.val +
            εTensor q.1.val • (π_T 1 ⊗ₜ[K] π_T 1) := by
        have hcomp : (incRaw ⟨TensorProduct.map pM pM q.1.val⟩).val =
            TensorProduct.map ((mToV.restrictScalars K).comp pM) ((mToV.restrictScalars K).comp pM) q.1.val := by
          change TensorProduct.map (mToV.restrictScalars K) (mToV.restrictScalars K)
            (TensorProduct.map pM pM q.1.val) = _
          rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
        rw [hcomp]
        exact tensor_proj_identity (π_T 1) ε_bar ((mToV.restrictScalars K).comp pM) hmToV_pM
          α₁_raw α₂_raw εTensor (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) q.1.val
      change (incRaw ⟨TensorProduct.map pM pM q.1.val⟩).val = q.1.val
      rw [hid, h1, h2, q.2]
      simp
    · rintro ⟨w, rfl⟩
      rcases w with ⟨w⟩
      have h1 : α₁_raw (incRaw ⟨w⟩).val = 0 := by
        change α₁_raw ((TensorProduct.map (mToV.restrictScalars K) (mToV.restrictScalars K)) w) = 0
        induction w using TensorProduct.inductionOn with
        | add w₁ w₂ ih₁ ih₂ =>
          rw [map_add (TensorProduct.map (mToV.restrictScalars K) (mToV.restrictScalars K)),
            map_add α₁_raw, ih₁, ih₂, add_zero]
        | tmul m₁ m₂ =>
          change ε_bar (mToV m₂) • mToV m₁ = 0
          rw [(hmToV_range _).mpr ⟨m₂, rfl⟩, zero_smul]
      have h2 : α₂_raw (incRaw ⟨w⟩).val = 0 := by
        clear h1
        change α₂_raw ((TensorProduct.map (mToV.restrictScalars K) (mToV.restrictScalars K)) w) = 0
        induction w using TensorProduct.inductionOn with
        | add w₁ w₂ ih₁ ih₂ =>
          rw [map_add (TensorProduct.map (mToV.restrictScalars K) (mToV.restrictScalars K)),
            map_add α₂_raw, ih₁, ih₂, add_zero]
        | tmul m₁ m₂ =>
          change ε_bar (mToV m₁) • mToV m₂ = 0
          rw [(hmToV_range _).mpr ⟨m₁, rfl⟩, zero_smul]
      exact Prod.ext
        (hmToV_inj <| by
          change mToV (Classical.choose (hα_ex _).1) = mToV 0
          rw [Classical.choose_spec (hα_ex _).1, map_zero]; exact h1)
        (hmToV_inj <| by
          change mToV (Classical.choose (hα_ex _).2) = mToV 0
          rw [Classical.choose_spec (hα_ex _).2, map_zero]; exact h2)
  exact ⟨inc, α_map, hinc_inj, hα_surj, hses_ex⟩

/-- **Snake-lemma step (Proposition 3)**: Snake lemma on `0 → M_mod ⊗ M_mod → Q → M_mod × M_mod → 0`
proves `torSubmodule φ Q = ⊥`. -/
private lemma step4_Q_tor (K α D : Type) [Field K] [DivisionRing D]
    (φ : MonoidAlgebra K (FreeGroup α) →+* D)
    (S : Finset α)
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α)))
    (hM_tor : torSubmodule φ (augIdeal K (FreeGroup α) ⧸ T) = ⊥)
    (hT₀_bc_inj : Function.Injective (baseChangeMap (M := ↥(T.map (projS K α S)))
      (N := S → MonoidAlgebra K (FreeGroup α)) φ (T.map (projS K α S)).subtype))
    (hT_snd : ∀ x ∈ T, (augSplitEquiv K α S x).2 = 0)
    (hMM_tor :
      torSubmodule φ (DiagTensor K (augIdeal K (FreeGroup α) ⧸ T) (augIdeal K (FreeGroup α) ⧸ T)) = ⊥) :
    torSubmodule φ (kerEpsSubmodule K α T) = ⊥ := by
  obtain ⟨inc, α_map, hinc_inj, hα_surj, hses_ex⟩ := step4_exists_ses K α T
  have hinc_bc_inj : Function.Injective (baseChangeMap φ inc) :=
    step4_inc_bc_inj K α D φ S T hT_snd hT₀_bc_inj inc α_map hinc_inj hα_surj hses_ex
  -- Snake Lemma: `torSubmodule φ Q = ⊥`!
  rw [Submodule.eq_bot_iff]
  intro q hq
  have hα0 : α_map q ∈ torSubmodule φ ((augIdeal K (FreeGroup α) ⧸ T) × (augIdeal K (FreeGroup α) ⧸ T)) := by
    change baseChangeMk φ (α_map q) = 0
    rw [← baseChangeMap_mk]
    have hq0 : baseChangeMk φ q = 0 := hq
    rw [hq0, map_zero]
  rw [torSubmodule_prod_eq_bot φ hM_tor hM_tor, Submodule.mem_bot] at hα0
  obtain ⟨w, rfl⟩ := (hses_ex q).mp hα0
  have hw0 : baseChangeMk φ w = 0 := by
    apply hinc_bc_inj
    rw [baseChangeMap_mk, map_zero]
    exact hq
  have hw_mem : w ∈ torSubmodule φ (DiagTensor K (augIdeal K (FreeGroup α) ⧸ T) (augIdeal K (FreeGroup α) ⧸ T)) := hw0
  rw [hMM_tor, Submodule.mem_bot] at hw_mem
  rw [hw_mem, map_zero]

/-- **Group-like criterion (Proposition 3)**: Hopf coproduct descent + Dedekind's lemma for group-like elements
shows `T = relAugSubmodule K Htilde` for `Htilde = {g ∈ F | g - 1 ∈ T_ideal}`. -/
private lemma step5_step6_rigidity (K α D : Type) [Field K] [DivisionRing D]
    (φ : MonoidAlgebra K (FreeGroup α) →+* D)
    (H : Subgroup (FreeGroup α))
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α)))
    (hT_def : T = Submodule.comap (relAugSubmodule K H).mkQ (torSubmodule φ (AugQuot K H)))
    (hLT : relAugSubmodule K H ≤ T)
    (hQ_tor : torSubmodule φ (kerEpsSubmodule K α T) = ⊥) :
    ∃ Htilde : Subgroup (FreeGroup α), H ≤ Htilde ∧ T = relAugSubmodule K Htilde := by
  classical
  set R := MonoidAlgebra K (FreeGroup α)
  let I := augIdeal K (FreeGroup α)
  let L : Submodule R I := relAugSubmodule K H
  let T_ideal : Ideal R := T.map I.subtype
  let V := R ⧸ T_ideal
  let π_T : R →ₗ[R] V := T_ideal.mkQ
  let ε_bar : V →ₗ[K] K := epsBarMap K α T
  let εTensor : (V ⊗[K] V) →ₗ[K] K := epsTensorMap K α T
  let Q : Submodule R (DiagTensor K V V) := kerEpsSubmodule K α T
  -- Step 5: Hopf coproduct `f = (π_T ⊗ π_T) ∘ Δ : R →ₗ[R] DiagTensor K V V` vanishes on `T_ideal`!
  let f : R →ₗ[R] DiagTensor K V V :=
    let fK : R →ₗ[K] (V ⊗[K] V) :=
      { toFun := fun r => Finsupp.linearCombination K
          (fun g : FreeGroup α => π_T (MonoidAlgebra.single g (1 : K)) ⊗ₜ[K]
            π_T (MonoidAlgebra.single g (1 : K)))
          (MonoidAlgebra.coeffAddEquiv r)
        map_add' := fun a b => by simp [map_add]
        map_smul' := fun c r => by
          change Finsupp.linearCombination K _ (c • MonoidAlgebra.coeffAddEquiv r) = _
          rw [map_smul]; rfl }
    have hfK_single : ∀ (g : FreeGroup α) (c : K),
        fK (MonoidAlgebra.single g c) =
          c • (π_T (MonoidAlgebra.single g (1 : K)) ⊗ₜ[K] π_T (MonoidAlgebra.single g (1 : K))) :=
      fun g c => by simp [fK, MonoidAlgebra.coeffAddEquiv]
    { toFun := fun r => ⟨fK r⟩
      map_add' := fun r₁ r₂ => DiagTensor.ext (fK.map_add r₁ r₂)
      map_smul' := fun r s => by
        apply DiagTensor.ext
        change fK (r * s) = diagRingHom K α r (fK s)
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add r₁ r₂ ih₁ ih₂ =>
          rw [add_mul, map_add, map_add, LinearMap.add_apply, ih₁, ih₂]
        | single x c =>
          induction s using MonoidAlgebra.induction_linear with
          | zero => simp
          | add s₁ s₂ ih₁ ih₂ => rw [mul_add, map_add, map_add, map_add, ih₁, ih₂]
          | single y d =>
            rw [MonoidAlgebra.single_mul_single, hfK_single, hfK_single,
              map_smul, diagRingHom_single_tmul, smul_smul, mul_comm d c]
            congr 1
            have hmul : ∀ z : FreeGroup α, MonoidAlgebra.single x (1 : K) • π_T (MonoidAlgebra.single z (1 : K)) =
                π_T (MonoidAlgebra.single (x * z) (1 : K)) := fun z => by
              change π_T (MonoidAlgebra.single x (1 : K) * MonoidAlgebra.single z (1 : K)) = _
              rw [MonoidAlgebra.single_mul_single, mul_one]
            rw [hmul y] }
  have hf_single : ∀ (g : FreeGroup α) (c : K),
      (f (MonoidAlgebra.single g c)).val =
        c • (π_T (MonoidAlgebra.single g (1 : K)) ⊗ₜ[K] π_T (MonoidAlgebra.single g (1 : K))) :=
    fun g c => by simp [f, MonoidAlgebra.coeffAddEquiv]
  have hgen_aug : ∀ g : FreeGroup α, MonoidAlgebra.single g (1 : K) - 1 ∈ augIdeal K (FreeGroup α) := fun g => by
    change augHom K (FreeGroup α) (MonoidAlgebra.single g (1 : K) - 1) = 0
    rw [map_sub, map_one]; simp [augHom, MonoidAlgebra.liftNCRingHom_single]
  have hgen_rel : ∀ (G : Subgroup (FreeGroup α)) (g : G),
      MonoidAlgebra.single g.1 (1 : K) - 1 ∈ relAugIdeal K G := fun G g => by
    refine Ideal.subset_span ⟨MonoidAlgebra.single g (1 : K) - 1, ?_, ?_⟩
    · change augHom K G (MonoidAlgebra.single g (1 : K) - 1) = 0
      rw [map_sub, map_one]; simp [augHom, MonoidAlgebra.liftNCRingHom_single]
    · rw [map_sub, map_one, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
      rfl
  have hf_L : ∀ r ∈ relAugIdeal K H, f r = 0 := by
    intro r hr
    refine Submodule.span_induction (p := fun y _ => f y = 0) ?_ (map_zero f)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun a b _ hb => by change f (a • b) = 0; rw [map_smul, hb, smul_zero]) hr
    rintro _ ⟨w, hw, rfl⟩
    have hmap_H : ∀ h : H, π_T (MonoidAlgebra.single h.1 (1 : K)) = π_T 1 := fun h => by
      rw [← sub_eq_zero, ← map_sub]
      refine (Submodule.Quotient.mk_eq_zero T_ideal).mpr ?_
      exact ⟨⟨MonoidAlgebra.single h.1 (1 : K) - 1, hgen_aug h.1⟩, hLT (hgen_rel H h), rfl⟩
    have hf_w : ∀ z : MonoidAlgebra K H,
        (f (MonoidAlgebra.mapDomainRingHom K H.subtype z)).val =
          augHom K H z • (π_T 1 ⊗ₜ[K] π_T 1) := by
      intro z
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp; rfl
      | add z₁ z₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, add_smul]
        exact congrArg₂ (· + ·) ih₁ ih₂
      | single h c =>
        simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
          Subgroup.coe_subtype, hf_single, hmap_H h, augHom, MonoidAlgebra.liftNCRingHom_single,
          RingHom.id_apply, MonoidHom.one_apply, mul_one]
    exact DiagTensor.ext (by rw [hf_w w, hw, zero_smul]; rfl)
  have hf_Q : ∀ r : R, εTensor (f r).val = augHom K (FreeGroup α) r := by
    intro r
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp; rfl
    | add r₁ r₂ ih₁ ih₂ =>
      rw [map_add, map_add]
      change εTensor ((f r₁).val + (f r₂).val) = _
      rw [map_add, ih₁, ih₂]
    | single g c =>
      rw [hf_single, map_smul]
      change c * (ε_bar (π_T (MonoidAlgebra.single g (1 : K))) *
        ε_bar (π_T (MonoidAlgebra.single g (1 : K)))) =
        augHom K (FreeGroup α) (MonoidAlgebra.single g c)
      rw [epsBarMap_mk]
      simp [augHom, MonoidAlgebra.liftNCRingHom_single]
  let fI : I →ₗ[R] Q :=
    { toFun := fun x => ⟨f x.1, by change εTensor (f x.1).val = 0; rw [hf_Q]; exact x.2⟩
      map_add' := fun x y => Subtype.ext (map_add f x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul f r x.1) }
  let f_bar : AugQuot K H →ₗ[R] Q :=
    Submodule.liftQ L fI (fun x hx => Subtype.ext (hf_L x.1 hx))
  have hf_T : ∀ r ∈ T_ideal, f r = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hT_def] at hx
    have hmem : f_bar (L.mkQ x) ∈ torSubmodule φ Q := by
      change baseChangeMk φ (f_bar (L.mkQ x)) = 0
      rw [← baseChangeMap_mk]
      have hx0 : baseChangeMk φ (L.mkQ x) = 0 := hx
      rw [hx0, map_zero]
    rw [hQ_tor, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  -- Step 6: Induced coalgebra map `Δ_V : V →ₗ[K] V ⊗[K] V` + Dedekind's Lemma!
  let fValHom : R →+ (V ⊗[K] V) :=
    { toFun := fun r => (f r).val
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun r₁ r₂ => by rw [map_add]; rfl }
  let Δ_V : V →ₗ[K] (V ⊗[K] V) :=
    { toFun := QuotientAddGroup.lift T_ideal.toAddSubgroup fValHom (fun r hr => by
        change (f r).val = 0; rw [hf_T r hr]; rfl)
      map_add' := (QuotientAddGroup.lift T_ideal.toAddSubgroup fValHom (fun r hr => by
        change (f r).val = 0; rw [hf_T r hr]; rfl)).map_add
      map_smul' := fun c v => by
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        change (f (c • r)).val = c • (f r).val
        have hcr : c • r = MonoidAlgebra.single (1 : FreeGroup α) c • r := by
          rw [Algebra.smul_def, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def,
            MonoidAlgebra.smul_single, smul_eq_mul, mul_one]; rfl
        rw [hcr, map_smul]
        change diagRingHom K α (MonoidAlgebra.single (1 : FreeGroup α) c) (f r).val = c • (f r).val
        have hsm : ∀ w : V ⊗[K] V, diagRingHom K α (MonoidAlgebra.single (1 : FreeGroup α) c) w = c • w := fun w => by
          induction w using TensorProduct.inductionOn with
          | add w₁ w₂ ih₁ ih₂ => rw [map_add, smul_add, ih₁, ih₂]
          | tmul u₁ u₂ =>
            rw [diagRingHom_single_tmul, ← MonoidAlgebra.one_def, one_smul, one_smul]
        exact hsm (f r).val }
  have hΔ_V_gl : ∀ g : FreeGroup α,
      Δ_V (π_T (MonoidAlgebra.single g (1 : K))) =
        π_T (MonoidAlgebra.single g (1 : K)) ⊗ₜ[K] π_T (MonoidAlgebra.single g (1 : K)) := by
    intro g
    change (f (MonoidAlgebra.single g (1 : K))).val = _
    rw [hf_single, one_smul]
  have hπ_ne_zero : ∀ g : FreeGroup α, π_T (MonoidAlgebra.single g (1 : K)) ≠ 0 := by
    intro g h0
    have h1 := congrArg ε_bar h0
    rw [epsBarMap_mk, map_zero] at h1
    simp [augHom, MonoidAlgebra.liftNCRingHom_single] at h1
  let Htilde : Subgroup (FreeGroup α) :=
    { carrier := {g | MonoidAlgebra.single g (1 : K) - 1 ∈ T_ideal}
      one_mem' := by
        change MonoidAlgebra.single (1 : FreeGroup α) (1 : K) - 1 ∈ T_ideal
        rw [← MonoidAlgebra.one_def, sub_self]
        exact T_ideal.zero_mem
      mul_mem' := fun {g₁ g₂} h₁ h₂ => by
        change MonoidAlgebra.single (g₁ * g₂) (1 : K) - 1 ∈ T_ideal
        have heq : MonoidAlgebra.single (g₁ * g₂) (1 : K) - 1 =
            MonoidAlgebra.single g₁ (1 : K) * (MonoidAlgebra.single g₂ (1 : K) - 1) +
            (MonoidAlgebra.single g₁ (1 : K) - 1) := by
          rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, mul_one, sub_add_sub_cancel]
        rw [heq]
        exact T_ideal.add_mem (T_ideal.mul_mem_left _ h₂) h₁
      inv_mem' := fun {g} hg => by
        change MonoidAlgebra.single g⁻¹ (1 : K) - 1 ∈ T_ideal
        have heq : MonoidAlgebra.single g⁻¹ (1 : K) - 1 =
            -(MonoidAlgebra.single g⁻¹ (1 : K) * (MonoidAlgebra.single g (1 : K) - 1)) := by
          rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one,
            ← MonoidAlgebra.one_def, neg_sub]
        rw [heq]
        exact T_ideal.neg_mem (T_ideal.mul_mem_left _ hg) }
  have hH_le : H ≤ Htilde := fun h hh =>
    ⟨⟨MonoidAlgebra.single h (1 : K) - 1, hgen_aug h⟩, hLT (hgen_rel H ⟨h, hh⟩), rfl⟩
  have hrel_le_T : relAugIdeal K Htilde ≤ T_ideal := by
    rw [relAugIdeal, Ideal.span_le]
    rintro _ ⟨w, hw, rfl⟩
    have hmod : ∀ z : MonoidAlgebra K Htilde,
        MonoidAlgebra.mapDomainRingHom K Htilde.subtype z -
          MonoidAlgebra.single (1 : FreeGroup α) (augHom K Htilde z) ∈ T_ideal := by
      intro z
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp [T_ideal.zero_mem]
      | add z₁ z₂ ih₁ ih₂ =>
        rw [map_add, map_add, MonoidAlgebra.single_add]
        have heq : (MonoidAlgebra.mapDomainRingHom K Htilde.subtype z₁ +
              MonoidAlgebra.mapDomainRingHom K Htilde.subtype z₂) -
            (MonoidAlgebra.single 1 (augHom K Htilde z₁) +
              MonoidAlgebra.single 1 (augHom K Htilde z₂)) =
            (MonoidAlgebra.mapDomainRingHom K Htilde.subtype z₁ -
              MonoidAlgebra.single 1 (augHom K Htilde z₁)) +
            (MonoidAlgebra.mapDomainRingHom K Htilde.subtype z₂ -
              MonoidAlgebra.single 1 (augHom K Htilde z₂)) := by abel
        rw [heq]; exact T_ideal.add_mem ih₁ ih₂
      | single h c =>
        simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
          Subgroup.coe_subtype, augHom, MonoidAlgebra.liftNCRingHom_single, RingHom.id_apply,
          MonoidHom.one_apply, mul_one]
        have heq : MonoidAlgebra.single h.1 c - MonoidAlgebra.single (1 : FreeGroup α) c =
            MonoidAlgebra.single (1 : FreeGroup α) c * (MonoidAlgebra.single h.1 (1 : K) - 1) := by
          rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul, mul_one]
        rw [heq]
        exact T_ideal.mul_mem_left _ h.2
    have h0 := hmod w
    rw [hw, MonoidAlgebra.single_zero, sub_zero] at h0
    exact h0
  have hT_le_rel : T_ideal ≤ relAugIdeal K Htilde := by
    intro r hr
    let rF : FreeGroup α →₀ K := MonoidAlgebra.coeffAddEquiv r
    let cosetImg : Finset V := rF.support.image (fun g => π_T (MonoidAlgebra.single g (1 : K)))
    have hcoset_rep : ∀ v ∈ cosetImg, ∃ g : FreeGroup α, π_T (MonoidAlgebra.single g (1 : K)) = v := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨g, _, rfl⟩
      exact ⟨g, rfl⟩
    let rep : cosetImg → FreeGroup α := fun v => Classical.choose (hcoset_rep v.1 v.2)
    have hrep : ∀ v : cosetImg, π_T (MonoidAlgebra.single (rep v) (1 : K)) = v.1 := fun v =>
      Classical.choose_spec (hcoset_rep v.1 v.2)
    let coeffSum : cosetImg → K := fun v =>
      ∑ g ∈ rF.support.filter (fun g => π_T (MonoidAlgebra.single g (1 : K)) = v.1), r.coeff g
    have hdiff_mem : r - ∑ v : cosetImg, MonoidAlgebra.single (rep v) (coeffSum v) ∈
        relAugIdeal K Htilde := by
      have hr_eq : r = ∑ v : cosetImg,
          ∑ g ∈ rF.support.filter (fun g => π_T (MonoidAlgebra.single g (1 : K)) = v.1),
            MonoidAlgebra.single g (r.coeff g) := by
        rw [Finset.sum_coe_sort cosetImg (fun v =>
          ∑ g ∈ rF.support.filter (fun g => π_T (MonoidAlgebra.single g (1 : K)) = v),
            MonoidAlgebra.single g (r.coeff g))]
        rw [Finset.sum_fiberwise_of_maps_to
          (g := fun g => π_T (MonoidAlgebra.single g (1 : K)))
          (fun g hg => Finset.mem_image_of_mem (fun x => π_T (MonoidAlgebra.single x (1 : K))) hg)]
        apply MonoidAlgebra.coeffAddEquiv.injective
        rw [map_sum]
        have hsingle : ∀ g : FreeGroup α,
            MonoidAlgebra.coeffAddEquiv (MonoidAlgebra.single g (r.coeff g)) =
              Finsupp.single g (rF g) := fun g => by
          ext x
          change (MonoidAlgebra.single g (r.coeff g)).coeff x = Finsupp.single g (rF g) x
          rw [Finsupp.single_apply]
          by_cases hgx : g = x <;> simp [hgx, MonoidAlgebra.coeff_single, rF]
        simp_rw [hsingle]
        exact (Finsupp.sum_single rF).symm
      have hsub_eq : r - ∑ v : cosetImg, MonoidAlgebra.single (rep v) (coeffSum v) =
          ∑ v : cosetImg,
            ∑ g ∈ rF.support.filter (fun g => π_T (MonoidAlgebra.single g (1 : K)) = v.1),
              MonoidAlgebra.single (rep v) (r.coeff g) *
                (MonoidAlgebra.single ((rep v)⁻¹ * g) (1 : K) - 1) := by
        conv_lhs => rw [hr_eq]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hsing : MonoidAlgebra.single (rep v) (coeffSum v) =
            ∑ g ∈ rF.support.filter (fun g => π_T (MonoidAlgebra.single g (1 : K)) = v.1),
              MonoidAlgebra.single (rep v) (r.coeff g) := by
          dsimp only [coeffSum]
          let sHom : K →+ R :=
            { toFun := MonoidAlgebra.single (rep v)
              map_zero' := MonoidAlgebra.single_zero _
              map_add' := fun a b => MonoidAlgebra.single_add _ a b }
          exact map_sum sHom _ _
        rw [hsing, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, mul_inv_cancel_left, mul_one]
      rw [hsub_eq]
      refine Submodule.sum_mem _ fun v _ => Submodule.sum_mem _ fun g hg => ?_
      have hsame : π_T (MonoidAlgebra.single g (1 : K)) = π_T (MonoidAlgebra.single (rep v) (1 : K)) :=
        (Finset.mem_filter.mp hg).2.trans (hrep v).symm
      have hmemHt : (rep v)⁻¹ * g ∈ Htilde := by
        change MonoidAlgebra.single ((rep v)⁻¹ * g) (1 : K) - 1 ∈ T_ideal
        have hdiffT : MonoidAlgebra.single g (1 : K) - MonoidAlgebra.single (rep v) (1 : K) ∈ T_ideal :=
          (Submodule.Quotient.mk_eq_zero T_ideal).mp (by
            change π_T (MonoidAlgebra.single g (1 : K) - MonoidAlgebra.single (rep v) (1 : K)) = 0
            rw [map_sub]; exact sub_eq_zero.mpr hsame)
        have heq : MonoidAlgebra.single ((rep v)⁻¹ * g) (1 : K) - 1 =
            MonoidAlgebra.single (rep v)⁻¹ (1 : K) *
              (MonoidAlgebra.single g (1 : K) - MonoidAlgebra.single (rep v) (1 : K)) := by
          rw [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
            inv_mul_cancel, mul_one, ← MonoidAlgebra.one_def]
        rw [heq]
        exact T_ideal.mul_mem_left _ hdiffT
      exact Ideal.mul_mem_left _ _ (hgen_rel Htilde ⟨(rep v)⁻¹ * g, hmemHt⟩)
    have hsum_in_T : ∑ v : cosetImg, MonoidAlgebra.single (rep v) (coeffSum v) ∈ T_ideal := by
      have h1 := T_ideal.sub_mem hr (hrel_le_T hdiff_mem)
      simpa using h1
    have hlin0 : ∑ v : cosetImg, coeffSum v • v.1 = 0 := by
      have hπ0 : π_T (∑ v : cosetImg, MonoidAlgebra.single (rep v) (coeffSum v)) = 0 :=
        (Submodule.Quotient.mk_eq_zero T_ideal).mpr hsum_in_T
      rw [map_sum] at hπ0
      rw [← hπ0]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← hrep v]
      have hsing : MonoidAlgebra.single (rep v) (coeffSum v) =
          coeffSum v • MonoidAlgebra.single (rep v) (1 : K) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsing]
      exact ((π_T.restrictScalars K).map_smul (coeffSum v) (MonoidAlgebra.single (rep v) (1 : K))).symm
    have hli : LinearIndependent K (Subtype.val : cosetImg → V) :=
      linearIndependent_grouplike Δ_V cosetImg
        (fun v hv => by rcases hcoset_rep v hv with ⟨g, rfl⟩; exact hπ_ne_zero g)
        (fun v hv => by rcases hcoset_rep v hv with ⟨g, rfl⟩; exact hΔ_V_gl g)
    have hcoeff0 : ∀ v : cosetImg, coeffSum v = 0 :=
      Fintype.linearIndependent_iff.mp hli coeffSum hlin0
    have hsum0 : ∑ v : cosetImg, MonoidAlgebra.single (rep v) (coeffSum v) = 0 :=
      Finset.sum_eq_zero fun v _ => by rw [hcoeff0 v, MonoidAlgebra.single_zero]
    rw [hsum0, sub_zero] at hdiff_mem
    exact hdiff_mem
  refine ⟨Htilde, hH_le, ?_⟩
  ext x
  constructor
  · intro hx; exact hT_le_rel ⟨x, hx, rfl⟩
  · intro hx
    rcases hrel_le_T hx with ⟨y, hy, hyx⟩
    have : x = y := Subtype.ext hyx.symm
    exact this ▸ hy

/-- **Proposition 3 applied with `𝓔 = 𝒟 ⊆ 𝓜` (Step 1 of Theorem 1).**
Let `θ : 𝒟 →+* 𝓜 = K((F, ≺))` be a `K[F]`-ring embedding, `H ≤ ⟨S⟩` for a finite set `S` of free
generators, `L = ^F I_{K[H]}`, and `T = ker(I → I/L → 𝒟 ⊗_R (I/L))` with `I/T` `𝒟`-torsion-free.
Then `T = ^F I_{K[U]}` for a subgroup `U ⊇ H`.

The proof combines the `Tor_1`-vanishing over `𝓜` (which makes `𝓜 ⊗_K (I/T)` and the kernel of the
counit on `V ⊗_K V`, `V = R/T`, `𝒟`-torsion-free) with the coproduct/Dedekind criterion. -/
theorem torsionPreimage_eq_relAugSubmodule (K α D : Type) [Field K] [DivisionRing D]
    (φ : MonoidAlgebra K (FreeGroup α) →+* D) (hφ_inj : Function.Injective φ)
    (θ : D →+* MNSeries K (OrderedFreeGroup α))
    (hθ : θ.comp φ = MNSeries.ofFreeGroupAlgebra K α)
    (H : Subgroup (FreeGroup α)) (S : Finset α)
    (hHS : H ≤ Subgroup.closure (FreeGroup.of '' (S : Set α)))
    (T : Submodule (MonoidAlgebra K (FreeGroup α)) (augIdeal K (FreeGroup α)))
    (hT_def : T = Submodule.comap (relAugSubmodule K H).mkQ (torSubmodule φ (AugQuot K H)))
    (hLT : relAugSubmodule K H ≤ T)
    (hM_tor : torSubmodule φ (augIdeal K (FreeGroup α) ⧸ T) = ⊥) :
    ∃ U : Subgroup (FreeGroup α), H ≤ U ∧ T = relAugSubmodule K U := by
  obtain ⟨hT₀_bc_inj, hT_snd, hMM_tor⟩ :=
    step3_tor_and_flat K α D φ hφ_inj θ hθ H S hHS T hT_def hM_tor
  have hQ_tor := step4_Q_tor K α D φ S T hM_tor hT₀_bc_inj hT_snd hMM_tor
  exact step5_step6_rigidity K α D φ H T hT_def hLT hQ_tor

end MainRigidity

end JaikinZapirain2403
