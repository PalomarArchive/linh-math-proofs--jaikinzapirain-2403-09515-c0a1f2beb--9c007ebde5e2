module

public import CohnUniqueness
public import FreeGroupFir
public import MagnusMalcevNeumann
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# MalcevUniversal: Tor-vanishing over `K((F, ≺))` and the embedding `𝒟 ↪ K((F, ≺))`

* Part 1 — further base-change utilities (free modules, right exactness, short exact sequences
  with vanishing `Tor_1`).
* Part 2 — the standard one-step free resolution
  `0 → ⊕_{x ∈ X} (R ⊗_K N) → R ⊗_K N → N → 0` of any left `K[F]`-module `N`
  (Step 1 of Theorem 1).
* Part 3 — `Tor_1^R(𝓜, N) = 0` for every `R`-submodule `N ≤ 𝓜^d`, via the finiteness of
  `supp(f_x^{(h)})` (a well-ordered set meeting a reverse-well-ordered set) and freeness of
  `I_{K[F]}` on `{x - 1}` (Step 1 of Theorem 1).
* Part 4 — every division `K[F]`-ring satisfying Property (P1) embeds into `𝓜` over `K[F]`, so
  Proposition 3 applies with `𝓔 = 𝒟 ⊆ 𝓜`.
-/

@[expose] public section

namespace JaikinZapirain2403

open scoped Matrix

/-! ### Part 1: Additional `BaseChange` Utilities (Free Modules, Right Exactness, Homotopy, Retraction) -/

section BaseChangeExtra

variable {R E : Type*} [Ring R] [DivisionRing E]

/-- `BaseChange ψ (ι →₀ R) ≃ₗ[E] (ι →₀ E)`. -/
noncomputable def baseChangeFinsuppEquiv (ψ : R →+* E) (ι : Type*) :
    BaseChange ψ (ι →₀ R) ≃ₗ[E] (ι →₀ E) :=
  LinearEquiv.ofLinearMap
    (baseChangeLift ψ (Finsupp.mapRange.addMonoidHom ψ.toAddMonoidHom) (fun r v => by
      ext i
      simp [Finsupp.mapRange.addMonoidHom_apply, smul_eq_mul]))
    (Finsupp.linearCombination E (fun i : ι => baseChangeMk ψ (Finsupp.single i (1 : R))))
    (by
      apply LinearMap.ext
      intro v
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v₁ v₂ ih₁ ih₂ => simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
      | single i e =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.linearCombination_single,
          map_smul, baseChangeLift_mk, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
        change e • Finsupp.single i (ψ 1) = Finsupp.single i e
        rw [map_one, Finsupp.smul_single, smul_eq_mul, mul_one])
    (by
      apply baseChange_ext ψ
      intro v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, baseChangeLift_mk,
        Finsupp.mapRange.addMonoidHom_apply]
      induction v using Finsupp.induction_linear with
      | zero =>
        simp [baseChangeMk_zero]
      | add v₁ v₂ ih₁ ih₂ =>
        rw [Finsupp.mapRange_add (map_add ψ.toAddMonoidHom), map_add, ih₁, ih₂, baseChangeMk_add]
      | single i r =>
        rw [Finsupp.mapRange_single, Finsupp.linearCombination_single]
        change ψ r • baseChangeMk ψ (Finsupp.single i (1 : R)) = baseChangeMk ψ (Finsupp.single i r)
        rw [← baseChangeMk_smul, Finsupp.smul_single, smul_eq_mul, mul_one])

@[simp]
lemma baseChangeFinsuppEquiv_mk (ψ : R →+* E) {ι : Type*} (v : ι →₀ R) :
    baseChangeFinsuppEquiv ψ ι (baseChangeMk ψ v) = v.mapRange ψ (map_zero ψ) := by
  simp [baseChangeFinsuppEquiv, Finsupp.mapRange.addMonoidHom_apply]

@[simp]
lemma baseChangeFinsuppEquiv_symm_single (ψ : R →+* E) {ι : Type*} (i : ι) (e : E) :
    (baseChangeFinsuppEquiv ψ ι).symm (Finsupp.single i e) =
      e • baseChangeMk ψ (Finsupp.single i (1 : R)) := by
  simp [baseChangeFinsuppEquiv]

lemma baseChangeMap_comp {A B C : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (ψ : R →+* E) (g : B →ₗ[R] C) (f : A →ₗ[R] B) :
    baseChangeMap ψ (g.comp f) = (baseChangeMap ψ g).comp (baseChangeMap ψ f) := by
  apply baseChange_ext ψ
  intro a
  simp

lemma baseChangeMap_id {A : Type*} [AddCommGroup A] [Module R A] (ψ : R →+* E) :
    baseChangeMap ψ (LinearMap.id (R := R) (M := A)) = LinearMap.id := by
  apply baseChange_ext ψ
  intro a
  simp

lemma baseChangeMap_add {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    (ψ : R →+* E) (f g : A →ₗ[R] B) :
    baseChangeMap ψ (f + g) = baseChangeMap ψ f + baseChangeMap ψ g := by
  apply baseChange_ext ψ
  intro a
  simp [baseChangeMk_add]

/-- Right exactness of `BaseChange ψ`: for a short exact sequence `A → B → C → 0`,
`range (baseChangeMap ψ i) = ker (baseChangeMap ψ p)`. -/
lemma baseChange_rightExact {A B C : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (ψ : R →+* E) (i : A →ₗ[R] B) (p : B →ₗ[R] C)
    (hp : Function.Surjective p)
    (hex : ∀ b, p b = 0 ↔ b ∈ LinearMap.range i) :
    LinearMap.range (baseChangeMap ψ i) = LinearMap.ker (baseChangeMap ψ p) := by
  let K := LinearMap.range (baseChangeMap ψ i)
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← baseChangeMap_comp]
    have hcomp : p.comp i = 0 := LinearMap.ext fun a => (hex (i a)).mpr ⟨a, rfl⟩
    rw [hcomp]
    have h0 : baseChangeMap ψ (0 : A →ₗ[R] C) = 0 := by
      apply baseChange_ext ψ; intro a; simp [baseChangeMk_zero]
    rw [h0, LinearMap.zero_apply]
  · have hwell : ∀ b₁ b₂ : B, p b₁ = p b₂ →
        Submodule.Quotient.mk (p := K) (baseChangeMk ψ b₁) =
          Submodule.Quotient.mk (p := K) (baseChangeMk ψ b₂) := by
      intro b₁ b₂ h12
      rw [Submodule.Quotient.eq, ← baseChangeMk_sub]
      obtain ⟨a, ha⟩ := (hex (b₁ - b₂)).mp (by rw [map_sub, h12, sub_self])
      exact ⟨baseChangeMk ψ a, by rw [baseChangeMap_mk, ha]⟩
    let sec : C → B := fun c => Classical.choose (hp c)
    have hsec : ∀ c, p (sec c) = c := fun c => Classical.choose_spec (hp c)
    let fC : C →+ (BaseChange ψ B ⧸ K) :=
      { toFun := fun c => Submodule.Quotient.mk (baseChangeMk ψ (sec c))
        map_zero' := by
          have h0 := hwell (sec 0) 0 (by rw [hsec, map_zero])
          rw [h0, baseChangeMk_zero, Submodule.Quotient.mk_zero]
        map_add' := fun c₁ c₂ => by
          have h1 := hwell (sec (c₁ + c₂)) (sec c₁ + sec c₂) (by rw [hsec, map_add, hsec, hsec])
          rw [h1, baseChangeMk_add, Submodule.Quotient.mk_add] }
    have hfC_smul : ∀ (r : R) (c : C), fC (r • c) = ψ r • fC c := by
      intro r c
      have h1 := hwell (sec (r • c)) (r • sec c) (by rw [hsec, map_smul, hsec])
      change Submodule.Quotient.mk (baseChangeMk ψ (sec (r • c))) =
        ψ r • Submodule.Quotient.mk (baseChangeMk ψ (sec c))
      rw [h1, baseChangeMk_smul, Submodule.Quotient.mk_smul]
    let g : BaseChange ψ C →ₗ[E] (BaseChange ψ B ⧸ K) := baseChangeLift ψ fC hfC_smul
    have hgp : g.comp (baseChangeMap ψ p) = K.mkQ := by
      apply baseChange_ext ψ
      intro b
      simp only [LinearMap.comp_apply, baseChangeMap_mk, Submodule.mkQ_apply, g, baseChangeLift_mk]
      exact hwell (sec (p b)) b (hsec (p b))
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hq : K.mkQ u = 0 := by
      rw [← hgp, LinearMap.comp_apply, hu, map_zero]
    exact (Submodule.Quotient.mk_eq_zero K).mp hq

/-- Comparison of two free presentations of the same left `R`-module `N`:
if `0 → P₁ →^δ P₀ →^μ N → 0` has `P₀` free, `δ` injective, and `baseChangeMap ψ δ` injective,
then for any other presentation `0 → J →^j F₀ →^q N → 0` with `F₀` free and `j` injective,
`baseChangeMap ψ j` is also injective. -/
lemma baseChangeMap_injective_of_free_resolution
    {J F₀ P₁ P₀ N ιF ιP : Type*}
    [AddCommGroup J] [Module R J]
    [AddCommGroup F₀] [Module R F₀]
    [AddCommGroup P₁] [Module R P₁]
    [AddCommGroup P₀] [Module R P₀]
    [AddCommGroup N] [Module R N]
    (ψ : R →+* E)
    (eF : F₀ ≃ₗ[R] (ιF →₀ R)) (eP : P₀ ≃ₗ[R] (ιP →₀ R))
    (j : J →ₗ[R] F₀) (q : F₀ →ₗ[R] N)
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hex₁ : ∀ v, q v = 0 ↔ v ∈ LinearMap.range j)
    (δ : P₁ →ₗ[R] P₀) (μ : P₀ →ₗ[R] N)
    (hδ : Function.Injective δ) (hμ : Function.Surjective μ)
    (hex₂ : ∀ v, μ v = 0 ↔ v ∈ LinearMap.range δ)
    (hδ_bc : Function.Injective (baseChangeMap ψ δ)) :
    Function.Injective (baseChangeMap ψ j) := by
  let f₀ : F₀ →ₗ[R] P₀ :=
    (Finsupp.linearCombination R fun i : ιF =>
      Classical.choose (hμ (q (eF.symm (Finsupp.single i 1))))).comp eF.toLinearMap
  have hf₀ : μ.comp f₀ = q := by
    apply LinearMap.ext; intro v
    have hrep : v = eF.symm (eF v) := (eF.symm_apply_apply v).symm
    conv_lhs => rw [hrep]
    conv_rhs => rw [hrep]
    induction eF v using Finsupp.induction_linear with
    | zero => simp
    | add a b iha ihb => simp only [map_add, LinearMap.comp_apply] at iha ihb ⊢; rw [iha, ihb]
    | single i r =>
      simp only [f₀, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        Finsupp.linearCombination_single, map_smul]
      rw [Classical.choose_spec (hμ (q (eF.symm (Finsupp.single i 1))))]
      rw [← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  let g₀ : P₀ →ₗ[R] F₀ :=
    (Finsupp.linearCombination R fun i : ιP =>
      Classical.choose (hq (μ (eP.symm (Finsupp.single i 1))))).comp eP.toLinearMap
  have hg₀ : q.comp g₀ = μ := by
    apply LinearMap.ext; intro v
    have hrep : v = eP.symm (eP v) := (eP.symm_apply_apply v).symm
    conv_lhs => rw [hrep]
    conv_rhs => rw [hrep]
    induction eP v using Finsupp.induction_linear with
    | zero => simp
    | add a b iha ihb => simp only [map_add, LinearMap.comp_apply] at iha ihb ⊢; rw [iha, ihb]
    | single i r =>
      simp only [g₀, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        Finsupp.linearCombination_single, map_smul]
      rw [Classical.choose_spec (hq (μ (eP.symm (Finsupp.single i 1))))]
      rw [← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hf₁_ex : ∀ x : J, ∃ y : P₁, δ y = f₀ (j x) := fun x =>
    (hex₂ (f₀ (j x))).mp <| by
      have := congrArg (fun f => f (j x)) hf₀
      simp only [LinearMap.comp_apply] at this
      rw [this, (hex₁ (j x)).mpr ⟨x, rfl⟩]
  let f₁ : J →ₗ[R] P₁ :=
    { toFun := fun x => Classical.choose (hf₁_ex x)
      map_add' := fun x₁ x₂ => hδ <| by
        rw [Classical.choose_spec (hf₁_ex (x₁ + x₂)), map_add δ, Classical.choose_spec (hf₁_ex x₁),
          Classical.choose_spec (hf₁_ex x₂), map_add, map_add]
      map_smul' := fun r x => hδ <| by
        simp only [RingHom.id_apply]
        rw [Classical.choose_spec (hf₁_ex (r • x)), map_smul δ, Classical.choose_spec (hf₁_ex x),
          map_smul, map_smul] }
  have hδf₁ : δ.comp f₁ = f₀.comp j := LinearMap.ext fun x => Classical.choose_spec (hf₁_ex x)
  have hg₁_ex : ∀ y : P₁, ∃ x : J, j x = g₀ (δ y) := fun y =>
    (hex₁ (g₀ (δ y))).mp <| by
      have := congrArg (fun f => f (δ y)) hg₀
      simp only [LinearMap.comp_apply] at this
      rw [this, (hex₂ (δ y)).mpr ⟨y, rfl⟩]
  let g₁ : P₁ →ₗ[R] J :=
    { toFun := fun y => Classical.choose (hg₁_ex y)
      map_add' := fun y₁ y₂ => hj <| by
        rw [Classical.choose_spec (hg₁_ex (y₁ + y₂)), map_add j, Classical.choose_spec (hg₁_ex y₁),
          Classical.choose_spec (hg₁_ex y₂), map_add, map_add]
      map_smul' := fun r y => hj <| by
        simp only [RingHom.id_apply]
        rw [Classical.choose_spec (hg₁_ex (r • y)), map_smul j, Classical.choose_spec (hg₁_ex y),
          map_smul, map_smul] }
  have hh_ex : ∀ v : F₀, ∃ x : J, j x = v - g₀ (f₀ v) := fun v =>
    (hex₁ (v - g₀ (f₀ v))).mp <| by
      have h1 := congrArg (fun f => f (f₀ v)) hg₀
      have h2 := congrArg (fun f => f v) hf₀
      simp only [LinearMap.comp_apply] at h1 h2
      rw [map_sub, h1, h2, sub_self]
  let h : F₀ →ₗ[R] J :=
    { toFun := fun v => Classical.choose (hh_ex v)
      map_add' := fun v₁ v₂ => hj <| by
        rw [Classical.choose_spec (hh_ex (v₁ + v₂)), map_add j, Classical.choose_spec (hh_ex v₁),
          Classical.choose_spec (hh_ex v₂), map_add, map_add, sub_add_sub_comm]
      map_smul' := fun r v => hj <| by
        simp only [RingHom.id_apply]
        rw [Classical.choose_spec (hh_ex (r • v)), map_smul j, Classical.choose_spec (hh_ex v),
          map_smul, map_smul, smul_sub] }
  have hhomotopy : h.comp j + g₁.comp f₁ = LinearMap.id := by
    apply LinearMap.ext; intro x
    apply hj
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add]
    change j (Classical.choose (hh_ex (j x))) + j (Classical.choose (hg₁_ex (f₁ x))) = j x
    rw [Classical.choose_spec (hh_ex (j x)), Classical.choose_spec (hg₁_ex (f₁ x))]
    change j x - g₀ (f₀ (j x)) + g₀ (δ (Classical.choose (hf₁_ex x))) = j x
    rw [Classical.choose_spec (hf₁_ex x), sub_add_cancel]
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hf1_0 : baseChangeMap ψ f₁ u = 0 := by
    apply hδ_bc
    rw [map_zero, ← LinearMap.comp_apply, ← baseChangeMap_comp, hδf₁, baseChangeMap_comp,
      LinearMap.comp_apply, hu, map_zero]
  have hid := congrArg (fun L => L u) (congrArg (baseChangeMap ψ) hhomotopy)
  rw [baseChangeMap_add, baseChangeMap_comp, baseChangeMap_comp, baseChangeMap_id] at hid
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hid
  rw [hu, map_zero, hf1_0, map_zero, add_zero] at hid
  exact hid.symm

private noncomputable def baseChangeRingHom {D X : Type*} [DivisionRing D]
    {φ : R →+* D} {ψ : R →+* E} (θ : D →+* E) (hθ : θ.comp φ = ψ)
    [AddCommGroup X] [Module R X] : BaseChange φ X →+ BaseChange ψ X :=
  letI : Module D (BaseChange ψ X) := Module.compHom (BaseChange ψ X) θ
  (baseChangeLift φ
    { toFun := fun x => baseChangeMk ψ x
      map_zero' := baseChangeMk_zero ψ
      map_add' := baseChangeMk_add ψ }
    (fun r x => by
      change baseChangeMk ψ (r • x) = θ (φ r) • baseChangeMk ψ x
      rw [← RingHom.comp_apply, hθ, baseChangeMk_smul])).toAddMonoidHom

private lemma baseChangeRingHom_smul {D X : Type*} [DivisionRing D]
    {φ : R →+* D} {ψ : R →+* E} (θ : D →+* E) (hθ : θ.comp φ = ψ)
    [AddCommGroup X] [Module R X] (d : D) (u : BaseChange φ X) :
    baseChangeRingHom θ hθ (d • u) = θ d • baseChangeRingHom θ hθ u := by
  letI : Module D (BaseChange ψ X) := Module.compHom (BaseChange ψ X) θ
  exact (baseChangeLift φ
    { toFun := fun x => baseChangeMk ψ x
      map_zero' := baseChangeMk_zero ψ
      map_add' := baseChangeMk_add ψ }
    (fun r x => by
      change baseChangeMk ψ (r • x) = θ (φ r) • baseChangeMk ψ x
      rw [← RingHom.comp_apply, hθ, baseChangeMk_smul])).map_smul d u

private lemma baseChangeRingHom_mk {D X : Type*} [DivisionRing D]
    {φ : R →+* D} {ψ : R →+* E} (θ : D →+* E) (hθ : θ.comp φ = ψ)
    [AddCommGroup X] [Module R X] (x : X) :
    baseChangeRingHom θ hθ (baseChangeMk φ x) = baseChangeMk ψ x := by
  letI : Module D (BaseChange ψ X) := Module.compHom (BaseChange ψ X) θ
  exact baseChangeLift_mk φ
    { toFun := fun x => baseChangeMk ψ x
      map_zero' := baseChangeMk_zero ψ
      map_add' := baseChangeMk_add ψ }
    (fun r x => by
      change baseChangeMk ψ (r • x) = θ (φ r) • baseChangeMk ψ x
      rw [← RingHom.comp_apply, hθ, baseChangeMk_smul]) x

/-- If `θ : D →+* E` satisfies `θ.comp φ = ψ`, then `BaseChange φ A → BaseChange ψ A` is injective,
so `baseChangeMap ψ f` injective implies `baseChangeMap φ f` injective. -/
lemma baseChangeMap_injective_of_ringHom {D : Type*} [DivisionRing D]
    {φ : R →+* D} {ψ : R →+* E} (θ : D →+* E) (hθ : θ.comp φ = ψ)
    {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (hψ : Function.Injective (baseChangeMap ψ f)) :
    Function.Injective (baseChangeMap φ f) := by
  -- Right `D`-vector space structure on `E` via `θ`
  letI : Module Dᵐᵒᵖ E :=
    { smul := fun d e => e * θ (MulOpposite.unop d)
      one_smul := fun e => by change e * θ 1 = e; rw [map_one, mul_one]
      mul_smul := fun d₁ d₂ e => by
        change e * θ (MulOpposite.unop (d₁ * d₂)) =
          (e * θ (MulOpposite.unop d₂)) * θ (MulOpposite.unop d₁)
        rw [MulOpposite.unop_mul, map_mul, mul_assoc]
      smul_zero := fun _ => zero_mul _
      smul_add := fun _ _ _ => add_mul _ _ _
      add_smul := fun d₁ d₂ e => by
        change e * θ (MulOpposite.unop (d₁ + d₂)) =
          e * θ (MulOpposite.unop d₁) + e * θ (MulOpposite.unop d₂)
        rw [MulOpposite.unop_add, map_add, mul_add]
      zero_smul := fun e => by
        change e * θ 0 = 0
        rw [map_zero, mul_zero] }
  let b := Module.Basis.ofVectorSpace Dᵐᵒᵖ E
  have h1ne : b.repr (1 : E) ≠ 0 := fun h0 =>
    one_ne_zero (b.repr.injective (by rw [h0, map_zero]))
  obtain ⟨i₀, hi₀⟩ : ∃ i, b.repr (1 : E) i ≠ 0 := by
    by_contra h; push Not at h; exact h1ne (Finsupp.ext h)
  let c₀ : Dᵐᵒᵖ := b.repr (1 : E) i₀
  let ρ : E →+ D :=
    { toFun := fun e => MulOpposite.unop (b.repr e i₀ * c₀⁻¹)
      map_zero' := by simp
      map_add' := fun e₁ e₂ => by simp [add_mul] }
  have hρ_one : ρ 1 = 1 := by
    change MulOpposite.unop (c₀ * c₀⁻¹) = 1
    rw [mul_inv_cancel₀ hi₀]; rfl
  have hρ_mul : ∀ (e : E) (d : D), ρ (e * θ d) = ρ e * d := fun e d => by
    have hsm : b.repr (MulOpposite.op d • e) i₀ = MulOpposite.op d * b.repr e i₀ := by
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    change MulOpposite.unop (b.repr (MulOpposite.op d • e) i₀ * c₀⁻¹) =
      MulOpposite.unop (b.repr e i₀ * c₀⁻¹) * d
    rw [hsm, mul_assoc, MulOpposite.unop_mul, MulOpposite.unop_op]
  -- Retraction `ret : BaseChange ψ A →+ BaseChange φ A`
  let retRaw : (A →₀ E) →+ BaseChange φ A :=
    Finsupp.liftAddHom fun a =>
      { toFun := fun e => ρ e • baseChangeMk φ a
        map_zero' := by simp
        map_add' := fun e₁ e₂ => by simp [add_smul] }
  have hret_smul : ∀ g ∈ baseChangeRel ψ A, ∀ e : E, retRaw (e • g) = 0 := by
    intro g hg
    refine Submodule.span_induction
      (p := fun g _ => ∀ e : E, retRaw (e • g) = 0) ?_
      (fun e => by simp)
      (fun x y _ _ hx hy e => by rw [smul_add, map_add, hx e, hy e, add_zero])
      (fun e' x _ hx e => by rw [smul_smul]; exact hx (e * e')) hg
    rintro _ (⟨a₁, a₂, rfl⟩ | ⟨r, a, rfl⟩) e
    · simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one, map_sub,
        retRaw, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        baseChangeMk_add, smul_add]
      abel
    · simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one, map_sub,
        retRaw, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        baseChangeMk_smul]
      rw [← hθ, RingHom.comp_apply, hρ_mul, mul_smul, sub_self]
  let ret : BaseChange ψ A →+ BaseChange φ A :=
    QuotientAddGroup.lift (baseChangeRel ψ A).toAddSubgroup retRaw (fun g hg => by
      simpa using hret_smul g hg 1)
  have hret_ι : ∀ u : BaseChange φ A, ret (baseChangeRingHom θ hθ u) = u := by
    intro u
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, ih₁, ih₂]
    | single a d =>
      have hmk : (Submodule.Quotient.mk (Finsupp.single a d) : BaseChange φ A) =
          d • baseChangeMk φ a := by
        rw [baseChangeMk, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hmk, baseChangeRingHom_smul, baseChangeRingHom_mk]
      have hmk' : θ d • baseChangeMk ψ a = Submodule.Quotient.mk (Finsupp.single a (θ d)) := by
        rw [baseChangeMk, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hmk']
      have hret_mk : ret (Submodule.Quotient.mk (Finsupp.single a (θ d))) =
          ρ (θ d) • baseChangeMk φ a := by
        change QuotientAddGroup.lift (baseChangeRel ψ A).toAddSubgroup retRaw _
          (QuotientAddGroup.mk (Finsupp.single a (θ d))) = _
        rw [QuotientAddGroup.lift_mk]
        simp [retRaw]
      rw [hret_mk, ← one_mul (θ d), hρ_mul, hρ_one, one_mul]
  have hι_nat : ∀ u : BaseChange φ A,
      baseChangeRingHom θ hθ (baseChangeMap φ f u) = baseChangeMap ψ f (baseChangeRingHom θ hθ u) := by
    intro u
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
    | single a d =>
      have hmk : (Submodule.Quotient.mk (Finsupp.single a d) : BaseChange φ A) =
          d • baseChangeMk φ a := by
        rw [baseChangeMk, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hmk, map_smul, baseChangeRingHom_smul, baseChangeMap_mk, baseChangeRingHom_mk,
        baseChangeRingHom_smul, baseChangeRingHom_mk, map_smul, baseChangeMap_mk]
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h1 : baseChangeMap ψ f (baseChangeRingHom θ hθ u) = 0 := by rw [← hι_nat, hu, map_zero]
  have h2 : baseChangeRingHom θ hθ u = 0 := hψ (h1.trans (map_zero _).symm)
  rw [← hret_ι u, h2, map_zero]

/-- If `0 → A →^i B →^p C → 0` is short exact and `0 → K →^j P →^q C → 0` is a free presentation
with `baseChangeMap φ j` injective, then `baseChangeMap φ i` is injective. -/
lemma baseChangeMap_injective_of_ses_tor_zero
    {A B C K P ιP : Type*}
    [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]
    [AddCommGroup K] [Module R K]
    [AddCommGroup P] [Module R P]
    (φ : R →+* E)
    (i : A →ₗ[R] B) (p : B →ₗ[R] C)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : ∀ b, p b = 0 ↔ b ∈ LinearMap.range i)
    (eP : P ≃ₗ[R] (ιP →₀ R))
    (j : K →ₗ[R] P) (q : P →ₗ[R] C)
    (hq : Function.Surjective q)
    (hexP : ∀ v, q v = 0 ↔ v ∈ LinearMap.range j)
    (hj_bc : Function.Injective (baseChangeMap φ j)) :
    Function.Injective (baseChangeMap φ i) := by
  -- Lift `q` along surjective `p` using freeness of `P`
  let s : P →ₗ[R] B :=
    (Finsupp.linearCombination R fun k : ιP =>
      Classical.choose (hp (q (eP.symm (Finsupp.single k 1))))).comp eP.toLinearMap
  have hps : p.comp s = q := by
    apply LinearMap.ext; intro v
    have hrep : v = eP.symm (eP v) := (eP.symm_apply_apply v).symm
    conv_lhs => rw [hrep]
    conv_rhs => rw [hrep]
    induction eP v using Finsupp.induction_linear with
    | zero => simp
    | add a b iha ihb => simp only [map_add, LinearMap.comp_apply] at iha ihb ⊢; rw [iha, ihb]
    | single k r =>
      simp only [s, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        Finsupp.linearCombination_single, map_smul]
      rw [Classical.choose_spec (hp (q (eP.symm (Finsupp.single k 1))))]
      rw [← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  -- Induced `t : K →ₗ[R] A` with `i ∘ t = s ∘ j`
  have ht_ex : ∀ k : K, ∃ a : A, i a = s (j k) := fun k =>
    (hex (s (j k))).mp <| by
      have := congrArg (fun f => f (j k)) hps
      simp only [LinearMap.comp_apply] at this
      rw [this, (hexP (j k)).mpr ⟨k, rfl⟩]
  let t : K →ₗ[R] A :=
    { toFun := fun k => Classical.choose (ht_ex k)
      map_add' := fun k₁ k₂ => hi <| by
        rw [Classical.choose_spec (ht_ex (k₁ + k₂)), map_add i, Classical.choose_spec (ht_ex k₁),
          Classical.choose_spec (ht_ex k₂), map_add, map_add]
      map_smul' := fun r k => hi <| by
        simp only [RingHom.id_apply]
        rw [Classical.choose_spec (ht_ex (r • k)), map_smul i, Classical.choose_spec (ht_ex k),
          map_smul, map_smul] }
  have hit : i.comp t = s.comp j := LinearMap.ext fun k => Classical.choose_spec (ht_ex k)
  -- Since `E` is a division ring and `baseChangeMap φ j` is injective, it has a left inverse `r`
  obtain ⟨r, hr⟩ : ∃ r : BaseChange φ P →ₗ[E] BaseChange φ K,
      r.comp (baseChangeMap φ j) = LinearMap.id :=
    (baseChangeMap φ j).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj_bc)
  -- Every `b : B` can be decomposed as `b = i a + s v`
  have hdecomp : ∀ b : B, ∃ p' : A × P, i p'.1 + s p'.2 = b := fun b => by
    obtain ⟨v, hv⟩ := hq (p b)
    have hker : p (b - s v) = 0 := by
      rw [map_sub]
      have := congrArg (fun f => f v) hps
      simp only [LinearMap.comp_apply] at this
      rw [this, hv, sub_self]
    obtain ⟨a, ha⟩ := (hex (b - s v)).mp hker
    exact ⟨(a, v), by rw [ha, sub_add_cancel]⟩
  have hwell : ∀ a₁ a₂ v₁ v₂, i a₁ + s v₁ = i a₂ + s v₂ →
      baseChangeMk φ a₁ + baseChangeMap φ t (r (baseChangeMk φ v₁)) =
        baseChangeMk φ a₂ + baseChangeMap φ t (r (baseChangeMk φ v₂)) := by
    intro a₁ a₂ v₁ v₂ heq
    have hdiff : i (a₁ - a₂) + s (v₁ - v₂) = 0 := by
      rw [map_sub, map_sub]
      calc i a₁ - i a₂ + (s v₁ - s v₂) = (i a₁ + s v₁) - (i a₂ + s v₂) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    have hqv : q (v₁ - v₂) = 0 := by
      have h1 := congrArg p hdiff
      have h2 := congrArg (fun f => f (v₁ - v₂)) hps
      simp only [LinearMap.comp_apply, map_add, map_zero] at h1 h2
      rw [(hex (i (a₁ - a₂))).mpr ⟨a₁ - a₂, rfl⟩, zero_add, h2] at h1
      exact h1
    obtain ⟨k, hk⟩ := (hexP (v₁ - v₂)).mp hqv
    have ha_eq : a₁ - a₂ = -t k := hi <| by
      rw [map_neg, ← LinearMap.comp_apply, hit, LinearMap.comp_apply, hk]
      exact eq_neg_of_add_eq_zero_left hdiff
    have h1 : baseChangeMk φ (a₁ - a₂) + baseChangeMap φ t (r (baseChangeMk φ (v₁ - v₂))) = 0 := by
      have hrj : r (baseChangeMap φ j (baseChangeMk φ k)) = baseChangeMk φ k :=
        congrArg (fun L => L (baseChangeMk φ k)) hr
      rw [ha_eq, ← hk, baseChangeMk_neg, ← baseChangeMap_mk φ j k, hrj, baseChangeMap_mk, neg_add_cancel]
    rw [baseChangeMk_sub, baseChangeMk_sub, map_sub, map_sub] at h1
    exact sub_eq_zero.mp (by
      calc (baseChangeMk φ a₁ + baseChangeMap φ t (r (baseChangeMk φ v₁))) -
            (baseChangeMk φ a₂ + baseChangeMap φ t (r (baseChangeMk φ v₂)))
          = (baseChangeMk φ a₁ - baseChangeMk φ a₂) +
            (baseChangeMap φ t (r (baseChangeMk φ v₁)) - baseChangeMap φ t (r (baseChangeMk φ v₂))) := by abel
        _ = 0 := h1)
  let pick (b : B) : A × P := Classical.choose (hdecomp b)
  have hpick : ∀ b, i (pick b).1 + s (pick b).2 = b := fun b => Classical.choose_spec (hdecomp b)
  let fB : B →+ BaseChange φ A :=
    { toFun := fun b => baseChangeMk φ (pick b).1 + baseChangeMap φ t (r (baseChangeMk φ (pick b).2))
      map_zero' := by
        have h0 := hwell (pick 0).1 0 (pick 0).2 0 (by rw [hpick, map_zero, map_zero, add_zero])
        rw [h0, baseChangeMk_zero, baseChangeMk_zero, map_zero, map_zero, add_zero]
      map_add' := fun b₁ b₂ => by
        have h1 := hwell (pick (b₁ + b₂)).1 ((pick b₁).1 + (pick b₂).1)
          (pick (b₁ + b₂)).2 ((pick b₁).2 + (pick b₂).2) (by
            rw [hpick, map_add, map_add]
            calc b₁ + b₂ = (i (pick b₁).1 + s (pick b₁).2) + (i (pick b₂).1 + s (pick b₂).2) := by
                  rw [hpick, hpick]
              _ = (i (pick b₁).1 + i (pick b₂).1) + (s (pick b₁).2 + s (pick b₂).2) := by abel)
        rw [h1, baseChangeMk_add, baseChangeMk_add, map_add, map_add]; abel }
  have hfB_smul : ∀ (c : R) (b : B), fB (c • b) = φ c • fB b := fun c b => by
    have h1 := hwell (pick (c • b)).1 (c • (pick b).1) (pick (c • b)).2 (c • (pick b).2) (by
      rw [hpick, map_smul, map_smul, ← smul_add, hpick])
    change baseChangeMk φ (pick (c • b)).1 + baseChangeMap φ t (r (baseChangeMk φ (pick (c • b)).2)) =
      φ c • (baseChangeMk φ (pick b).1 + baseChangeMap φ t (r (baseChangeMk φ (pick b).2)))
    rw [h1, baseChangeMk_smul, baseChangeMk_smul, map_smul, map_smul, smul_add]
  let ret : BaseChange φ B →ₗ[E] BaseChange φ A := baseChangeLift φ fB hfB_smul
  have hret_i : ret.comp (baseChangeMap φ i) = LinearMap.id := by
    apply baseChange_ext φ
    intro a
    simp only [LinearMap.comp_apply, LinearMap.id_apply, baseChangeMap_mk, ret, baseChangeLift_mk]
    change baseChangeMk φ (pick (i a)).1 + baseChangeMap φ t (r (baseChangeMk φ (pick (i a)).2)) =
      baseChangeMk φ a
    have h1 := hwell (pick (i a)).1 a (pick (i a)).2 0 (by rw [hpick, map_zero, add_zero])
    rw [h1, baseChangeMk_zero, map_zero, map_zero, add_zero]
  intro u₁ u₂ h12
  have h := congrArg ret h12
  have hL : ret (baseChangeMap φ i u₁) = u₁ := congrArg (fun L => L u₁) hret_i
  have hR : ret (baseChangeMap φ i u₂) = u₂ := congrArg (fun L => L u₂) hret_i
  rw [hL, hR] at h
  exact h

end BaseChangeExtra

/-! ### Part 2: Standard 1-Step Free Resolution of Any Left `K[F]`-Module `N` -/

section FreeGroupResolution

variable (K α : Type*) [Field K]

/-- Semidirect product `FreeGroup α × (N →ₗ[K] ((α × ι) →₀ K[F]))` for constructing the
explicit `K`-linear contracting homotopy `σ_N` of the Fox-bimodule resolution. -/
structure BimodSemi (ι N : Type*) [AddCommGroup N]
    [Module (MonoidAlgebra K (FreeGroup α)) N] [Module K N]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) N] where
  fst : FreeGroup α
  snd : N →ₗ[K] ((α × ι) →₀ MonoidAlgebra K (FreeGroup α))

private lemma single_one_smul_eq {N : Type*} [AddCommGroup N]
    [Module (MonoidAlgebra K (FreeGroup α)) N] [Module K N]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) N] (c : K) (y : N) :
    MonoidAlgebra.single (1 : FreeGroup α) c • y = c • y := by
  have h1 : MonoidAlgebra.single (1 : FreeGroup α) c = c • (1 : MonoidAlgebra K (FreeGroup α)) := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h1, smul_assoc, one_smul]

private noncomputable def leftGroupAction {N : Type*} [AddCommGroup N]
    [Module (MonoidAlgebra K (FreeGroup α)) N] [Module K N]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) N] (g : FreeGroup α) : N →ₗ[K] N where
  toFun y := MonoidAlgebra.single g (1 : K) • y
  map_add' y₁ y₂ := smul_add _ y₁ y₂
  map_smul' c y := by
    simp only [RingHom.id_apply]
    rw [← single_one_smul_eq K α c y, ← single_one_smul_eq K α c, smul_smul, smul_smul,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one, one_mul, mul_one, one_mul]

private noncomputable def leftGroupActionFinsupp {ι : Type*} (g : FreeGroup α) :
    ((α × ι) →₀ MonoidAlgebra K (FreeGroup α)) →ₗ[K]
      ((α × ι) →₀ MonoidAlgebra K (FreeGroup α)) where
  toFun v := MonoidAlgebra.single g (1 : K) • v
  map_add' v₁ v₂ := smul_add _ v₁ v₂
  map_smul' c v := by
    simp only [RingHom.id_apply]
    refine Finsupp.ext fun p => ?_
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Algebra.mul_smul_comm]

private noncomputable instance instGroupBimodSemi {ι N : Type*} [AddCommGroup N]
    [Module (MonoidAlgebra K (FreeGroup α)) N] [Module K N]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) N] :
    Group (BimodSemi K α ι N) where
  one := ⟨1, 0⟩
  mul x y := ⟨x.fst * y.fst,
    (leftGroupActionFinsupp K α x.fst).comp y.snd + x.snd.comp (leftGroupAction K α y.fst)⟩
  inv x := ⟨x.fst⁻¹, -((leftGroupActionFinsupp K α x.fst⁻¹).comp
    (x.snd.comp (leftGroupAction K α x.fst⁻¹)))⟩
  mul_assoc x y z := by
    rcases x with ⟨g₁, D₁⟩; rcases y with ⟨g₂, D₂⟩; rcases z with ⟨g₃, D₃⟩
    apply congrArg₂ BimodSemi.mk
    · exact mul_assoc g₁ g₂ g₃
    · apply LinearMap.ext; intro u
      change MonoidAlgebra.single (g₁ * g₂) (1 : K) • D₃ u +
          (MonoidAlgebra.single g₁ (1 : K) • D₂ (MonoidAlgebra.single g₃ (1 : K) • u) +
           D₁ (MonoidAlgebra.single g₂ (1 : K) • (MonoidAlgebra.single g₃ (1 : K) • u))) =
        MonoidAlgebra.single g₁ (1 : K) • (MonoidAlgebra.single g₂ (1 : K) • D₃ u +
          D₂ (MonoidAlgebra.single g₃ (1 : K) • u)) +
        D₁ (MonoidAlgebra.single (g₂ * g₃) (1 : K) • u)
      rw [smul_add, smul_smul, smul_smul, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, mul_one, add_assoc]
  one_mul x := by
    rcases x with ⟨g, D⟩
    apply congrArg₂ BimodSemi.mk
    · exact one_mul g
    · apply LinearMap.ext; intro u
      change MonoidAlgebra.single (1 : FreeGroup α) (1 : K) • D u + 0 = D u
      rw [add_zero, ← MonoidAlgebra.one_def, one_smul]
  mul_one x := by
    rcases x with ⟨g, D⟩
    apply congrArg₂ BimodSemi.mk
    · exact mul_one g
    · apply LinearMap.ext; intro u
      change MonoidAlgebra.single g (1 : K) • (0 : ((α × ι) →₀ MonoidAlgebra K (FreeGroup α))) +
          D (MonoidAlgebra.single (1 : FreeGroup α) (1 : K) • u) = D u
      rw [smul_zero, zero_add, ← MonoidAlgebra.one_def, one_smul]
  inv_mul_cancel x := by
    rcases x with ⟨g, D⟩
    apply congrArg₂ BimodSemi.mk
    · exact inv_mul_cancel g
    · apply LinearMap.ext; intro u
      change MonoidAlgebra.single g⁻¹ (1 : K) • D u +
          -(MonoidAlgebra.single g⁻¹ (1 : K) •
            D (MonoidAlgebra.single g⁻¹ (1 : K) • (MonoidAlgebra.single g (1 : K) • u))) = 0
      rw [smul_smul, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one,
        ← MonoidAlgebra.one_def, one_smul, add_neg_cancel]

/-- The standard 1-step free left `K[F]`-resolution `0 → (α × ι →₀ R) →^δ (ι →₀ R) →^μ N → 0`
associated to a `K`-basis `e` of any left `K[F]`-module `N`. -/
noncomputable def stdResMu {ι N : Type*} [AddCommGroup N]
    [Module (MonoidAlgebra K (FreeGroup α)) N] [Module K N]
    (e : Module.Basis ι K N) : (ι →₀ MonoidAlgebra K (FreeGroup α)) →ₗ[MonoidAlgebra K (FreeGroup α)] N :=
  Finsupp.linearCombination (MonoidAlgebra K (FreeGroup α)) e

noncomputable def stdResDelta {ι N : Type*} [AddCommGroup N]
    [Module (MonoidAlgebra K (FreeGroup α)) N] [Module K N]
    (e : Module.Basis ι K N) :
    ((α × ι) →₀ MonoidAlgebra K (FreeGroup α)) →ₗ[MonoidAlgebra K (FreeGroup α)]
      (ι →₀ MonoidAlgebra K (FreeGroup α)) :=
  Finsupp.linearCombination (MonoidAlgebra K (FreeGroup α)) fun p : α × ι =>
    Finsupp.single p.2 (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K)) -
      (e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2)).mapRange
        (fun c => MonoidAlgebra.single (1 : FreeGroup α) c) (by simp)

lemma stdResMu_surjective {ι N : Type*} [AddCommGroup N]
    [Module (MonoidAlgebra K (FreeGroup α)) N] [Module K N]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) N]
    (e : Module.Basis ι K N) : Function.Surjective (stdResMu K α e) := by
  intro y
  refine ⟨(e.repr y).mapRange (fun c => MonoidAlgebra.single (1 : FreeGroup α) c) (by simp), ?_⟩
  change Finsupp.linearCombination _ e
    ((e.repr y).mapRange (fun c => MonoidAlgebra.single (1 : FreeGroup α) c) (by simp)) = y
  rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intro _; simp)]
  have hsum : (e.repr y).sum (fun i c => MonoidAlgebra.single (1 : FreeGroup α) c • e i) =
      (e.repr y).sum (fun i c => c • e i) := by
    refine Finsupp.sum_congr fun i _ => single_one_smul_eq K α _ _
  rw [hsum, ← Finsupp.linearCombination_apply, e.linearCombination_repr]

lemma stdResMu_comp_stdResDelta {ι N : Type*} [AddCommGroup N]
    [Module (MonoidAlgebra K (FreeGroup α)) N] [Module K N]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) N]
    (e : Module.Basis ι K N) :
    (stdResMu K α e).comp (stdResDelta K α e) = 0 := by
  apply Finsupp.lhom_ext'
  intro p
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
    stdResDelta, Finsupp.linearCombination_single, one_smul, map_sub, stdResMu]
  rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intro _; simp)]
  have hsum : (e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2)).sum
      (fun i c => MonoidAlgebra.single (1 : FreeGroup α) c • e i) =
      (e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2)).sum
      (fun i c => c • e i) :=
    Finsupp.sum_congr fun i _ => single_one_smul_eq K α _ _
  rw [hsum, ← Finsupp.linearCombination_apply, e.linearCombination_repr, sub_self]

lemma stdRes_exact_and_injective {ι N : Type*} [AddCommGroup N]
    [Module (MonoidAlgebra K (FreeGroup α)) N] [Module K N]
    [IsScalarTower K (MonoidAlgebra K (FreeGroup α)) N]
    (e : Module.Basis ι K N) :
    Function.Injective (stdResDelta K α e) ∧
    ∀ v, stdResMu K α e v = 0 ↔ v ∈ LinearMap.range (stdResDelta K α e) := by
  -- Build the cocycle `φ_N : FreeGroup α → (N →ₗ[K] ((α × ι) →₀ R))` via `BimodSemi`
  let hom : FreeGroup α →* BimodSemi K α ι N :=
    FreeGroup.lift fun x =>
      ⟨FreeGroup.of x,
        (Finsupp.linearCombination K (fun i : ι =>
          Finsupp.single (x, i) (1 : MonoidAlgebra K (FreeGroup α)))).comp e.repr.toLinearMap⟩
  have hfst : ∀ g, (hom g).fst = g := by
    intro g
    refine FreeGroup.induction_on g (by simp [hom]; rfl) (fun x => by simp [hom])
      (fun x _ => by simp [hom]; rfl) (fun x y hx hy => by
        rw [map_mul]; change (hom x).fst * (hom y).fst = x * y; rw [hx, hy])
  let cocyc (g : FreeGroup α) : N →ₗ[K] ((α × ι) →₀ MonoidAlgebra K (FreeGroup α)) := (hom g).snd
  have hcocyc_one : cocyc 1 = 0 := by simp [cocyc, map_one]; rfl
  have hcocyc_of : ∀ (x : α) (i : ι), cocyc (FreeGroup.of x) (e i) = Finsupp.single (x, i) 1 := by
    intro x i
    simp [cocyc, hom]
  have hcocyc_mul : ∀ (g h : FreeGroup α) (y : N),
      cocyc (g * h) y = MonoidAlgebra.single g (1 : K) • cocyc h y +
        cocyc g (MonoidAlgebra.single h (1 : K) • y) := by
    intro g h y
    have hmul : hom (g * h) = hom g * hom h := map_mul hom g h
    have hsnd : (hom (g * h)).snd y = (hom g * hom h).snd y := congrArg (fun z => z.snd y) hmul
    change (hom (g * h)).snd y =
      MonoidAlgebra.single g (1 : K) • (hom h).snd y + (hom g).snd (MonoidAlgebra.single h (1 : K) • y)
    rw [hsnd]
    change MonoidAlgebra.single (hom g).fst (1 : K) • (hom h).snd y +
      (hom g).snd (MonoidAlgebra.single (hom h).fst (1 : K) • y) = _
    rw [hfst g, hfst h]
  -- Cocycle identity: `stdResDelta (cocyc g y) = (g • e.repr y) - (1 • e.repr (g • y))`
  let embedG (g : FreeGroup α) (y : N) : ι →₀ MonoidAlgebra K (FreeGroup α) :=
    (e.repr y).mapRange (fun c => MonoidAlgebra.single g c) (by simp)
  have hembed_zero : ∀ g, embedG g 0 = 0 := fun g => by
    refine Finsupp.ext fun i => ?_; simp [embedG]
  have hembed_add : ∀ g y₁ y₂, embedG g (y₁ + y₂) = embedG g y₁ + embedG g y₂ := by
    intro g y₁ y₂
    refine Finsupp.ext fun i => ?_
    simp [embedG, map_add, MonoidAlgebra.single_add]
  have hembed_smul_K : ∀ g (c : K) y, embedG g (c • y) = c • embedG g y := by
    intro g c y
    refine Finsupp.ext fun i => ?_
    simp [embedG, MonoidAlgebra.smul_single]
  have hembed_sum : ∀ (g : FreeGroup α) (s : Finset ι) (F : ι → N),
      embedG g (∑ i ∈ s, F i) = ∑ i ∈ s, embedG g (F i) := by
    intro g s F
    induction s using Finset.cons_induction with
    | empty => simp [hembed_zero]
    | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, hembed_add, ih]
  have hembed_smul : ∀ g h y, MonoidAlgebra.single g (1 : K) • embedG h y = embedG (g * h) y := by
    intro g h y
    refine Finsupp.ext fun i => ?_
    simp [embedG, MonoidAlgebra.single_mul_single]
  have hdelta_cocyc : ∀ (g : FreeGroup α) (y : N),
      stdResDelta K α e (cocyc g y) = embedG g y - embedG 1 (MonoidAlgebra.single g (1 : K) • y) := by
    intro g
    refine FreeGroup.induction_on g ?_ ?_ ?_ ?_
    · intro y
      rw [hcocyc_one, LinearMap.zero_apply, map_zero, ← MonoidAlgebra.one_def, one_smul, sub_self]
    · intro x y
      have hlin : ∀ z : N, stdResDelta K α e (cocyc (FreeGroup.of x) z) =
          embedG (FreeGroup.of x) z - embedG 1 (MonoidAlgebra.single (FreeGroup.of x) (1 : K) • z) := by
        intro z
        rw [← e.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum]
        -- Check on each basis vector `e i`
        have hstep : ∀ i : ι,
            stdResDelta K α e (cocyc (FreeGroup.of x) (e i)) =
              embedG (FreeGroup.of x) (e i) -
                embedG 1 (MonoidAlgebra.single (FreeGroup.of x) (1 : K) • e i) := by
          intro i
          rw [hcocyc_of, stdResDelta, Finsupp.linearCombination_single, one_smul]
          congr 1
          refine Finsupp.ext fun j => ?_
          simp only [embedG, Finsupp.mapRange_apply, e.repr_self]
          by_cases hji : i = j
          · subst hji; simp
          · simp [hji]
        have hLHS : stdResDelta K α e (cocyc (FreeGroup.of x) (∑ i ∈ (e.repr z).support, (e.repr z) i • e i)) =
            ∑ i ∈ (e.repr z).support, (e.repr z) i • stdResDelta K α e (cocyc (FreeGroup.of x) (e i)) := by
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, ← single_one_smul_eq K α ((e.repr z) i), map_smul, single_one_smul_eq]
        have hRHS1 : embedG (FreeGroup.of x) (∑ i ∈ (e.repr z).support, (e.repr z) i • e i) =
            ∑ i ∈ (e.repr z).support, (e.repr z) i • embedG (FreeGroup.of x) (e i) := by
          rw [hembed_sum]
          exact Finset.sum_congr rfl fun i _ => hembed_smul_K _ _ _
        have hRHS2 : embedG 1 (MonoidAlgebra.single (FreeGroup.of x) (1 : K) •
              ∑ i ∈ (e.repr z).support, (e.repr z) i • e i) =
            ∑ i ∈ (e.repr z).support, (e.repr z) i •
              embedG 1 (MonoidAlgebra.single (FreeGroup.of x) (1 : K) • e i) := by
          rw [Finset.smul_sum, hembed_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hcomm : MonoidAlgebra.single (FreeGroup.of x) (1 : K) • ((e.repr z) i • e i) =
              (e.repr z) i • (MonoidAlgebra.single (FreeGroup.of x) (1 : K) • e i) := by
            rw [← single_one_smul_eq K α ((e.repr z) i), ← single_one_smul_eq K α ((e.repr z) i),
              smul_smul, smul_smul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
              mul_one, one_mul, one_mul, mul_one]
          rw [hcomm, hembed_smul_K]
        change stdResDelta K α e (cocyc (FreeGroup.of x) (∑ i ∈ (e.repr z).support, (e.repr z) i • e i)) =
          embedG (FreeGroup.of x) (∑ i ∈ (e.repr z).support, (e.repr z) i • e i) -
            embedG 1 (MonoidAlgebra.single (FreeGroup.of x) (1 : K) •
              ∑ i ∈ (e.repr z).support, (e.repr z) i • e i)
        rw [hLHS, hRHS1, hRHS2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [hstep i, smul_sub]
      exact hlin y
    · intro x hx y
      have h0 := hcocyc_mul (FreeGroup.of x)⁻¹ (FreeGroup.of x) (MonoidAlgebra.single (FreeGroup.of x)⁻¹ (1 : K) • y)
      rw [inv_mul_cancel, hcocyc_one, LinearMap.zero_apply, smul_smul, MonoidAlgebra.single_mul_single,
        mul_inv_cancel, mul_one, ← MonoidAlgebra.one_def, one_smul] at h0
      have hcocyc_inv : cocyc (FreeGroup.of x)⁻¹ y =
          -(MonoidAlgebra.single (FreeGroup.of x)⁻¹ (1 : K) •
            cocyc (FreeGroup.of x) (MonoidAlgebra.single (FreeGroup.of x)⁻¹ (1 : K) • y)) :=
        (eq_neg_of_add_eq_zero_right h0.symm)
      rw [hcocyc_inv, map_neg, map_smul, hx, smul_sub, hembed_smul, hembed_smul, inv_mul_cancel,
        mul_one, smul_smul, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one,
        ← MonoidAlgebra.one_def, one_smul, neg_sub]
    · intro g₁ g₂ ih₁ ih₂ y
      rw [hcocyc_mul, map_add, map_smul, ih₂, ih₁, smul_sub, hembed_smul, hembed_smul, mul_one,
        smul_smul, MonoidAlgebra.single_mul_single, mul_one, sub_add_sub_cancel]
  -- Define the `K`-linear retraction `σ : (ι →₀ R) →ₗ[K] ((α × ι) →₀ R)`
  let σCoord (i : ι) : MonoidAlgebra K (FreeGroup α) →ₗ[K] ((α × ι) →₀ MonoidAlgebra K (FreeGroup α)) :=
    { toFun := fun r => Finsupp.linearCombination K (fun g => cocyc g (e i)) (MonoidAlgebra.coeffAddEquiv r)
      map_add' := fun a b => by simp [map_add]
      map_smul' := fun c r => by
        change Finsupp.linearCombination K (fun g => cocyc g (e i)) (c • MonoidAlgebra.coeffAddEquiv r) = _
        rw [map_smul]; rfl }
  have hσCoord_single : ∀ i g c, σCoord i (MonoidAlgebra.single g c) = c • cocyc g (e i) := by
    intro i g c
    simp [σCoord, MonoidAlgebra.coeffAddEquiv]
  let σ : (ι →₀ MonoidAlgebra K (FreeGroup α)) →ₗ[K] ((α × ι) →₀ MonoidAlgebra K (FreeGroup α)) :=
    Finsupp.lsum K σCoord
  have hσ_single : ∀ i g c, σ (Finsupp.single i (MonoidAlgebra.single g c)) = c • cocyc g (e i) := by
    intro i g c
    simp [σ, hσCoord_single]
  -- Identity 1: `stdResDelta (σ v) = v - embedG 1 (stdResMu v)`
  have hdelta_σ : ∀ v : ι →₀ MonoidAlgebra K (FreeGroup α),
      stdResDelta K α e (σ v) = v - embedG 1 (stdResMu K α e v) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp [embedG]
    | add v₁ v₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, hembed_add, ih₁, ih₂, sub_add_sub_comm]
    | single i r =>
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp [embedG]
      | add r₁ r₂ ih₁ ih₂ =>
        rw [Finsupp.single_add, map_add, map_add, map_add, hembed_add, ih₁, ih₂, sub_add_sub_comm]
      | single g c =>
        rw [hσ_single, ← single_one_smul_eq K α c, map_smul, hdelta_cocyc, single_one_smul_eq,
          smul_sub]
        have h1 : c • embedG g (e i) = Finsupp.single i (MonoidAlgebra.single g c) := by
          refine Finsupp.ext fun j => ?_
          simp only [embedG, Finsupp.coe_smul, Pi.smul_apply, Finsupp.mapRange_apply, e.repr_self,
            Finsupp.single_apply]
          by_cases hji : i = j
          · subst hji; simp [MonoidAlgebra.smul_single]
          · simp [hji]
        have h2 : c • embedG 1 (MonoidAlgebra.single g (1 : K) • e i) =
            embedG 1 (stdResMu K α e (Finsupp.single i (MonoidAlgebra.single g c))) := by
          rw [stdResMu, Finsupp.linearCombination_single]
          have hgc : MonoidAlgebra.single g c • e i = c • (MonoidAlgebra.single g (1 : K) • e i) := by
            rw [← single_one_smul_eq K α c, smul_smul, MonoidAlgebra.single_mul_single, one_mul, mul_one]
          rw [hgc]
          refine Finsupp.ext fun j => ?_
          simp [embedG, MonoidAlgebra.smul_single]
        rw [h1, h2]
  -- Identity 2: `σ (stdResDelta u) = u`
  have hσ_delta : ∀ u : (α × ι) →₀ MonoidAlgebra K (FreeGroup α),
      σ (stdResDelta K α e u) = u := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | single p r =>
      rcases p with ⟨x, i⟩
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add r₁ r₂ ih₁ ih₂ => rw [Finsupp.single_add, map_add, map_add, ih₁, ih₂]
      | single g c =>
        rw [stdResDelta, Finsupp.linearCombination_single, smul_sub, Finsupp.smul_single,
          smul_eq_mul, MonoidAlgebra.single_mul_single, mul_one, map_sub, hσ_single]
        have hsum_term : σ (MonoidAlgebra.single g c •
            (e.repr (MonoidAlgebra.single (FreeGroup.of x) (1 : K) • e i)).mapRange
              (fun k => MonoidAlgebra.single (1 : FreeGroup α) k) (by simp)) =
            c • cocyc g (MonoidAlgebra.single (FreeGroup.of x) (1 : K) • e i) := by
          have hsm : MonoidAlgebra.single g c •
              (e.repr (MonoidAlgebra.single (FreeGroup.of x) (1 : K) • e i)).mapRange
                (fun k => MonoidAlgebra.single (1 : FreeGroup α) k) (by simp) =
              ∑ j ∈ (e.repr (MonoidAlgebra.single (FreeGroup.of x) (1 : K) • e i)).support,
                Finsupp.single j (MonoidAlgebra.single g
                  (c * e.repr (MonoidAlgebra.single (FreeGroup.of x) (1 : K) • e i) j)) := by
            refine Finsupp.ext fun j => ?_
            simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.mapRange_apply, smul_eq_mul,
              MonoidAlgebra.single_mul_single, mul_one, Finsupp.finset_sum_apply, Finsupp.single_apply]
            by_cases hj : j ∈ (e.repr (MonoidAlgebra.single (FreeGroup.of x) (1 : K) • e i)).support
            · rw [Finset.sum_eq_single j] <;> simp_all
            · rw [Finsupp.notMem_support_iff.mp hj, mul_zero, MonoidAlgebra.single_zero]
              symm; exact Finset.sum_eq_zero fun k hk => by
                have : k ≠ j := fun h => hj (h ▸ hk); simp [this]
          rw [hsm, map_sum]
          have h1 : ∑ j ∈ (e.repr (MonoidAlgebra.single (FreeGroup.of x) (1 : K) • e i)).support,
              σ (Finsupp.single j (MonoidAlgebra.single g
                (c * e.repr (MonoidAlgebra.single (FreeGroup.of x) (1 : K) • e i) j))) =
              c • cocyc g (∑ j ∈ (e.repr (MonoidAlgebra.single (FreeGroup.of x) (1 : K) • e i)).support,
                e.repr (MonoidAlgebra.single (FreeGroup.of x) (1 : K) • e i) j • e j) := by
            rw [map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hσ_single, map_smul (cocyc g), smul_smul]
          have hrepr : ∑ j ∈ (e.repr (MonoidAlgebra.single (FreeGroup.of x) (1 : K) • e i)).support,
              e.repr (MonoidAlgebra.single (FreeGroup.of x) (1 : K) • e i) j • e j =
              MonoidAlgebra.single (FreeGroup.of x) (1 : K) • e i := by
            have := e.linearCombination_repr (MonoidAlgebra.single (FreeGroup.of x) (1 : K) • e i)
            rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
            exact this
          rw [h1, hrepr]
        rw [hsum_term, hcocyc_mul, smul_add, add_sub_cancel_right, hcocyc_of,
          Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.smul_single,
          MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  refine ⟨Function.LeftInverse.injective hσ_delta, fun v => ?_⟩
  constructor
  · intro hv
    refine ⟨σ v, ?_⟩
    rw [hdelta_σ, hv]
    have h0 : embedG 1 (0 : N) = 0 := by refine Finsupp.ext fun i => ?_; simp [embedG]
    rw [h0, sub_zero]
  · rintro ⟨u, rfl⟩
    have := congrArg (fun L => L u) (stdResMu_comp_stdResDelta K α e)
    simpa using this

end FreeGroupResolution

/-! ### Part 3: Malcev–Neumann Fox-Bimodule Injectivity (`Tor_1^R(M, N) = 0` for `N ≤ M^d`) -/

section MalcevTorZero

variable (K α : Type*) [Field K]

/-- A subset of a linear order that is both well-ordered and maps strictly antitonically into a
well-ordered set must be finite. -/
lemma finite_of_isWF_and_strictAnti {G : Type*} [LinearOrder G] {S T : Set G}
    (hS : S.IsWF) (hT : T.IsWF) {f : G → G}
    (hf : StrictAnti f) (himg : ∀ x ∈ S, f x ∈ T) : S.Finite := by
  by_contra hinf
  have hInf : S.Infinite := hinf
  let e : ℕ ↪ S := hInf.natEmbedding
  let seq : ℕ → G := fun k => (e k).1
  have hseq_inj : Function.Injective seq := fun i j hij => e.injective (Subtype.ext hij)
  have hseq_mem : ∀ k, seq k ∈ S := fun k => (e k).2
  obtain ⟨φ, hφ_mono⟩ := hS.isPWO.exists_monotone_subseq hseq_mem
  have hstrict : StrictMono (seq ∘ φ) :=
    hφ_mono.strictMono_of_injective (hseq_inj.comp φ.injective)
  have hanti : StrictAnti (fun k => f (seq (φ k))) := hf.comp_strictMono hstrict
  have hmem_t : ∀ k, f (seq (φ k)) ∈ T := fun k => himg _ (hseq_mem (φ k))
  exact (Set.isWF_iff_no_descending_seq.mp hT) _ hanti hmem_t

/-- Scalar multiplication of `K` on `MNSeries K G` via `single 1 c * f`. -/
noncomputable def mnModuleK (G : Type*) [Group G] [LinearOrder G]
    [MulLeftStrictMono G] [MulRightStrictMono G] : Module K (MNSeries K G) where
  smul c f := MNSeries.single (1 : G) c * f
  one_smul f := MNSeries.one_mul' f
  mul_smul c₁ c₂ f := by
    change MNSeries.single 1 (c₁ * c₂) * f = MNSeries.single 1 c₁ * (MNSeries.single 1 c₂ * f)
    rw [← mul_assoc, MNSeries.single_mul_single, one_mul]
  smul_zero c := mul_zero _
  smul_add c f g := mul_add _ _ _
  add_smul c₁ c₂ f := by
    change MNSeries.single 1 (c₁ + c₂) * f = MNSeries.single 1 c₁ * f + MNSeries.single 1 c₂ * f
    rw [← add_mul]
    congr 1
    classical
    ext x
    simp [MNSeries.coeff_single]
    split_ifs <;> simp
  zero_smul f := by
    change MNSeries.single 1 (0 : K) * f = 0
    have h0 : MNSeries.single (1 : G) (0 : K) = 0 := by
      classical ext x; simp [MNSeries.coeff_single]
    rw [h0, zero_mul]

/-- Left `K[FreeGroup α]`-module structure on `MNSeries K (OrderedFreeGroup α)` via `ofFreeGroupAlgebra`. -/
noncomputable def mnModuleR :
    Module (MonoidAlgebra K (FreeGroup α)) (MNSeries K (OrderedFreeGroup α)) :=
  Module.compHom (MNSeries K (OrderedFreeGroup α)) (MNSeries.ofFreeGroupAlgebra K α)

private lemma mnSeries_sum_coeff {G ι' : Type*} [Group G] [LinearOrder G]
    [MulLeftStrictMono G] [MulRightStrictMono G] (S : Finset ι') (F : ι' → MNSeries K G) (g : G) :
    (∑ p ∈ S, F p).coeff g = ∑ p ∈ S, (F p).coeff g := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, MNSeries.coeff_add, ih]

noncomputable def mnScalarTower :
    letI : Module K (MNSeries K (OrderedFreeGroup α)) := mnModuleK K (OrderedFreeGroup α)
    letI : Module (MonoidAlgebra K (FreeGroup α)) (MNSeries K (OrderedFreeGroup α)) := mnModuleR K α
    IsScalarTower K (MonoidAlgebra K (FreeGroup α)) (MNSeries K (OrderedFreeGroup α)) :=
  letI : Module K (MNSeries K (OrderedFreeGroup α)) := mnModuleK K (OrderedFreeGroup α)
  letI : Module (MonoidAlgebra K (FreeGroup α)) (MNSeries K (OrderedFreeGroup α)) := mnModuleR K α
  { smul_assoc := fun c r f => by
      change MNSeries.ofFreeGroupAlgebra K α (c • r) * f =
        MNSeries.single 1 c * (MNSeries.ofFreeGroupAlgebra K α r * f)
      rw [← mul_assoc]
      congr 1
      have hcr : c • r = MonoidAlgebra.single (1 : FreeGroup α) c * r := by
        rw [Algebra.smul_def, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def,
          MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hcr, map_mul, MNSeries.ofFreeGroupAlgebra_single]
      rfl }

private noncomputable def mnSubmoduleK {d : ℕ}
    (N : letI := mnModuleR K α; Submodule (MonoidAlgebra K (FreeGroup α)) (Fin d → MNSeries K (OrderedFreeGroup α))) :
    Module K N :=
  letI : Module K (MNSeries K (OrderedFreeGroup α)) := mnModuleK K (OrderedFreeGroup α)
  letI : Module (MonoidAlgebra K (FreeGroup α)) (MNSeries K (OrderedFreeGroup α)) := mnModuleR K α
  { smul := fun c x => ⟨c • x.1, by
      have hc : c • x.1 = MonoidAlgebra.single (1 : FreeGroup α) c • x.1 := by
        refine funext fun k => ?_
        change MNSeries.single 1 c * x.1 k =
          MNSeries.ofFreeGroupAlgebra K α (MonoidAlgebra.single 1 c) * x.1 k
        rw [MNSeries.ofFreeGroupAlgebra_single]; rfl
      rw [hc]; exact N.smul_mem _ x.2⟩
    one_smul := fun x => Subtype.ext (one_smul K x.1)
    mul_smul := fun c₁ c₂ x => Subtype.ext (mul_smul c₁ c₂ x.1)
    smul_zero := fun c => Subtype.ext (smul_zero c)
    smul_add := fun c x y => Subtype.ext (smul_add c x.1 y.1)
    add_smul := fun c₁ c₂ x => Subtype.ext (add_smul c₁ c₂ x.1)
    zero_smul := fun x => Subtype.ext (zero_smul K x.1) }

private noncomputable def mnSubmoduleScalarTower {d : ℕ}
    (N : letI := mnModuleR K α; Submodule (MonoidAlgebra K (FreeGroup α)) (Fin d → MNSeries K (OrderedFreeGroup α))) :
    letI : Module (MonoidAlgebra K (FreeGroup α)) (MNSeries K (OrderedFreeGroup α)) := mnModuleR K α
    letI : Module K N := mnSubmoduleK K α N
    IsScalarTower K (MonoidAlgebra K (FreeGroup α)) N :=
  letI : Module K (MNSeries K (OrderedFreeGroup α)) := mnModuleK K (OrderedFreeGroup α)
  letI : Module (MonoidAlgebra K (FreeGroup α)) (MNSeries K (OrderedFreeGroup α)) := mnModuleR K α
  letI : IsScalarTower K (MonoidAlgebra K (FreeGroup α)) (MNSeries K (OrderedFreeGroup α)) := mnScalarTower K α
  letI : Module K N := mnSubmoduleK K α N
  { smul_assoc := fun c r x => Subtype.ext (by
      change (c • r) • x.1 = c • (r • x.1)
      refine funext fun k => ?_
      exact smul_assoc c r (x.1 k)) }

section MalcevTorZeroAux

noncomputable local instance : Module K (MNSeries K (OrderedFreeGroup α)) := mnModuleK K (OrderedFreeGroup α)
noncomputable local instance : Module (MonoidAlgebra K (FreeGroup α)) (MNSeries K (OrderedFreeGroup α)) := mnModuleR K α
noncomputable local instance : IsScalarTower K (MonoidAlgebra K (FreeGroup α)) (MNSeries K (OrderedFreeGroup α)) := mnScalarTower K α

private lemma stdResDelta_ker_rel {d : ℕ} {ι : Type*} [DecidableEq ι]
    (N : Submodule (MonoidAlgebra K (FreeGroup α)) (Fin d → MNSeries K (OrderedFreeGroup α)))
    [Module K N]
    (e : Module.Basis ι K N)
    (u : BaseChange (MNSeries.ofFreeGroupAlgebra K α) ((α × ι) →₀ MonoidAlgebra K (FreeGroup α)))
    (hu : baseChangeMap (MNSeries.ofFreeGroupAlgebra K α) (stdResDelta K α e) u = 0)
    (j : ι) :
    (baseChangeFinsuppEquiv (MNSeries.ofFreeGroupAlgebra K α) (α × ι) u).sum (fun p a =>
      if p.2 = j then a * MNSeries.single (OrderedFreeGroup.equiv.symm (FreeGroup.of p.1)) (1 : K)
      else 0) -
    (baseChangeFinsuppEquiv (MNSeries.ofFreeGroupAlgebra K α) (α × ι) u).sum (fun p a =>
      a * MNSeries.single (1 : OrderedFreeGroup α)
        (e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2) j)) = 0 := by
  classical
  let ψ := MNSeries.ofFreeGroupAlgebra K α
  let M := MNSeries K (OrderedFreeGroup α)
  set w := baseChangeFinsuppEquiv ψ (α × ι) u
  have h0 : baseChangeFinsuppEquiv ψ ι (baseChangeMap ψ (stdResDelta K α e)
      ((baseChangeFinsuppEquiv ψ (α × ι)).symm w)) = 0 := by
    rw [LinearEquiv.symm_apply_apply, hu, map_zero]
  have hj := congrArg (fun f => f j) h0
  simp only [Finsupp.zero_apply] at hj
  have hcalc : ∀ v : (α × ι) →₀ M,
      baseChangeFinsuppEquiv ψ ι (baseChangeMap ψ (stdResDelta K α e)
        ((baseChangeFinsuppEquiv ψ (α × ι)).symm v)) j =
      v.sum (fun p a =>
        if p.2 = j then a * MNSeries.single (OrderedFreeGroup.equiv.symm (FreeGroup.of p.1)) (1 : K)
        else 0) -
      v.sum (fun p a =>
        a * MNSeries.single (1 : OrderedFreeGroup α)
          (e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2) j)) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, Finsupp.add_apply, ih₁, ih₂,
        Finsupp.sum_add_index' (by intro _; split_ifs <;> simp)
          (by intro _ _ _; split_ifs <;> simp [add_mul]),
        Finsupp.sum_add_index' (by intro _; simp) (by intro _ _ _; simp [add_mul])]
      abel
    | single p a =>
      rw [baseChangeFinsuppEquiv_symm_single, map_smul, baseChangeMap_mk, map_smul,
        baseChangeFinsuppEquiv_mk, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        stdResDelta, Finsupp.linearCombination_single, one_smul,
        Finsupp.mapRange_sub (map_sub ψ), Finsupp.sub_apply, Finsupp.mapRange_single,
        Finsupp.mapRange_apply, Finsupp.mapRange_apply,
        MNSeries.ofFreeGroupAlgebra_single, MNSeries.ofFreeGroupAlgebra_single,
        mul_sub, Finsupp.sum_single_index (by split_ifs <;> simp),
        Finsupp.sum_single_index (by simp)]
      by_cases hpj : p.2 = j
      · subst hpj; simp
      · simp [hpj]
  rw [hcalc w] at hj
  exact hj

private lemma stdResDelta_ker_bilin {d : ℕ} {ι : Type*} [DecidableEq ι]
    (N : Submodule (MonoidAlgebra K (FreeGroup α)) (Fin d → MNSeries K (OrderedFreeGroup α)))
    (e : letI := mnSubmoduleK K α N; Module.Basis ι K N)
    (w : (α × ι) →₀ MNSeries K (OrderedFreeGroup α))
    (hrel : ∀ j : ι,
      w.sum (fun p a =>
        if p.2 = j then a * MNSeries.single (OrderedFreeGroup.equiv.symm (FreeGroup.of p.1)) (1 : K)
        else 0) -
      w.sum (fun p a =>
        a * MNSeries.single (1 : OrderedFreeGroup α)
          (e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2) j)) = 0)
    (k : Fin d) (g y : OrderedFreeGroup α) :
    w.sum (fun p a =>
      a.coeff (g * (OrderedFreeGroup.equiv.symm (FreeGroup.of p.1))⁻¹) * ((e p.2).1 k).coeff y -
      a.coeff g * ((e p.2).1 k).coeff ((OrderedFreeGroup.equiv.symm (FreeGroup.of p.1))⁻¹ * y)) = 0 := by
  classical
  let : Module K N := mnSubmoduleK K α N
  let J : Finset ι :=
    w.support.image Prod.snd ∪
      w.support.biUnion (fun p => (e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2)).support)
  have hsumJ : ∑ j ∈ J,
      (w.sum (fun p a =>
          if p.2 = j then a * MNSeries.single (OrderedFreeGroup.equiv.symm (FreeGroup.of p.1)) (1 : K)
          else 0) -
        w.sum (fun p a =>
          a * MNSeries.single (1 : OrderedFreeGroup α)
            (e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2) j))).coeff g *
      ((e j).1 k).coeff y = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hrel j, MNSeries.coeff_zero, zero_mul]
  have hterm1 : ∑ j ∈ J,
      (w.sum (fun p a =>
        if p.2 = j then a * MNSeries.single (OrderedFreeGroup.equiv.symm (FreeGroup.of p.1)) (1 : K)
        else 0)).coeff g * ((e j).1 k).coeff y =
      w.sum (fun p a =>
        a.coeff (g * (OrderedFreeGroup.equiv.symm (FreeGroup.of p.1))⁻¹) * ((e p.2).1 k).coeff y) := by
    have hcoeff : ∀ j : ι,
        (w.sum (fun p a =>
          if p.2 = j then a * MNSeries.single (OrderedFreeGroup.equiv.symm (FreeGroup.of p.1)) (1 : K)
          else 0)).coeff g =
        ∑ p ∈ w.support,
          (if p.2 = j then (w p).coeff (g * (OrderedFreeGroup.equiv.symm (FreeGroup.of p.1))⁻¹) else 0) := by
      intro j
      rw [Finsupp.sum, mnSeries_sum_coeff]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · rw [MNSeries.coeff_mul_single, mul_one]
      · rfl
    simp_rw [hcoeff, Finset.sum_mul]
    rw [Finset.sum_comm, Finsupp.sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpJ : p.2 ∈ J := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro hnot; exact (hnot hpJ).elim
  have hterm2 : ∑ j ∈ J,
      (w.sum (fun p a =>
        a * MNSeries.single (1 : OrderedFreeGroup α)
          (e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2) j))).coeff g *
      ((e j).1 k).coeff y =
      w.sum (fun p a =>
        a.coeff g * ((e p.2).1 k).coeff ((OrderedFreeGroup.equiv.symm (FreeGroup.of p.1))⁻¹ * y)) := by
    have hcoeff : ∀ j : ι,
        (w.sum (fun p a =>
          a * MNSeries.single (1 : OrderedFreeGroup α)
            (e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2) j))).coeff g =
        ∑ p ∈ w.support,
          (w p).coeff g * e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2) j := by
      intro j
      rw [Finsupp.sum, mnSeries_sum_coeff]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [MNSeries.coeff_mul_single, inv_one, mul_one]
    simp_rw [hcoeff, Finset.sum_mul]
    rw [Finset.sum_comm, Finsupp.sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    have hsub : (e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2)).support ⊆ J := fun j hj =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hj⟩)
    have hsum_eq : ∑ j ∈ J, e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2) j *
          ((e j).1 k).coeff y =
        ((∑ j ∈ (e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2)).support,
            e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2) j • e j).1 k).coeff y := by
      rw [← Finset.sum_subset hsub (fun j _ hnot => by
        rw [Finsupp.notMem_support_iff.mp hnot, zero_mul])]
      have hval : (∑ j ∈ (e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2)).support,
            e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2) j • e j).1 k =
          ∑ j ∈ (e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2)).support,
            MNSeries.single (1 : OrderedFreeGroup α)
              (e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2) j) * (e j).1 k := by
        simp only [Submodule.coe_sum, Finset.sum_apply]
        rfl
      rw [hval, mnSeries_sum_coeff]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MNSeries.coeff_single_mul, inv_one, one_mul]
    have hrepr : ∑ j ∈ (e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2)).support,
        e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2) j • e j =
        MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2 := by
      have := e.linearCombination_repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2)
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
      exact this
    rw [hsum_eq, hrepr]
    change (MNSeries.ofFreeGroupAlgebra K α (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K)) *
      (e p.2).1 k).coeff y = _
    rw [MNSeries.ofFreeGroupAlgebra_single, MNSeries.coeff_single_mul, one_mul]
  have hsplit : ∑ j ∈ J,
      ((w.sum (fun p a =>
          if p.2 = j then a * MNSeries.single (OrderedFreeGroup.equiv.symm (FreeGroup.of p.1)) (1 : K)
          else 0)).coeff g * ((e j).1 k).coeff y -
        (w.sum (fun p a =>
          a * MNSeries.single (1 : OrderedFreeGroup α)
            (e.repr (MonoidAlgebra.single (FreeGroup.of p.1) (1 : K) • e p.2) j))).coeff g *
          ((e j).1 k).coeff y) = 0 := by
    simpa [MNSeries.coeff_sub, sub_mul] using hsumJ
  rw [Finset.sum_sub_distrib, hterm1, hterm2] at hsplit
  rw [Finsupp.sum, Finset.sum_sub_distrib]
  exact hsplit

private lemma stdResDelta_ker_fox_zero {d : ℕ} {ι : Type*} [DecidableEq α]
    (N : Submodule (MonoidAlgebra K (FreeGroup α)) (Fin d → MNSeries K (OrderedFreeGroup α)))
    (e : letI := mnSubmoduleK K α N; Module.Basis ι K N)
    (w : (α × ι) →₀ MNSeries K (OrderedFreeGroup α))
    (hbilin : ∀ (k : Fin d) (g y : OrderedFreeGroup α),
      w.sum (fun p a =>
        a.coeff (g * (OrderedFreeGroup.equiv.symm (FreeGroup.of p.1))⁻¹) * ((e p.2).1 k).coeff y -
        a.coeff g * ((e p.2).1 k).coeff ((OrderedFreeGroup.equiv.symm (FreeGroup.of p.1))⁻¹ * y)) = 0)
    (k : Fin d) (h : OrderedFreeGroup α) (x : α) (g : OrderedFreeGroup α) :
    ∑ p ∈ w.support.filter (fun p => p.1 = x),
      (w p).coeff g * ((e p.2).1 k).coeff ((OrderedFreeGroup.equiv.symm (FreeGroup.of x))⁻¹ * g⁻¹ * h) = 0 := by
  classical
  let Xfin : Finset α := w.support.image Prod.fst
  let coeffF (x : α) (g : OrderedFreeGroup α) : K :=
    ∑ p ∈ w.support.filter (fun p => p.1 = x),
      (w p).coeff g * ((e p.2).1 k).coeff ((OrderedFreeGroup.equiv.symm (FreeGroup.of x))⁻¹ * g⁻¹ * h)
  have hfin : ∀ x : α, (Function.support (coeffF x)).Finite := by
    intro x
    let S_A : Set (OrderedFreeGroup α) := ⋃ p ∈ w.support, Function.support (w p).coeff
    let S_B : Set (OrderedFreeGroup α) := ⋃ p ∈ w.support, Function.support ((e p.2).1 k).coeff
    have hbiUnion_isWF : ∀ (T : Finset (α × ι)) (F : (α × ι) → Set (OrderedFreeGroup α)),
        (∀ p ∈ T, (F p).IsWF) → (⋃ p ∈ T, F p).IsWF := by
      intro T F hF
      induction T using Finset.induction_on with
      | empty => simpa using Set.isWF_empty
      | insert a s ha ih =>
        have hsub : (⋃ p ∈ insert a s, F p) = F a ∪ ⋃ p ∈ s, F p := by
          ext z; simp
        rw [hsub]
        exact (hF a (Finset.mem_insert_self a s)).union
          (ih fun p hp => hF p (Finset.mem_insert_of_mem hp))
    have hSA : S_A.IsWF :=
      hbiUnion_isWF w.support (fun p => Function.support (w p).coeff) (fun p _ => (w p).isWF_support)
    have hSB : S_B.IsWF :=
      hbiUnion_isWF w.support (fun p => Function.support ((e p.2).1 k).coeff) (fun p _ => ((e p.2).1 k).isWF_support)
    let flip : OrderedFreeGroup α → OrderedFreeGroup α :=
      fun g => (OrderedFreeGroup.equiv.symm (FreeGroup.of x))⁻¹ * g⁻¹ * h
    have hanti : StrictAnti flip := by
      intro g₁ g₂ h12
      have hinv : g₂⁻¹ < g₁⁻¹ := by
        have h1 : g₂⁻¹ * g₁ < g₂⁻¹ * g₂ := mul_lt_mul_right h12 g₂⁻¹
        rw [inv_mul_cancel] at h1
        have h2 : g₂⁻¹ * g₁ * g₁⁻¹ < 1 * g₁⁻¹ := mul_lt_mul_left h1 g₁⁻¹
        simpa [mul_assoc] using h2
      exact mul_lt_mul_left (mul_lt_mul_right hinv _) h
    refine finite_of_isWF_and_strictAnti (S := Function.support (coeffF x)) (T := S_B) ?_ hSB hanti ?_
    · refine hSA.mono ?_
      intro g' hg
      simp only [Function.mem_support, coeffF] at hg
      obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
      exact Set.mem_biUnion (Finset.mem_filter.mp hp).1 (left_ne_zero_of_mul hne)
    · intro g' hg
      simp only [Function.mem_support, coeffF] at hg
      obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
      exact Set.mem_biUnion (Finset.mem_filter.mp hp).1 (right_ne_zero_of_mul hne)
  let fElem (x : α) : MonoidAlgebra K (FreeGroup α) :=
    MonoidAlgebra.coeffAddEquiv.symm <|
      Finsupp.onFinset ((hfin x).toFinset.image OrderedFreeGroup.equiv)
        (fun g : FreeGroup α => coeffF x (OrderedFreeGroup.equiv.symm g))
        (fun g hg => Finset.mem_image.mpr
          ⟨OrderedFreeGroup.equiv.symm g, (Set.Finite.mem_toFinset _).mpr hg,
            OrderedFreeGroup.equiv.apply_symm_apply g⟩)
  have hfElem_coeff : ∀ x g, (fElem x).coeff g = coeffF x (OrderedFreeGroup.equiv.symm g) := fun x g => by
    change (MonoidAlgebra.coeffAddEquiv (fElem x)) g = _
    simp [fElem]
  have hfElem_zero_of_not_mem : ∀ x, x ∉ Xfin → fElem x = 0 := by
    intro x hx
    apply MonoidAlgebra.coeffAddEquiv.injective
    rw [map_zero]
    refine Finsupp.ext fun g' => ?_
    change (fElem x).coeff g' = 0
    rw [hfElem_coeff]
    refine Finset.sum_eq_zero fun p hp => ?_
    exfalso
    apply hx
    exact Finset.mem_image.mpr ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  let Fvec : α →₀ MonoidAlgebra K (FreeGroup α) :=
    Finsupp.onFinset Xfin fElem (fun x hx => by
      by_contra hnot; exact hx (hfElem_zero_of_not_mem x hnot))
  have hrecon : foxReconstruct K α Fvec = 0 := by
    apply MonoidAlgebra.coeffAddEquiv.injective
    rw [map_zero]
    refine Finsupp.ext fun g₀ => ?_
    let g' : OrderedFreeGroup α := OrderedFreeGroup.equiv.symm g₀
    change (foxReconstruct K α Fvec).coeff g₀ = 0
    have hcoeff_recon : (foxReconstruct K α Fvec).coeff g₀ =
        ∑ x ∈ Xfin, (coeffF x (g' * (OrderedFreeGroup.equiv.symm (FreeGroup.of x))⁻¹) - coeffF x g') := by
      rw [foxReconstruct, Finsupp.linearCombination_apply, Finsupp.sum]
      have hsub : Fvec.support ⊆ Xfin := fun x hx => by
        rw [Finsupp.mem_support_iff] at hx
        by_contra hnot
        exact hx (hfElem_zero_of_not_mem x hnot)
      rw [Finset.sum_subset hsub (fun x _ hnot => by
        rw [Finsupp.notMem_support_iff.mp hnot, zero_smul])]
      change (∑ x ∈ Xfin, fElem x * (MonoidAlgebra.single (FreeGroup.of x) (1 : K) - 1)).coeff g₀ = _
      have hsum_c : ∀ (S : Finset α) (H : α → MonoidAlgebra K (FreeGroup α)),
          (∑ x ∈ S, H x).coeff g₀ = ∑ x ∈ S, (H x).coeff g₀ := by
        intro S H
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp
      rw [hsum_c]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_sub, mul_one, MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
      congr 1
      · have hmul_single : (fElem x * MonoidAlgebra.single (FreeGroup.of x) (1 : K)).coeff g₀ =
            (fElem x).coeff (g₀ * (FreeGroup.of x)⁻¹) := by
          simp
        rw [hmul_single, hfElem_coeff]; rfl
    rw [hcoeff_recon]
    have hbi := hbilin k g' (g'⁻¹ * h)
    rw [Finsupp.sum] at hbi
    have hgroup : ∑ x ∈ Xfin,
        (coeffF x (g' * (OrderedFreeGroup.equiv.symm (FreeGroup.of x))⁻¹) - coeffF x g') =
        ∑ p ∈ w.support,
          ((w p).coeff (g' * (OrderedFreeGroup.equiv.symm (FreeGroup.of p.1))⁻¹) *
            ((e p.2).1 k).coeff (g'⁻¹ * h) -
          (w p).coeff g' *
            ((e p.2).1 k).coeff ((OrderedFreeGroup.equiv.symm (FreeGroup.of p.1))⁻¹ * (g'⁻¹ * h))) := by
      have hpart : ∀ (F : (α × ι) → K),
          ∑ x ∈ Xfin, ∑ p ∈ w.support.filter (fun p => p.1 = x), F p =
            ∑ p ∈ w.support, F p := fun F =>
        Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) F
      have hterm : ∀ x,
          coeffF x (g' * (OrderedFreeGroup.equiv.symm (FreeGroup.of x))⁻¹) - coeffF x g' =
          ∑ p ∈ w.support.filter (fun p => p.1 = x),
            ((w p).coeff (g' * (OrderedFreeGroup.equiv.symm (FreeGroup.of p.1))⁻¹) *
              ((e p.2).1 k).coeff (g'⁻¹ * h) -
            (w p).coeff g' *
              ((e p.2).1 k).coeff ((OrderedFreeGroup.equiv.symm (FreeGroup.of p.1))⁻¹ * (g'⁻¹ * h))) := by
        intro x
        dsimp only [coeffF]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpx : p.1 = x := (Finset.mem_filter.mp hp).2
        subst hpx
        simp [mul_assoc]
      simp_rw [hterm]
      exact hpart _
    rw [hgroup]
    exact hbi
  have hFvec0 : Fvec = 0 := by
    have := congrArg (foxDeriv K α) hrecon
    rw [foxDeriv_foxReconstruct, map_zero] at this
    exact this
  have hfx0 : fElem x = 0 := by
    have := congrArg (fun F => F x) hFvec0
    simpa [Fvec] using this
  have := congrArg (fun r => r.coeff (OrderedFreeGroup.equiv g)) hfx0
  simpa [hfElem_coeff, coeffF] using this

/-- Core Fox-bimodule injectivity for any `R`-submodule `N ≤ (Fin d → MNSeries K (OrderedFreeGroup α))`:
applying `BaseChange (ofFreeGroupAlgebra K α)` to the standard resolution `stdResDelta` yields an
INJECTIVE `M`-linear map! -/
private theorem baseChangeMap_stdResDelta_injective_of_submodule_pi
    {d : ℕ}
    (N : Submodule (MonoidAlgebra K (FreeGroup α)) (Fin d → MNSeries K (OrderedFreeGroup α)))
    {ι : Type*}
    (e : letI := mnSubmoduleK K α N; Module.Basis ι K N) :
    Function.Injective (baseChangeMap (MNSeries.ofFreeGroupAlgebra K α)
      (letI := mnSubmoduleK K α N; stdResDelta K α e)) := by
  classical
  let : Module K N := mnSubmoduleK K α N
  let ψ := MNSeries.ofFreeGroupAlgebra K α
  rw [injective_iff_map_eq_zero]
  intro u hu
  set w := baseChangeFinsuppEquiv ψ (α × ι) u
  suffices hw : w = 0 by
    exact (baseChangeFinsuppEquiv ψ (α × ι)).injective (hw.trans (map_zero _).symm)
  have hrel := stdResDelta_ker_rel K α N e u hu
  have hbilin := stdResDelta_ker_bilin K α N e w hrel
  have hf_zero := stdResDelta_ker_fox_zero K α N e w hbilin
  refine Finsupp.ext fun ⟨x, i⟩ => ?_
  rw [Finsupp.zero_apply]
  ext g
  rw [MNSeries.coeff_zero]
  let Sx := w.support.filter (fun p => p.1 = x)
  have hlin0 : ∑ p ∈ Sx, (w p).coeff g • e p.2 = 0 := by
    apply Subtype.ext
    refine funext fun k => ?_
    ext y
    rw [Submodule.coe_sum, Finset.sum_apply, mnSeries_sum_coeff]
    simp only [Submodule.coe_zero, Pi.zero_apply, MNSeries.coeff_zero]
    have hzero := hf_zero k (g * OrderedFreeGroup.equiv.symm (FreeGroup.of x) * y) x g
    have hsimp : (OrderedFreeGroup.equiv.symm (FreeGroup.of x))⁻¹ * g⁻¹ *
        (g * OrderedFreeGroup.equiv.symm (FreeGroup.of x) * y) = y := by
      group
    rw [hsimp] at hzero
    rw [← hzero]
    refine Finset.sum_congr rfl fun p _ => ?_
    change (MNSeries.single (1 : OrderedFreeGroup α) ((w p).coeff g) * (e p.2).1 k).coeff y = _
    rw [MNSeries.coeff_single_mul, inv_one, one_mul]
  by_cases hxi : (x, i) ∈ Sx
  · have hli := Fintype.linearIndependent_iff.mp
      (e.linearIndependent.comp (fun p : Sx => p.1.2) (fun p₁ p₂ hp => by
        apply Subtype.ext
        exact Prod.ext ((Finset.mem_filter.mp p₁.2).2.trans (Finset.mem_filter.mp p₂.2).2.symm) hp))
    have hsum_sub : ∑ p : Sx, (w p.1).coeff g • e p.1.2 = 0 := by
      rw [← Finset.sum_attach Sx (fun p => (w p).coeff g • e p.2)] at hlin0
      exact hlin0
    exact hli (fun p : Sx => (w p.1).coeff g) hsum_sub ⟨(x, i), hxi⟩
  · have hnot : (x, i) ∉ w.support := fun h => hxi (Finset.mem_filter.mpr ⟨h, rfl⟩)
    rw [Finsupp.notMem_support_iff.mp hnot, MNSeries.coeff_zero]

end MalcevTorZeroAux

/-- Corollary: for any `N : Submodule R (Fin d → M)` and any presentation `0 → J →^j (Fin n → R) →^q N → 0`,
`baseChangeMap (ofFreeGroupAlgebra K α) j` is INJECTIVE! -/
theorem baseChangeMap_injective_of_fin_presentation_submodule_pi
    {d n : ℕ}
    [hM : Module (MonoidAlgebra K (FreeGroup α)) (MNSeries K (OrderedFreeGroup α))]
    (hM_eq : hM = mnModuleR K α)
    (N : Submodule (MonoidAlgebra K (FreeGroup α))
      (Fin d → MNSeries K (OrderedFreeGroup α)))
    (q : (Fin n → MonoidAlgebra K (FreeGroup α)) →ₗ[MonoidAlgebra K (FreeGroup α)] N)
    (hq : Function.Surjective q) :
    Function.Injective (baseChangeMap (MNSeries.ofFreeGroupAlgebra K α) (LinearMap.ker q).subtype) := by
  classical
  subst hM_eq
  let : Module (MonoidAlgebra K (FreeGroup α)) (MNSeries K (OrderedFreeGroup α)) := mnModuleR K α
  let : Module K N := mnSubmoduleK K α N
  let : IsScalarTower K (MonoidAlgebra K (FreeGroup α)) N := mnSubmoduleScalarTower K α N
  let e := Module.Basis.ofVectorSpace K N
  obtain ⟨hδ_inj, hδ_ex⟩ := stdRes_exact_and_injective K α e
  have hδ_bc := baseChangeMap_stdResDelta_injective_of_submodule_pi K α N e
  exact baseChangeMap_injective_of_free_resolution (MNSeries.ofFreeGroupAlgebra K α)
    (Finsupp.linearEquivFunOnFinite (MonoidAlgebra K (FreeGroup α)) (MonoidAlgebra K (FreeGroup α)) (Fin n)).symm
    (LinearEquiv.refl _ _)
    (LinearMap.ker q).subtype q
    Subtype.val_injective hq
    (fun v => ⟨fun hv => ⟨⟨v, hv⟩, rfl⟩, by rintro ⟨⟨_, hv⟩, rfl⟩; exact hv⟩)
    (stdResDelta K α e) (stdResMu K α e)
    hδ_inj (stdResMu_surjective K α e) hδ_ex hδ_bc

end MalcevTorZero

/-! ### Part 4: Lewin's 1974 Theorem (`IsFull A → IsUnit (A.map ψ)`) and Universal Embedding `D ↪ M` -/

section LewinTheorem

/-- **Lewin's 1974 Theorem** (proved directly via Jaikin-Zapirain 2020 Theorem 2.4 +
Malcev–Neumann Fox-bimodule injectivity + Lewin's 1969 fir theorem `freeGroup_submodule_free`):
Every full square matrix over `K[FreeGroup α]` is invertible over `MNSeries K (OrderedFreeGroup α)`. -/
theorem isUnit_map_ofFreeGroupAlgebra_of_isFull (K α : Type*) [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (MonoidAlgebra K (FreeGroup α)))
    (hFull : IsFull A) :
    IsUnit (A.map (MNSeries.ofFreeGroupAlgebra K α)) := by
  classical
  let R := MonoidAlgebra K (FreeGroup α)
  let M := MNSeries K (OrderedFreeGroup α)
  let ψ : R →+* M := MNSeries.ofFreeGroupAlgebra K α
  by_contra hnot
  have hrank_lt : divRingRank (A.map ψ) < n := by
    have hle : divRingRank (A.map ψ) ≤ n := by
      simpa using divRingRank_le_card_cols (A.map ψ)
    have hne : divRingRank (A.map ψ) ≠ n := fun heq =>
      hnot ((isUnit_iff_divRingRank_eq (A.map ψ)).mpr (by simpa using heq))
    omega
  have hpos : 0 < Module.finrank M (BaseChange ψ (MatrixCoker A)) := by
    have hsum := finrank_baseChange_matrixCoker_add_divRingRank ψ A
    omega
  have hnt : Nontrivial (BaseChange ψ (MatrixCoker A)) :=
    Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : BaseChange ψ (MatrixCoker A))
  let bC := Module.Basis.ofVectorSpace M (BaseChange ψ (MatrixCoker A))
  have hrepr : bC.repr v₀ ≠ 0 := fun h0 => hv₀ (bC.repr.injective (by rw [h0, map_zero]))
  obtain ⟨i₀, hi₀⟩ : ∃ i, bC.repr v₀ i ≠ 0 := by
    by_contra h; push Not at h; exact hrepr (Finsupp.ext h)
  let lam : BaseChange ψ (MatrixCoker A) →ₗ[M] M := bC.coord i₀
  -- Define nonzero `R`-linear map `q : (Fin n → R) →ₗ[R] (Fin 1 → M)` vanishing on `leftRowSpace A`
  let : Module R M := mnModuleR K α
  let q : (Fin n → R) →ₗ[R] (Fin 1 → M) :=
    { toFun := fun x _ => lam (baseChangeMk ψ (Submodule.Quotient.mk (p := leftRowSpace A) x))
      map_add' := fun x₁ x₂ => by refine funext fun _ => ?_; simp [baseChangeMk_add]
      map_smul' := fun r x => by
        refine funext fun _ => ?_
        change lam (baseChangeMk ψ (Submodule.Quotient.mk (r • x))) =
          ψ r * lam (baseChangeMk ψ (Submodule.Quotient.mk x))
        rw [Submodule.Quotient.mk_smul, baseChangeMk_smul, map_smul, smul_eq_mul] }
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hlam0 : lam = 0 := by
      apply baseChange_ext ψ
      intro c
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      have := congrArg (fun f => f x 0) hq0
      simpa [q] using this
    have hlam_v0 : lam v₀ = 0 := by rw [hlam0]; rfl
    exact hi₀ hlam_v0
  have hA_le_ker : leftRowSpace A ≤ LinearMap.ker q := by
    intro x hx
    rw [LinearMap.mem_ker]
    refine funext fun _ => ?_
    have hmk : (Submodule.Quotient.mk (p := leftRowSpace A) x : MatrixCoker A) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hx
    simp [q, hmk, baseChangeMk_zero]
  let N : Submodule R (Fin 1 → M) := LinearMap.range q
  let qR : (Fin n → R) →ₗ[R] N := q.rangeRestrict
  let J : Submodule R (Fin n → R) := LinearMap.ker qR
  have hqR_surj : Function.Surjective qR := LinearMap.surjective_rangeRestrict q
  have hA_le_J : leftRowSpace A ≤ J := by
    change leftRowSpace A ≤ LinearMap.ker qR
    rw [LinearMap.ker_rangeRestrict]
    exact hA_le_ker
  -- `BaseChange ψ J → BaseChange ψ (Fin n → R)` is injective!
  have hj_inj : Function.Injective (baseChangeMap ψ J.subtype) :=
    baseChangeMap_injective_of_fin_presentation_submodule_pi K α rfl N qR hqR_surj
  -- Exactness of `0 → BaseChange ψ J → BaseChange ψ (Fin n → R) → BaseChange ψ N → 0`
  have hex_bc : LinearMap.range (baseChangeMap ψ J.subtype) = LinearMap.ker (baseChangeMap ψ qR) :=
    baseChange_rightExact ψ J.subtype qR hqR_surj (fun v => by
      simp [J, LinearMap.mem_ker, Submodule.range_subtype])
  have hqR_bc_surj : Function.Surjective (baseChangeMap ψ qR) :=
    baseChangeMap_surjective ψ hqR_surj
  -- `BaseChange ψ N` is nontrivial, hence has positive finrank!
  have hN_pos : 0 < Module.finrank M (BaseChange ψ N) := by
    have hN_nt : Nontrivial (BaseChange ψ N) := by
      have hex_x : ∃ x : Fin n → R, q x ≠ 0 := by
        by_contra h; push Not at h; exact hq_ne (LinearMap.ext h)
      obtain ⟨x, hx⟩ := hex_x
      have hx0 : q x 0 ≠ 0 := fun h0 => hx (funext fun i => by fin_cases i; exact h0)
      let ev0 : BaseChange ψ N →ₗ[M] M :=
        baseChangeLift ψ
          { toFun := fun y => y.1 0
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
          (fun r y => by change ψ r * y.1 0 = ψ r • y.1 0; rw [smul_eq_mul])
      have hne0 : baseChangeMk ψ (qR x) ≠ 0 := fun h0 => by
        have := congrArg ev0 h0
        dsimp only [ev0] at this
        rw [baseChangeLift_mk, map_zero] at this
        exact hx0 this
      exact ⟨⟨baseChangeMk ψ (qR x), 0, hne0⟩⟩
    have : Module.Finite M (BaseChange ψ (Fin n → R)) :=
      Module.Finite.equiv (baseChangePiEquiv ψ n).symm
    have : Module.Finite M (BaseChange ψ N) :=
      Module.Finite.of_surjective (baseChangeMap ψ qR) hqR_bc_surj
    exact Module.finrank_pos
  -- Compute `finrank M (BaseChange ψ J) < n`
  have : Module.Finite M (BaseChange ψ (Fin n → R)) :=
    Module.Finite.equiv (baseChangePiEquiv ψ n).symm
  have hfn_n : Module.finrank M (BaseChange ψ (Fin n → R)) = n := by
    rw [(baseChangePiEquiv ψ n).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hfin_J_lt : Module.finrank M (BaseChange ψ J) < n := by
    have hrn := (baseChangeMap ψ qR).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hqR_bc_surj, finrank_top, ← hex_bc,
      LinearMap.finrank_range_of_inj hj_inj, hfn_n] at hrn
    omega
  -- By Lewin's 1969 fir theorem (`freeGroup_submodule_free`), `J` is free: `J ≃ₗ[R] (ιJ →₀ R)`!
  obtain ⟨ιJ, ⟨eJ⟩⟩ := freeGroup_submodule_free J
  let eJ_bc : BaseChange ψ J ≃ₗ[M] (ιJ →₀ M) :=
    (baseChangeEquiv ψ eJ).trans (baseChangeFinsuppEquiv ψ ιJ)
  have : Module.Finite M (BaseChange ψ J) :=
    Module.Finite.of_injective (baseChangeMap ψ J.subtype) hj_inj
  have : Module.Finite M (ιJ →₀ M) := Module.Finite.equiv eJ_bc
  have : Finite ιJ :=
    Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ιJ M (ιJ →₀ M))
  let : Fintype ιJ := Fintype.ofFinite ιJ
  let k := Fintype.card ιJ
  have hk_eq : k = Module.finrank M (BaseChange ψ J) := by
    rw [eJ_bc.finrank_eq, Module.finrank_eq_card_basis (Finsupp.basisSingleOne : Module.Basis ιJ M (ιJ →₀ M))]
  have hk_lt : k < n := hk_eq ▸ hfin_J_lt
  -- Factor `A = B * C` through `Fin k` using the `k`-element free `R`-basis of `J`!
  let eqFin : ιJ ≃ Fin k := Fintype.equivFin ιJ
  let eFin : J ≃ₗ[R] (Fin k → R) :=
    eJ.trans ((Finsupp.domLCongr eqFin).trans (Finsupp.linearEquivFunOnFinite R R (Fin k)))
  have hrow_mem : ∀ i : Fin n, A.row i ∈ J := fun i =>
    hA_le_J (by rw [leftRowSpace_eq_span_rows]; exact Submodule.subset_span ⟨i, rfl⟩)
  let B : Matrix (Fin n) (Fin k) R := Matrix.of fun i t => eFin ⟨A.row i, hrow_mem i⟩ t
  let C : Matrix (Fin k) (Fin n) R := Matrix.of fun t j => (eFin.symm (Pi.single t 1) : Fin n → R) j
  apply hFull k hk_lt
  refine ⟨B, C, ?_⟩
  refine Matrix.ext fun i j => ?_
  have hdecomp : (⟨A.row i, hrow_mem i⟩ : J) =
      ∑ t : Fin k, eFin ⟨A.row i, hrow_mem i⟩ t • eFin.symm (Pi.single t 1) := by
    apply eFin.injective
    rw [map_sum]
    refine funext fun t' => ?_
    simp only [map_smul, LinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single t']
    · simp
    · intro t _ hne; simp [Pi.single_eq_of_ne hne.symm]
    · intro ht; exact (ht (Finset.mem_univ t')).elim
  have hval := congrArg (fun x : J => (x : Fin n → R) j) hdecomp
  simpa [B, C, Matrix.mul_apply, Matrix.row_apply, Submodule.coe_sum, Finset.sum_apply] using hval

/-- **Universal embedding `𝒟 ↪ 𝓜`**: Every universal division ring of fractions `φ : K[FreeGroup α] →+* D`
admits a `K[FreeGroup α]`-ring embedding `θ : D →+* MNSeries K (OrderedFreeGroup α)`. -/
theorem exists_ringHom_to_MNSeries_of_universal (K α D : Type) [Field K] [DivisionRing D]
    (φ : MonoidAlgebra K (FreeGroup α) →+* D)
    (hU : IsUniversalDivisionRingOfFractions φ) :
    ∃ θ : D →+* MNSeries K (OrderedFreeGroup α),
      θ.comp φ = MNSeries.ofFreeGroupAlgebra K α := by
  refine exists_ringHom_of_isUnit_iff φ (MNSeries.ofFreeGroupAlgebra K α) hU.2.1 ?_
  intro n A
  constructor
  · intro hD
    exact isUnit_map_ofFreeGroupAlgebra_of_isFull K α A (isFull_of_isUnit_map φ hD)
  · intro hM
    exact isUnit_mapMatrix_of_universal hU (MNSeries.ofFreeGroupAlgebra K α) A hM

end LewinTheorem

end JaikinZapirain2403
