module

public import Defs
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# BaseChangeAux: base change `E ⊗_R M`, torsion submodules, and matrix rank

Foundational linear algebra over a division `R`-ring `ψ : R →+* E`, used throughout the proof:

* Part 1 — functoriality of the base change `E ⊗_R M` (`baseChangeMap`, `baseChangeLift`) and the
  basic API of the torsion submodule `tor_E(M) = ker(M → E ⊗_R M)`, including the
  characterization by `R`-linear maps `M → E` (Anchor 2 of the problem specification).
* Part 2 — rank of matrices over a (noncommutative) division ring.
* Part 3 — base change of a matrix cokernel and the rank inequality underlying Property (P1).
-/

@[expose] public section

namespace JaikinZapirain2403

open scoped Matrix

/-! ### Part 1: Basic API for `BaseChange` and `torSubmodule` -/

lemma baseChangeMk_zero {R E M : Type*} [Ring R] [DivisionRing E]
    [AddCommGroup M] [Module R M] (ψ : R →+* E) :
    baseChangeMk ψ (0 : M) = 0 :=
  (torSubmodule ψ M).zero_mem

lemma baseChangeMk_add {R E M : Type*} [Ring R] [DivisionRing E]
    [AddCommGroup M] [Module R M] (ψ : R →+* E) (m₁ m₂ : M) :
    baseChangeMk ψ (m₁ + m₂) = baseChangeMk ψ m₁ + baseChangeMk ψ m₂ := by
  have hrel :
      Finsupp.single (m₁ + m₂) (1 : E) - Finsupp.single m₁ 1 - Finsupp.single m₂ 1 ∈
        baseChangeRel ψ M :=
    Submodule.subset_span (Or.inl ⟨m₁, m₂, rfl⟩)
  have hq : baseChangeMk ψ (m₁ + m₂) - baseChangeMk ψ m₁ - baseChangeMk ψ m₂ = 0 := by
    change Submodule.Quotient.mk (Finsupp.single (m₁ + m₂) (1 : E) - Finsupp.single m₁ 1 -
      Finsupp.single m₂ 1) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr hrel
  exact sub_eq_zero.mp (by rw [sub_sub] at hq; exact hq)

lemma baseChangeMk_smul {R E M : Type*} [Ring R] [DivisionRing E]
    [AddCommGroup M] [Module R M] (ψ : R →+* E) (r : R) (m : M) :
    baseChangeMk ψ (r • m) = ψ r • baseChangeMk ψ m := by
  have hrel :
      Finsupp.single (r • m) (1 : E) - Finsupp.single m (ψ r) ∈ baseChangeRel ψ M :=
    Submodule.subset_span (Or.inr ⟨r, m, rfl⟩)
  have hsmul : Finsupp.single m (ψ r) = ψ r • Finsupp.single m (1 : E) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsmul] at hrel
  have hq : baseChangeMk ψ (r • m) - ψ r • baseChangeMk ψ m = 0 := by
    change Submodule.Quotient.mk (Finsupp.single (r • m) (1 : E) -
      ψ r • Finsupp.single m (1 : E)) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr hrel
  exact sub_eq_zero.mp hq

lemma baseChangeMk_neg {R E M : Type*} [Ring R] [DivisionRing E]
    [AddCommGroup M] [Module R M] (ψ : R →+* E) (m : M) :
    baseChangeMk ψ (-m) = -baseChangeMk ψ m := by
  have h := baseChangeMk_add ψ m (-m)
  rw [add_neg_cancel, baseChangeMk_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma baseChangeMk_sub {R E M : Type*} [Ring R] [DivisionRing E]
    [AddCommGroup M] [Module R M] (ψ : R →+* E) (m₁ m₂ : M) :
    baseChangeMk ψ (m₁ - m₂) = baseChangeMk ψ m₁ - baseChangeMk ψ m₂ := by
  rw [sub_eq_add_neg, baseChangeMk_add, baseChangeMk_neg, sub_eq_add_neg]

lemma baseChangeMk_sum {R E M ι : Type*} [Ring R] [DivisionRing E]
    [AddCommGroup M] [Module R M] (ψ : R →+* E) (s : Finset ι) (f : ι → M) :
    baseChangeMk ψ (∑ i ∈ s, f i) = ∑ i ∈ s, baseChangeMk ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [baseChangeMk_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, baseChangeMk_add, ih]

noncomputable def baseChangeLift {R E M V : Type*} [Ring R] [DivisionRing E]
    [AddCommGroup M] [Module R M] [AddCommGroup V] [Module E V]
    (ψ : R →+* E) (f : M →+ V) (hf : ∀ (r : R) (m : M), f (r • m) = ψ r • f m) :
    BaseChange ψ M →ₗ[E] V :=
  Submodule.liftQ (baseChangeRel ψ M) (Finsupp.linearCombination E f) <| by
    rw [baseChangeRel, Submodule.span_le]
    rintro g (⟨m₁, m₂, rfl⟩ | ⟨r, m, rfl⟩)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub,
        Finsupp.linearCombination_single, one_smul, map_add, sub_sub, sub_self]
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub,
        Finsupp.linearCombination_single, one_smul, hf, sub_self]

@[simp]
lemma baseChangeLift_mk {R E M V : Type*} [Ring R] [DivisionRing E]
    [AddCommGroup M] [Module R M] [AddCommGroup V] [Module E V]
    (ψ : R →+* E) (f : M →+ V) (hf : ∀ (r : R) (m : M), f (r • m) = ψ r • f m) (m : M) :
    baseChangeLift ψ f hf (baseChangeMk ψ m) = f m := by
  simp [baseChangeLift, baseChangeMk]

lemma baseChange_ext {R E M V : Type*} [Ring R] [DivisionRing E]
    [AddCommGroup M] [Module R M] [AddCommGroup V] [Module E V]
    (ψ : R →+* E) {g₁ g₂ : BaseChange ψ M →ₗ[E] V}
    (h : ∀ m : M, g₁ (baseChangeMk ψ m) = g₂ (baseChangeMk ψ m)) : g₁ = g₂ := by
  apply Submodule.linearMap_qext
  ext m
  simpa [baseChangeMk] using h m

noncomputable def baseChangeMap {R E M N : Type*} [Ring R] [DivisionRing E]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (ψ : R →+* E) (g : M →ₗ[R] N) : BaseChange ψ M →ₗ[E] BaseChange ψ N :=
  baseChangeLift ψ
    { toFun := fun m => baseChangeMk ψ (g m)
      map_zero' := by simp [baseChangeMk_zero]
      map_add' := fun a b => by simp [baseChangeMk_add] }
    (fun r m => by simp [baseChangeMk_smul])

@[simp]
lemma baseChangeMap_mk {R E M N : Type*} [Ring R] [DivisionRing E]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (ψ : R →+* E) (g : M →ₗ[R] N) (m : M) :
    baseChangeMap ψ g (baseChangeMk ψ m) = baseChangeMk ψ (g m) := by
  simp [baseChangeMap]

lemma baseChangeMap_surjective {R E M N : Type*} [Ring R] [DivisionRing E]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (ψ : R →+* E) {g : M →ₗ[R] N} (hg : Function.Surjective g) :
    Function.Surjective (baseChangeMap ψ g) := by
  intro y
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f₁ f₂ ih₁ ih₂ =>
      obtain ⟨x₁, hx₁⟩ := ih₁
      obtain ⟨x₂, hx₂⟩ := ih₂
      exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]; rfl⟩
  | single n e =>
      obtain ⟨m, rfl⟩ := hg n
      refine ⟨e • baseChangeMk ψ m, ?_⟩
      rw [map_smul, baseChangeMap_mk, baseChangeMk, ← Submodule.Quotient.mk_smul,
        Finsupp.smul_single, smul_eq_mul, mul_one]

noncomputable def baseChangeEquiv {R E M N : Type*} [Ring R] [DivisionRing E]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (ψ : R →+* E) (e : M ≃ₗ[R] N) : BaseChange ψ M ≃ₗ[E] BaseChange ψ N :=
  LinearEquiv.ofLinearMap (baseChangeMap ψ e.toLinearMap) (baseChangeMap ψ e.symm.toLinearMap)
    (by apply baseChange_ext ψ; intro n; simp)
    (by apply baseChange_ext ψ; intro m; simp)

noncomputable def baseChangePiEquiv {R E : Type*} [Ring R] [DivisionRing E]
    (ψ : R →+* E) (n : ℕ) : BaseChange ψ (Fin n → R) ≃ₗ[E] (Fin n → E) :=
  LinearEquiv.ofLinearMap
    (baseChangeLift ψ
      { toFun := fun v i => ψ (v i)
        map_zero' := by ext i; simp
        map_add' := fun u v => by ext i; simp }
      (fun r v => by ext i; simp))
    { toFun := fun w => ∑ i : Fin n, w i • baseChangeMk ψ (Pi.single i (1 : R))
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum, smul_smul] }
    (by
      ext w j
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
        map_sum, map_smul, baseChangeLift_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim)
    (by
      apply baseChange_ext ψ
      intro v
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
        baseChangeLift_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hv : ∑ i : Fin n, ψ (v i) • baseChangeMk ψ (Pi.single i (1 : R)) =
          baseChangeMk ψ (∑ i : Fin n, v i • Pi.single i (1 : R)) := by
        rw [baseChangeMk_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [baseChangeMk_smul]
      rw [hv]
      congr 1
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim)

lemma torSubmodule_iff_forall_hom {R D M : Type*} [Ring R] [DivisionRing D]
    [AddCommGroup M] [Module R M] (φ : R →+* D) (m : M) :
    m ∈ torSubmodule φ M ↔
      ∀ f : M →+ D, (∀ (r : R) (x : M), f (r • x) = φ r * f x) → f m = 0 := by
  constructor
  · intro hm f hf
    have h0 : baseChangeMk φ m = 0 := hm
    let hlift := baseChangeLift φ f (fun r x => by simpa [smul_eq_mul] using hf r x)
    calc f m = hlift (baseChangeMk φ m) := (baseChangeLift_mk φ f _ m).symm
      _ = hlift 0 := by rw [h0]
      _ = 0 := map_zero _
  · intro hall
    change baseChangeMk φ m = 0
    by_contra hne
    let b := Module.Basis.ofVectorSpace D (BaseChange φ M)
    have hrepr : b.repr (baseChangeMk φ m) ≠ 0 := fun h0 =>
      hne (b.repr.injective (by rw [h0, map_zero]))
    obtain ⟨i, hi⟩ : ∃ i, b.repr (baseChangeMk φ m) i ≠ 0 := by
      by_contra h; push Not at h; exact hrepr (Finsupp.ext h)
    let f : M →+ D :=
      { toFun := fun x => b.coord i (baseChangeMk φ x)
        map_zero' := by simp [baseChangeMk_zero]
        map_add' := fun x y => by simp [baseChangeMk_add] }
    have hf : ∀ (r : R) (x : M), f (r • x) = φ r * f x := fun r x => by
      simp [f, baseChangeMk_smul, smul_eq_mul]
    exact hi (hall f hf)

lemma torSubmodule_eq_bot_iff_forall_hom {R D M : Type*} [Ring R] [DivisionRing D]
    [AddCommGroup M] [Module R M] (φ : R →+* D) :
    torSubmodule φ M = ⊥ ↔
      ∀ m : M, m ≠ 0 → ∃ f : M →+ D, (∀ (r : R) (x : M), f (r • x) = φ r * f x) ∧ f m ≠ 0 := by
  constructor
  · intro h m hm
    have hnot : m ∉ torSubmodule φ M := by rw [h, Submodule.mem_bot]; exact hm
    rw [torSubmodule_iff_forall_hom] at hnot
    push Not at hnot
    exact hnot
  · intro h
    rw [Submodule.eq_bot_iff]
    intro m hm
    by_contra hne
    obtain ⟨f, hf, hfm⟩ := h m hne
    exact hfm ((torSubmodule_iff_forall_hom φ m).mp hm f hf)

lemma torSubmodule_of_injective {R D M N : Type*} [Ring R] [DivisionRing D]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : R →+* D) (g : M →ₗ[R] N) (hg : Function.Injective g)
    (hN : torSubmodule φ N = ⊥) : torSubmodule φ M = ⊥ := by
  rw [torSubmodule_eq_bot_iff_forall_hom] at hN ⊢
  intro m hm
  have hgm : g m ≠ 0 := fun h0 => hm (hg (h0.trans (map_zero g).symm))
  obtain ⟨f, hf, hfgm⟩ := hN (g m) hgm
  refine ⟨f.comp g.toAddMonoidHom, fun r x => ?_, hfgm⟩
  simp [hf]

lemma torSubmodule_free_eq_bot {R D ι : Type*} [Ring R] [DivisionRing D]
    (φ : R →+* D) (hφ : Function.Injective φ) :
    torSubmodule φ (ι →₀ R) = ⊥ := by
  rw [torSubmodule_eq_bot_iff_forall_hom]
  intro v hv
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv (Finsupp.ext h)
  refine ⟨{ toFun := fun w => φ (w i)
            map_zero' := by simp
            map_add' := fun a b => by simp }, fun r w => by simp, ?_⟩
  intro h0
  exact hi (hφ (h0.trans (map_zero φ).symm))

lemma torSubmodule_pi_eq_bot {R D ι : Type*} {M : ι → Type*}
    [Ring R] [DivisionRing D] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (φ : R →+* D) (hM : ∀ i, torSubmodule φ (M i) = ⊥) :
    torSubmodule φ (∀ i, M i) = ⊥ := by
  rw [torSubmodule_eq_bot_iff_forall_hom]
  intro v hv
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨f, hf, hfi⟩ := (torSubmodule_eq_bot_iff_forall_hom φ).mp (hM i) (v i) hi
  refine ⟨{ toFun := fun w => f (w i)
            map_zero' := by simp
            map_add' := fun a b => by simp }, fun r w => by simp [hf], hfi⟩

lemma torSubmodule_prod_eq_bot {R D M N : Type*} [Ring R] [DivisionRing D]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : R →+* D) (hM : torSubmodule φ M = ⊥) (hN : torSubmodule φ N = ⊥) :
    torSubmodule φ (M × N) = ⊥ := by
  rw [torSubmodule_eq_bot_iff_forall_hom]
  intro p hp
  by_cases h1 : p.1 ≠ 0
  · obtain ⟨f, hf, hf1⟩ := (torSubmodule_eq_bot_iff_forall_hom φ).mp hM p.1 h1
    exact ⟨{ toFun := fun q => f q.1
             map_zero' := by simp
             map_add' := fun a b => by simp }, fun r q => by simp [hf], hf1⟩
  · push Not at h1
    have h2 : p.2 ≠ 0 := fun h2 => hp (Prod.ext h1 h2)
    obtain ⟨f, hf, hf2⟩ := (torSubmodule_eq_bot_iff_forall_hom φ).mp hN p.2 h2
    exact ⟨{ toFun := fun q => f q.2
             map_zero' := by simp
             map_add' := fun a b => by simp }, fun r q => by simp [hf], hf2⟩

noncomputable def baseChangeQuotTorEquiv {R D M : Type*} [Ring R] [DivisionRing D]
    [AddCommGroup M] [Module R M] (φ : R →+* D) :
    BaseChange φ (M ⧸ torSubmodule φ M) ≃ₗ[D] BaseChange φ M :=
  let fQ : (M ⧸ torSubmodule φ M) →+ BaseChange φ M :=
    QuotientAddGroup.lift (torSubmodule φ M).toAddSubgroup
      { toFun := fun m => baseChangeMk φ m
        map_zero' := baseChangeMk_zero φ
        map_add' := baseChangeMk_add φ }
      (fun m hm => hm)
  have hfQ_mk : ∀ m : M, fQ (Submodule.Quotient.mk m) = baseChangeMk φ m := fun _ => rfl
  have hfQ_smul : ∀ (r : R) (q : M ⧸ torSubmodule φ M), fQ (r • q) = φ r • fQ q := by
    intro r q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change baseChangeMk φ (r • m) = φ r • baseChangeMk φ m
    exact baseChangeMk_smul φ r m
  LinearEquiv.ofLinearMap
    (baseChangeLift φ fQ hfQ_smul)
    (baseChangeMap φ (torSubmodule φ M).mkQ)
    (by
      apply baseChange_ext φ
      intro m
      simp only [LinearMap.comp_apply, LinearMap.id_apply, baseChangeMap_mk, baseChangeLift_mk]
      exact hfQ_mk m)
    (by
      apply baseChange_ext φ
      intro q
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      simp only [LinearMap.comp_apply, LinearMap.id_apply, baseChangeLift_mk]
      rw [hfQ_mk, baseChangeMap_mk]
      rfl)

lemma baseChangeQuotTorEquiv_mk {R D M : Type*} [Ring R] [DivisionRing D]
    [AddCommGroup M] [Module R M] (φ : R →+* D) (m : M) :
    baseChangeQuotTorEquiv φ (baseChangeMk φ (Submodule.Quotient.mk (p := torSubmodule φ M) m)) =
      baseChangeMk φ m := by
  have hsymm : (baseChangeQuotTorEquiv φ).symm (baseChangeMk φ m) =
      baseChangeMk φ (Submodule.Quotient.mk (p := torSubmodule φ M) m) :=
    baseChangeMap_mk φ (torSubmodule φ M).mkQ m
  rw [← hsymm, LinearEquiv.apply_symm_apply]

lemma torSubmodule_quot_tor_eq_bot {R D M : Type*} [Ring R] [DivisionRing D]
    [AddCommGroup M] [Module R M] (φ : R →+* D) :
    torSubmodule φ (M ⧸ torSubmodule φ M) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.Quotient.mk_eq_zero]
  have h0 : baseChangeMk φ (Submodule.Quotient.mk (p := torSubmodule φ M) m) = 0 := hq
  have h1 := congrArg (baseChangeQuotTorEquiv φ) h0
  rw [baseChangeQuotTorEquiv_mk, map_zero] at h1
  exact h1

lemma baseChangeMk_injective_of_tor_eq_bot {R D M : Type*} [Ring R] [DivisionRing D]
    [AddCommGroup M] [Module R M] (φ : R →+* D) (h : torSubmodule φ M = ⊥) :
    Function.Injective (baseChangeMk φ (M := M)) := by
  intro a b hab
  have hsub : baseChangeMk φ (a - b) = 0 := by rw [baseChangeMk_sub, hab, sub_self]
  have hmem : a - b ∈ torSubmodule φ M := hsub
  rw [h, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-! ### Part 2: Noncommutative Division-Ring Matrix Rank -/

section DivRingRank

variable {l m m₀ n n₀ p R D : Type*}

def rightMulVecLin [Semiring R] [Fintype n] (A : Matrix m n R) :
    (n → R) →ₗ[Rᵐᵒᵖ] (m → R) :=
  Matrix.mulVecBilin R Rᵐᵒᵖ A

def leftVecMulLin [Semiring R] [Fintype m] (A : Matrix m n R) :
    (m → R) →ₗ[R] (n → R) :=
  A.vecMulLinear

def rightColSpace [Semiring R] [Fintype n] (A : Matrix m n R) : Submodule Rᵐᵒᵖ (m → R) :=
  LinearMap.range (rightMulVecLin A)

def leftRowSpace [Semiring R] [Fintype m] (A : Matrix m n R) : Submodule R (n → R) :=
  LinearMap.range (leftVecMulLin A)

@[simp] lemma rightMulVecLin_apply [Semiring R] [Fintype n] (A : Matrix m n R) (x : n → R) :
    rightMulVecLin A x = A *ᵥ x := rfl

@[simp] lemma leftVecMulLin_apply [Semiring R] [Fintype m] (A : Matrix m n R) (y : m → R) :
    leftVecMulLin A y = y ᵥ* A := rfl

lemma rightMulVecLin_mul [Semiring R] [Fintype p] [Fintype n]
    (A : Matrix m p R) (B : Matrix p n R) :
    rightMulVecLin (A * B) = (rightMulVecLin A).comp (rightMulVecLin B) :=
  LinearMap.ext fun x => (Matrix.mulVec_mulVec x A B).symm

lemma mulVec_eq_sum_smul_col [Semiring R] [Fintype n] (A : Matrix m n R) (x : n → R) :
    A *ᵥ x = ∑ j : n, MulOpposite.op (x j) • A.col j := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply]

lemma rightColSpace_eq_span_cols [Semiring R] [Fintype n] (A : Matrix m n R) :
    rightColSpace A = Submodule.span Rᵐᵒᵖ (Set.range A.col) := by
  classical
  apply le_antisymm
  · rintro v ⟨x, rfl⟩
    rw [rightMulVecLin_apply, mulVec_eq_sum_smul_col]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single j 1, by simp [rightMulVecLin_apply]⟩

lemma leftRowSpace_eq_span_rows [Semiring R] [Fintype m] (A : Matrix m n R) :
    leftRowSpace A = Submodule.span R (Set.range A.row) := by
  classical
  apply le_antisymm
  · rintro w ⟨y, rfl⟩
    have hy : y ᵥ* A = ∑ i : m, y i • A.row i := by
      ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [leftVecMulLin_apply, hy]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    ext j
    simp only [leftVecMulLin_apply, Matrix.vecMul, dotProduct, Matrix.row_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

def piOpLinearEquiv (n D : Type*) [Semiring D] : (n → D) ≃ₗ[Dᵐᵒᵖ] (n → Dᵐᵒᵖ) where
  toFun x i := MulOpposite.op (x i)
  invFun x i := MulOpposite.unop (x i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := by
    ext i
    change MulOpposite.op (x i * MulOpposite.unop c) = c * MulOpposite.op (x i)
    rw [MulOpposite.op_mul, MulOpposite.op_unop]

lemma finite_pi_op (n D : Type*) [Finite n] [DivisionRing D] :
    Module.Finite Dᵐᵒᵖ (n → D) := Module.Finite.equiv (piOpLinearEquiv n D).symm

lemma finrank_pi_op (n D : Type*) [Fintype n] [DivisionRing D] :
    Module.finrank Dᵐᵒᵖ (n → D) = Fintype.card n :=
  (piOpLinearEquiv n D).finrank_eq.trans (Module.finrank_pi Dᵐᵒᵖ)

lemma finite_rightColSpace [Fintype n] [DivisionRing D] (A : Matrix m n D) :
    Module.Finite Dᵐᵒᵖ (rightColSpace A) := by
  have : Module.Finite Dᵐᵒᵖ (n → D) := finite_pi_op n D
  exact Module.Finite.range (rightMulVecLin A)

lemma finrank_eq_of_ringEquiv {R S M N : Type*}
    [DivisionRing R] [DivisionRing S] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module S N] [Module.Finite R M]
    (e : R ≃+* S) (f : M ≃+ N) (hf : ∀ r x, f (r • x) = e r • f x) :
    Module.finrank R M = Module.finrank S N := by
  have hf_symm : ∀ s y, f.symm (s • y) = e.symm s • f.symm y := fun s y => f.injective <| by
    rw [f.apply_symm_apply, hf, e.apply_symm_apply, f.apply_symm_apply]
  let b := Module.finBasis R M
  have hli : LinearIndependent S (fun i => f (b i)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h0 : f.symm (∑ j, g j • f (b j)) = 0 := by rw [hg, map_zero]
    rw [map_sum] at h0
    have h1 : ∑ j, e.symm (g j) • b j = 0 := by
      simpa only [hf_symm, AddEquiv.symm_apply_apply] using h0
    exact e.symm.injective
      (((Fintype.linearIndependent_iff.mp b.linearIndependent) _ h1 i).trans (map_zero e.symm).symm)
  have hsp : ⊤ ≤ Submodule.span S (Set.range fun i => f (b i)) := fun y _ => by
    have hfy : y = ∑ i, e (b.repr (f.symm y) i) • f (b i) := by
      simpa only [AddEquiv.apply_symm_apply, map_sum, hf] using
        congrArg f (b.sum_repr (f.symm y)).symm
    rw [hfy]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

noncomputable def divRingRank [Fintype n] [DivisionRing D] (A : Matrix m n D) : ℕ :=
  Module.finrank Dᵐᵒᵖ (rightColSpace A)

lemma divRingRank_le_card_rows [Fintype m] [Fintype n] [DivisionRing D] (A : Matrix m n D) :
    divRingRank A ≤ Fintype.card m := by
  have : Module.Finite Dᵐᵒᵖ (m → D) := finite_pi_op m D
  exact (Submodule.finrank_le (rightColSpace A)).trans_eq (finrank_pi_op m D)

lemma divRingRank_le_card_cols [Fintype n] [DivisionRing D] (A : Matrix m n D) :
    divRingRank A ≤ Fintype.card n := by
  have : Module.Finite Dᵐᵒᵖ (n → D) := finite_pi_op n D
  exact (rightMulVecLin A).finrank_range_le.trans_eq (finrank_pi_op n D)

lemma finrank_ker_rightMulVecLin_add_divRingRank [Fintype n] [DivisionRing D] (A : Matrix m n D) :
    Module.finrank Dᵐᵒᵖ (LinearMap.ker (rightMulVecLin A)) + divRingRank A = Fintype.card n := by
  have : Module.Finite Dᵐᵒᵖ (n → D) := finite_pi_op n D
  rw [divRingRank, rightColSpace, add_comm, (rightMulVecLin A).finrank_range_add_finrank_ker,
    finrank_pi_op]

lemma divRingRank_mul_le_left [Fintype p] [Fintype n] [DivisionRing D]
    (A : Matrix m p D) (B : Matrix p n D) :
    divRingRank (A * B) ≤ divRingRank A := by
  have : Module.Finite Dᵐᵒᵖ (LinearMap.range (rightMulVecLin A)) := finite_rightColSpace A
  rw [divRingRank, divRingRank, rightColSpace, rightColSpace, rightMulVecLin_mul]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range (rightMulVecLin B) (rightMulVecLin A))

lemma divRingRank_mul_le_right [Fintype p] [Fintype n] [DivisionRing D]
    (A : Matrix m p D) (B : Matrix p n D) :
    divRingRank (A * B) ≤ divRingRank B := by
  have : Module.Finite Dᵐᵒᵖ (LinearMap.range (rightMulVecLin B)) := finite_rightColSpace B
  rw [divRingRank, divRingRank, rightColSpace, rightColSpace, rightMulVecLin_mul,
    LinearMap.range_comp]
  exact Submodule.finrank_map_le (rightMulVecLin A) (LinearMap.range (rightMulVecLin B))

lemma divRingRank_submatrix_le [Fintype n] [Fintype n₀] [DivisionRing D]
    (A : Matrix m n D) (r : m₀ → m) (c : n₀ → n) :
    divRingRank (A.submatrix r c) ≤ divRingRank A := by
  have : Module.Finite Dᵐᵒᵖ (rightColSpace A) := finite_rightColSpace A
  have hle1 : divRingRank (A.submatrix id c) ≤ divRingRank A := by
    apply Submodule.finrank_mono
    rw [rightColSpace_eq_span_cols, rightColSpace_eq_span_cols]
    exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨c j, rfl⟩)
  have : Module.Finite Dᵐᵒᵖ (rightColSpace (A.submatrix id c)) :=
    finite_rightColSpace (A.submatrix id c)
  let π : (m → D) →ₗ[Dᵐᵒᵖ] (m₀ → D) :=
    { toFun := fun v i => v (r i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmap : rightColSpace (A.submatrix r c) = (rightColSpace (A.submatrix id c)).map π := by
    ext v
    simp only [rightColSpace, LinearMap.mem_range, Submodule.mem_map, rightMulVecLin_apply]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(A.submatrix id c) *ᵥ x, ⟨x, rfl⟩, ?_⟩
      ext i; rfl
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨x, ?_⟩
      ext i; rfl
  rw [divRingRank, hmap]
  exact (Submodule.finrank_map_le π _).trans hle1

lemma exists_eq_mul_fin_divRingRank [Fintype n] [DivisionRing D] (A : Matrix m n D) :
    ∃ U : Matrix m (Fin (divRingRank A)) D, ∃ V : Matrix (Fin (divRingRank A)) n D, A = U * V := by
  have : Module.Finite Dᵐᵒᵖ (rightColSpace A) := finite_rightColSpace A
  let b : Module.Basis (Fin (divRingRank A)) Dᵐᵒᵖ (rightColSpace A) :=
    Module.finBasis Dᵐᵒᵖ (rightColSpace A)
  let U : Matrix m (Fin (divRingRank A)) D := Matrix.of fun i k => (b k : m → D) i
  let V : Matrix (Fin (divRingRank A)) n D :=
    Matrix.of fun k j => MulOpposite.unop (b.repr ⟨A.col j, by
      rw [rightColSpace_eq_span_cols]; exact Submodule.subset_span ⟨j, rfl⟩⟩ k)
  refine ⟨U, V, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  have hval := congrArg (fun u : rightColSpace A => (u : m → D) i)
    (b.sum_repr ⟨A.col j, by
      rw [rightColSpace_eq_span_cols]; exact Submodule.subset_span ⟨j, rfl⟩⟩)
  simpa only [U, V, Matrix.of_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    Finset.sum_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, Matrix.col_apply] using
    hval.symm

private lemma finrank_leftRowSpace_le_finrank_rightColSpace [Fintype m] [Fintype n] [DivisionRing D]
    (A : Matrix m n D) :
    Module.finrank D (leftRowSpace A) ≤ Module.finrank Dᵐᵒᵖ (rightColSpace A) := by
  obtain ⟨U, V, hUV⟩ := exists_eq_mul_fin_divRingRank A
  have hle : leftRowSpace A ≤ leftRowSpace V := by
    rintro w ⟨y, rfl⟩
    exact ⟨y ᵥ* U, by rw [leftVecMulLin_apply, leftVecMulLin_apply, Matrix.vecMul_vecMul, ← hUV]⟩
  have : Module.Finite D (leftRowSpace V) := by
    rw [leftRowSpace]; exact Module.Finite.range (leftVecMulLin V)
  calc
    Module.finrank D (leftRowSpace A) ≤ Module.finrank D (leftRowSpace V) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin (divRingRank A)) := by
      rw [leftRowSpace]; exact (leftVecMulLin V).finrank_range_le.trans_eq (Module.finrank_pi D)
    _ = Module.finrank Dᵐᵒᵖ (rightColSpace A) := Fintype.card_fin (divRingRank A)

lemma divRingRank_map_op_transpose_eq_finrank_leftRowSpace [Fintype m] [DivisionRing D]
    (A : Matrix m n D) :
    divRingRank ((A.map MulOpposite.op)ᵀ) = Module.finrank D (leftRowSpace A) := by
  let e : D ≃+* (Dᵐᵒᵖ)ᵐᵒᵖ :=
    { toFun := fun r => MulOpposite.op (MulOpposite.op r)
      invFun := fun r => MulOpposite.unop (MulOpposite.unop r)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_mul' := fun _ _ => by simp, map_add' := fun _ _ => by simp }
  let B : Matrix n m Dᵐᵒᵖ := (A.map MulOpposite.op)ᵀ
  have hmul : ∀ y : m → D, B *ᵥ (fun i => MulOpposite.op (y i)) =
      fun j => MulOpposite.op ((y ᵥ* A) j) := fun y => by
    ext j
    simp only [B, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
      Matrix.map_apply, ← MulOpposite.op_mul]
    exact (map_sum MulOpposite.opAddEquiv _ _).symm
  have hmem : ∀ w : n → D, w ∈ leftRowSpace A ↔
      (fun j => MulOpposite.op (w j)) ∈ rightColSpace B := fun w => by
    simp only [leftRowSpace, rightColSpace, LinearMap.mem_range, leftVecMulLin_apply,
      rightMulVecLin_apply]
    refine ⟨fun ⟨y, hy⟩ => ⟨fun i => MulOpposite.op (y i), by rw [hmul, hy]⟩,
      fun ⟨x, hx⟩ => ⟨fun i => MulOpposite.unop (x i), funext fun j => MulOpposite.op_injective ?_⟩⟩
    simpa only [MulOpposite.op_unop] using
      (congrFun (hmul (fun i => MulOpposite.unop (x i))) j).symm.trans (congrFun hx j)
  let f : leftRowSpace A ≃+ rightColSpace B :=
    { toFun := fun w => ⟨fun j => MulOpposite.op (w.1 j), (hmem w.1).mp w.2⟩
      invFun := fun u => ⟨fun j => MulOpposite.unop (u.1 j),
        (hmem (fun j => MulOpposite.unop (u.1 j))).mpr (by simp)⟩
      left_inv := fun _ => by apply Subtype.ext; ext j; simp
      right_inv := fun _ => by apply Subtype.ext; ext j; simp
      map_add' := fun _ _ => by apply Subtype.ext; ext j; simp }
  have hf : ∀ (r : D) (w : leftRowSpace A), f (r • w) = e r • f w := fun r w => by
    apply Subtype.ext; ext j
    change MulOpposite.op (r * w.1 j) = MulOpposite.op (w.1 j) * MulOpposite.op r
    exact MulOpposite.op_mul r (w.1 j)
  have : Module.Finite D (leftRowSpace A) := by
    rw [leftRowSpace]; exact Module.Finite.range (leftVecMulLin A)
  exact (finrank_eq_of_ringEquiv e f hf).symm

lemma divRingRank_eq_finrank_leftRowSpace [Fintype m] [Fintype n] [DivisionRing D]
    (A : Matrix m n D) :
    divRingRank A = Module.finrank D (leftRowSpace A) := by
  apply le_antisymm
  · let B : Matrix n m Dᵐᵒᵖ := (A.map MulOpposite.op)ᵀ
    have hB := finrank_leftRowSpace_le_finrank_rightColSpace B
    have hB_col : Module.finrank (Dᵐᵒᵖ)ᵐᵒᵖ (rightColSpace B) = Module.finrank D (leftRowSpace A) :=
      divRingRank_map_op_transpose_eq_finrank_leftRowSpace A
    have hmap : (rightColSpace A).map (piOpLinearEquiv m D : (m → D) →ₗ[Dᵐᵒᵖ] (m → Dᵐᵒᵖ)) =
        leftRowSpace B := by
      ext u
      simp only [Submodule.mem_map, rightColSpace, leftRowSpace, LinearMap.mem_range,
        rightMulVecLin_apply, leftVecMulLin_apply]
      have hmul : ∀ x : n → D, (fun j => MulOpposite.op (x j)) ᵥ* B =
          piOpLinearEquiv m D (A *ᵥ x) := fun x => by
        ext i
        simp only [B, piOpLinearEquiv, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
          Matrix.map_apply, ← MulOpposite.op_mul]
        exact (map_sum MulOpposite.opAddEquiv _ _).symm
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨fun j => MulOpposite.op (x j), hmul x⟩
      · rintro ⟨y, rfl⟩
        refine ⟨A *ᵥ (fun j => MulOpposite.unop (y j)), ⟨fun j => MulOpposite.unop (y j), rfl⟩, ?_⟩
        simpa [MulOpposite.op_unop] using (hmul (fun j => MulOpposite.unop (y j))).symm
    have hB_row : Module.finrank Dᵐᵒᵖ (leftRowSpace B) = Module.finrank Dᵐᵒᵖ (rightColSpace A) := by
      rw [← hmap, LinearEquiv.finrank_map_eq]
    rw [divRingRank]
    omega
  · exact finrank_leftRowSpace_le_finrank_rightColSpace A

lemma isUnit_iff_injective_rightMulVecLin [DecidableEq n] [Fintype n] [DivisionRing D]
    (A : Matrix n n D) :
    IsUnit A ↔ Function.Injective (rightMulVecLin A) := by
  have : Module.Finite Dᵐᵒᵖ (n → D) := finite_pi_op n D
  constructor
  · rintro ⟨u, rfl⟩ x y hxy
    have h := congrArg (fun v => (↑u⁻¹ : Matrix n n D) *ᵥ v) hxy
    simpa only [rightMulVecLin_apply, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using h
  · intro hinj
    let e : (n → D) ≃ₗ[Dᵐᵒᵖ] (n → D) :=
      LinearMap.linearEquivOfInjective (rightMulVecLin A) hinj rfl
    let B : Matrix n n D := Matrix.of fun i j => e.symm (Pi.single j 1) i
    have hB : ∀ x : n → D, B *ᵥ x = e.symm x := fun x => by
      have hx : x = ∑ j : n, MulOpposite.op (x j) • Pi.single j (1 : D) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      calc
        B *ᵥ x = ∑ j : n, MulOpposite.op (x j) • B.col j := mulVec_eq_sum_smul_col B x
        _ = ∑ j : n, MulOpposite.op (x j) • e.symm (Pi.single j 1) :=
          Finset.sum_congr rfl fun _ _ => rfl
        _ = e.symm (∑ j : n, MulOpposite.op (x j) • Pi.single j (1 : D)) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun j _ => (map_smul e.symm _ _).symm
        _ = e.symm x := by rw [← hx]
    have hAB : A * B = 1 := by
      ext i j
      simpa [Matrix.mulVec_single_one] using congrFun
        (by rw [← Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]; exact e.apply_symm_apply (Pi.single j 1) :
          (A * B) *ᵥ Pi.single j (1 : D) = (1 : Matrix n n D) *ᵥ Pi.single j 1) i
    have hBA : B * A = 1 := by
      ext i j
      simpa [Matrix.mulVec_single_one] using congrFun
        (by rw [← Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]; exact e.symm_apply_apply (Pi.single j 1) :
          (B * A) *ᵥ Pi.single j (1 : D) = (1 : Matrix n n D) *ᵥ Pi.single j 1) i
    exact ⟨⟨A, B, hAB, hBA⟩, rfl⟩

lemma isUnit_iff_divRingRank_eq [DecidableEq n] [Fintype n] [DivisionRing D] (A : Matrix n n D) :
    IsUnit A ↔ divRingRank A = Fintype.card n := by
  have : Module.Finite Dᵐᵒᵖ (n → D) := finite_pi_op n D
  have : Module.Finite Dᵐᵒᵖ (LinearMap.ker (rightMulVecLin A)) :=
    Submodule.finiteDimensional_of_le (le_top : LinearMap.ker (rightMulVecLin A) ≤ ⊤)
  rw [isUnit_iff_injective_rightMulVecLin, ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have := finrank_ker_rightMulVecLin_add_divRingRank A
  omega

lemma isUnit_iff_exists_mul_eq_one [DecidableEq n] [Fintype n] [DivisionRing D] (A : Matrix n n D) :
    IsUnit A ↔ ∃ B : Matrix n n D, B * A = 1 := by
  refine ⟨fun ⟨u, hu⟩ => ⟨(↑u⁻¹ : Matrix n n D), hu ▸ Units.inv_mul u⟩, fun ⟨B, hBA⟩ => ?_⟩
  rw [isUnit_iff_injective_rightMulVecLin]
  intro x y hxy
  simpa only [rightMulVecLin_apply, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] using
    congrArg (fun v => B *ᵥ v) hxy

lemma isUnit_iff_exists_eq_mul_one [DecidableEq n] [Fintype n] [DivisionRing D] (A : Matrix n n D) :
    IsUnit A ↔ ∃ B : Matrix n n D, A * B = 1 := by
  refine ⟨fun ⟨u, hu⟩ => ⟨(↑u⁻¹ : Matrix n n D), hu ▸ Units.mul_inv u⟩, fun ⟨B, hAB⟩ => ?_⟩
  have hge : Fintype.card n ≤ divRingRank A := by
    have h1 : divRingRank (1 : Matrix n n D) = Fintype.card n := by
      rw [divRingRank, rightColSpace]
      have : rightMulVecLin (1 : Matrix n n D) = LinearMap.id :=
        LinearMap.ext fun x => Matrix.one_mulVec x
      rw [this, LinearMap.range_id, finrank_top, finrank_pi_op]
    rw [← h1, ← hAB]
    exact divRingRank_mul_le_left A B
  rw [isUnit_iff_divRingRank_eq]
  exact le_antisymm (divRingRank_le_card_cols A) hge

lemma exists_left_inv_of_divRingRank_eq_cols [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    [DivisionRing D] (A : Matrix m n D) (h : divRingRank A = Fintype.card n) :
    ∃ B : Matrix n m D, B * A = 1 := by
  have : Module.Finite Dᵐᵒᵖ (n → D) := finite_pi_op n D
  have : Module.Finite Dᵐᵒᵖ (m → D) := finite_pi_op m D
  have hker : LinearMap.ker (rightMulVecLin A) = ⊥ := by
    rw [← Submodule.finrank_eq_zero]
    have := finrank_ker_rightMulVecLin_add_divRingRank A
    omega
  obtain ⟨L, hL⟩ := (rightMulVecLin A).exists_leftInverse_of_injective hker
  let B : Matrix n m D := Matrix.of fun i j => L (Pi.single j 1) i
  refine ⟨B, ?_⟩
  have hB : ∀ v : m → D, B *ᵥ v = L v := fun v => by
    have hv : v = ∑ j : m, MulOpposite.op (v j) • Pi.single j (1 : D) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    calc
      B *ᵥ v = ∑ j : m, MulOpposite.op (v j) • B.col j := mulVec_eq_sum_smul_col B v
      _ = ∑ j : m, MulOpposite.op (v j) • L (Pi.single j 1) :=
        Finset.sum_congr rfl fun _ _ => rfl
      _ = L (∑ j : m, MulOpposite.op (v j) • Pi.single j (1 : D)) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun j _ => (map_smul L _ _).symm
      _ = L v := by rw [← hv]
  ext i j
  have h1 := congrFun (congrArg (fun f => f (Pi.single j (1 : D))) hL) i
  change L (A *ᵥ Pi.single j (1 : D)) i = (Pi.single (M := fun _ => D) j (1 : D)) i at h1
  have h2 : (B * A) i j = ((B * A) *ᵥ Pi.single j (1 : D)) i := by
    rw [Matrix.mulVec_single_one]
    rfl
  rw [h2, ← Matrix.mulVec_mulVec, hB, h1, Matrix.one_apply, Pi.single_apply]

end DivRingRank

/-! ### Part 3: BaseChange of Matrix Cokernel and Universal Rank Inequality -/

/-- The finitely presented left `R`-module `R^n / leftRowSpace A` associated to `A : Matrix (Fin r) (Fin n) R`. -/
abbrev MatrixCoker {R : Type*} [Ring R] {r n : ℕ} (A : Matrix (Fin r) (Fin n) R) : Type _ :=
  (Fin n → R) ⧸ leftRowSpace A

instance instFinitePresentation_matrixCoker {R : Type*} [Ring R] {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) R) : Module.FinitePresentation R (MatrixCoker A) := by
  classical
  refine Module.finitePresentation_of_free_of_surjective
    (leftRowSpace A).mkQ (Submodule.mkQ_surjective _) ?_
  rw [Submodule.ker_mkQ, leftRowSpace_eq_span_rows]
  exact Submodule.fg_span (Set.finite_range A.row)

/-- `BaseChange ψ (R^n / leftRowSpace A) ≃ₗ[E] (Fin n → E) ⧸ leftRowSpace (A.map ψ)`. -/
noncomputable def baseChangeMatrixCokerEquiv {R E : Type*} [Ring R] [DivisionRing E]
    (ψ : R →+* E) {r n : ℕ} (A : Matrix (Fin r) (Fin n) R) :
    BaseChange ψ (MatrixCoker A) ≃ₗ[E] ((Fin n → E) ⧸ leftRowSpace (A.map ψ)) := by
  let S := leftRowSpace (A.map ψ)
  let toE : (Fin n → R) →+ (Fin n → E) :=
    { toFun := fun v j => ψ (v j)
      map_zero' := by ext j; simp
      map_add' := fun u v => by ext j; simp }
  have htoE_smul : ∀ (c : R) (v : Fin n → R), toE (c • v) = ψ c • toE v := fun c v => by
    ext j; simp [toE]
  have htoE_row : ∀ v ∈ leftRowSpace A, toE v ∈ S := by
    rintro v ⟨y, rfl⟩
    refine ⟨fun i => ψ (y i), ?_⟩
    ext j
    simp [toE, leftVecMulLin_apply, Matrix.vecMul, dotProduct, map_sum, map_mul]
  let fQ : MatrixCoker A →+ ((Fin n → E) ⧸ S) :=
    QuotientAddGroup.lift (leftRowSpace A).toAddSubgroup (S.mkQ.toAddMonoidHom.comp toE) (by
      intro v hv
      change S.mkQ (toE v) = 0
      exact (Submodule.Quotient.mk_eq_zero S).mpr (htoE_row v hv))
  have hfQ_smul : ∀ (c : R) (q : MatrixCoker A), fQ (c • q) = ψ c • fQ q := by
    intro c q
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change S.mkQ (toE (c • v)) = ψ c • S.mkQ (toE v)
    rw [htoE_smul, map_smul]
  let fwd : BaseChange ψ (MatrixCoker A) →ₗ[E] ((Fin n → E) ⧸ S) :=
    baseChangeLift ψ fQ hfQ_smul
  let bwd0 : (Fin n → E) →ₗ[E] BaseChange ψ (MatrixCoker A) :=
    (baseChangeMap ψ (leftRowSpace A).mkQ).comp (baseChangePiEquiv ψ n).symm.toLinearMap
  have hbwd0_ker : S ≤ LinearMap.ker bwd0 := by
    rintro w ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    have hy : y ᵥ* (A.map ψ) = ∑ i : Fin r, y i • (A.map ψ).row i := by
      ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    change bwd0 (y ᵥ* (A.map ψ)) = 0
    rw [hy, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    have hrow : bwd0 ((A.map ψ).row i) = 0 := by
      have h1 : (baseChangePiEquiv ψ n).symm ((A.map ψ).row i) =
          baseChangeMk ψ (A.row i) := by
        apply (baseChangePiEquiv ψ n).injective
        rw [LinearEquiv.apply_symm_apply]
        ext j
        simp [baseChangePiEquiv]
      change baseChangeMap ψ (leftRowSpace A).mkQ
        ((baseChangePiEquiv ψ n).symm ((A.map ψ).row i)) = 0
      rw [h1, baseChangeMap_mk]
      have hmem : A.row i ∈ leftRowSpace A := by
        rw [leftRowSpace_eq_span_rows]; exact Submodule.subset_span ⟨i, rfl⟩
      have hmk0 : (leftRowSpace A).mkQ (A.row i) = 0 :=
        (Submodule.Quotient.mk_eq_zero (leftRowSpace A)).mpr hmem
      rw [hmk0, baseChangeMk_zero]
    rw [hrow, smul_zero]
  let bwd : ((Fin n → E) ⧸ S) →ₗ[E] BaseChange ψ (MatrixCoker A) :=
    Submodule.liftQ S bwd0 hbwd0_ker
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply Submodule.linearMap_qext
    apply LinearMap.ext
    intro w
    have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : E) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    conv_rhs => rw [hw]
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply,
      map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hpi : (baseChangePiEquiv ψ n).symm (Pi.single j (1 : E)) =
        baseChangeMk ψ (Pi.single j (1 : R)) := by
      apply (baseChangePiEquiv ψ n).injective
      rw [LinearEquiv.apply_symm_apply]
      ext k
      by_cases hjk : k = j
      · subst hjk; simp [baseChangePiEquiv]
      · simp [baseChangePiEquiv, Pi.single_eq_of_ne hjk]
    change fwd (baseChangeMap ψ (leftRowSpace A).mkQ
      ((baseChangePiEquiv ψ n).symm (Pi.single j (1 : E)))) = S.mkQ (Pi.single j 1)
    rw [hpi, baseChangeMap_mk]
    dsimp only [fwd]
    rw [baseChangeLift_mk]
    change S.mkQ (toE (Pi.single j (1 : R))) = S.mkQ (Pi.single j (1 : E))
    congr 1
    ext k
    by_cases hjk : k = j
    · subst hjk; simp [toE]
    · simp [toE, Pi.single_eq_of_ne hjk]
  · apply baseChange_ext ψ
    intro q
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, baseChangeLift_mk]
    change bwd (S.mkQ (toE v)) = baseChangeMk ψ ((leftRowSpace A).mkQ v)
    change bwd0 (toE v) = baseChangeMk ψ ((leftRowSpace A).mkQ v)
    have hpi : (baseChangePiEquiv ψ n).symm (toE v) = baseChangeMk ψ v := by
      apply (baseChangePiEquiv ψ n).injective
      rw [LinearEquiv.apply_symm_apply]
      ext j; simp [baseChangePiEquiv, toE]
    change baseChangeMap ψ (leftRowSpace A).mkQ ((baseChangePiEquiv ψ n).symm (toE v)) =
      baseChangeMk ψ ((leftRowSpace A).mkQ v)
    rw [hpi, baseChangeMap_mk]

lemma finrank_baseChange_matrixCoker_add_divRingRank {R E : Type*} [Ring R] [DivisionRing E]
    (ψ : R →+* E) {r n : ℕ} (A : Matrix (Fin r) (Fin n) R) :
    Module.finrank E (BaseChange ψ (MatrixCoker A)) + divRingRank (A.map ψ) = n := by
  rw [(baseChangeMatrixCokerEquiv ψ A).finrank_eq, divRingRank_eq_finrank_leftRowSpace]
  have h := Submodule.finrank_quotient_add_finrank (leftRowSpace (A.map ψ))
  simpa [Module.finrank_pi] using h

/-- From `IsUniversalDivisionRingOfFractions φ`, for every division `R`-ring `ψ : R →+* E`
and every matrix `A` over `R`, `divRingRank (A.map ψ) ≤ divRingRank (A.map φ)`. -/
lemma divRingRank_le_of_universal {R D E : Type} [Ring R] [DivisionRing D] [DivisionRing E]
    {φ : R →+* D} (hU : IsUniversalDivisionRingOfFractions φ) (ψ : R →+* E)
    {r n : ℕ} (A : Matrix (Fin r) (Fin n) R) :
    divRingRank (A.map ψ) ≤ divRingRank (A.map φ) := by
  have hdim := hU.2.2 E ψ (MatrixCoker A)
  have hD := finrank_baseChange_matrixCoker_add_divRingRank φ A
  have hE := finrank_baseChange_matrixCoker_add_divRingRank ψ A
  omega

lemma isUnit_mapMatrix_of_universal {R D E : Type} [Ring R] [DivisionRing D] [DivisionRing E]
    {φ : R →+* D} (hU : IsUniversalDivisionRingOfFractions φ) (ψ : R →+* E)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (hE : IsUnit (A.map ψ)) :
    IsUnit (A.map φ) := by
  rw [isUnit_iff_divRingRank_eq] at hE ⊢
  have hge := divRingRank_le_of_universal hU ψ A
  have hle := divRingRank_le_card_cols (A.map φ)
  omega

end JaikinZapirain2403
