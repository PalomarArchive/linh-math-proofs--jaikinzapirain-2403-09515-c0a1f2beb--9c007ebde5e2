module

public import BaseChangeAux
public import Mathlib.Data.Matrix.Block

/-!
# CohnUniqueness: inner rank, full matrices, and Cohn's specialization lemma

Inner rank of matrices over a ring, full matrices, block-matrix helpers, and Cohn's uniqueness /
partial specialization lemma (Schur complement formula). These are used to show that a division
`R`-ring satisfying Property (P1) maps compatibly into any division `R`-ring in which every full
matrix becomes invertible (the universal embedding `𝒟 ↪ K((F, ≺))`).
-/

@[expose] public section

namespace JaikinZapirain2403

open scoped Matrix

/-! ### Part 1: Inner Rank, Full Matrices, and Block Matrix Helpers -/

section BlockHelpers

variable {R : Type*} [Ring R]

/-- A matrix `A : Matrix (Fin r) (Fin n) R` has a factorization of inner dimension `s`. -/
def HasInnerFact {r n : ℕ} (A : Matrix (Fin r) (Fin n) R) (s : ℕ) : Prop :=
  ∃ (B : Matrix (Fin r) (Fin s) R) (C : Matrix (Fin s) (Fin n) R), A = B * C

/-- A square `n × n` matrix over `R` is *full* if it does not factor through any `s < n`. -/
def IsFull {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ s < n, ¬ HasInnerFact A s

/-- The inner rank `ρ_R(A)` of a matrix `A : Matrix (Fin r) (Fin n) R`: the smallest `s` such
that `A = B * C` for `B : Matrix (Fin r) (Fin s) R` and `C : Matrix (Fin s) (Fin n) R`. -/
noncomputable def innerRank {r n : ℕ} (A : Matrix (Fin r) (Fin n) R) : ℕ :=
  open Classical in
  Nat.find (⟨n, A, 1, (Matrix.mul_one A).symm⟩ : ∃ s, HasInnerFact A s)

lemma hasInnerFact_innerRank {r n : ℕ} (A : Matrix (Fin r) (Fin n) R) :
    HasInnerFact A (innerRank A) := by
  classical
  exact Nat.find_spec (⟨n, A, 1, (Matrix.mul_one A).symm⟩ : ∃ s, HasInnerFact A s)

lemma innerRank_le_of_hasInnerFact {r n s : ℕ} {A : Matrix (Fin r) (Fin n) R}
    (h : HasInnerFact A s) : innerRank A ≤ s := by
  classical
  exact Nat.find_min' (⟨n, A, 1, (Matrix.mul_one A).symm⟩ : ∃ s, HasInnerFact A s) h

lemma innerRank_le_rows {r n : ℕ} (A : Matrix (Fin r) (Fin n) R) : innerRank A ≤ r :=
  innerRank_le_of_hasInnerFact ⟨1, A, (Matrix.one_mul A).symm⟩

lemma innerRank_le_cols {r n : ℕ} (A : Matrix (Fin r) (Fin n) R) : innerRank A ≤ n :=
  innerRank_le_of_hasInnerFact ⟨A, 1, (Matrix.mul_one A).symm⟩

lemma innerRank_mul_le_left {r m n : ℕ} (A : Matrix (Fin r) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) : innerRank (A * B) ≤ innerRank A := by
  rcases hasInnerFact_innerRank A with ⟨P, Q, hPQ⟩
  exact innerRank_le_of_hasInnerFact ⟨P, Q * B, by rw [← Matrix.mul_assoc, ← hPQ]⟩

lemma innerRank_mul_le_right {r m n : ℕ} (A : Matrix (Fin r) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) : innerRank (A * B) ≤ innerRank B := by
  rcases hasInnerFact_innerRank B with ⟨P, Q, hPQ⟩
  exact innerRank_le_of_hasInnerFact ⟨A * P, Q, by rw [Matrix.mul_assoc, ← hPQ]⟩

lemma isFull_iff_innerRank_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    IsFull A ↔ innerRank A = n := by
  constructor
  · intro h
    have hle := innerRank_le_cols A
    by_contra hne
    exact h (innerRank A) (lt_of_le_of_ne hle hne) (hasInnerFact_innerRank A)
  · intro h s hs hfact
    have := innerRank_le_of_hasInnerFact hfact
    omega

lemma divRingRank_le_innerRank {E : Type*} [DivisionRing E] (ψ : R →+* E)
    {r n : ℕ} (A : Matrix (Fin r) (Fin n) R) :
    divRingRank (A.map ψ) ≤ innerRank A := by
  rcases hasInnerFact_innerRank A with ⟨B, C, hBC⟩
  have hmap : A.map ψ = B.map ψ * C.map ψ := by rw [← Matrix.map_mul, ← hBC]
  calc divRingRank (A.map ψ) = divRingRank (B.map ψ * C.map ψ) := by rw [hmap]
    _ ≤ divRingRank (B.map ψ) := divRingRank_mul_le_left (B.map ψ) (C.map ψ)
    _ ≤ innerRank A := by simpa only [Fintype.card_fin] using divRingRank_le_card_cols (B.map ψ)

lemma isFull_of_isUnit_map {E : Type*} [DivisionRing E] (ψ : R →+* E)
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hU : IsUnit (A.map ψ)) : IsFull A := by
  rw [isFull_iff_innerRank_eq]
  have h1 : divRingRank (A.map ψ) = n := by
    simpa using (isUnit_iff_divRingRank_eq (A.map ψ)).mp hU
  have h2 := divRingRank_le_innerRank ψ A
  have h3 := innerRank_le_cols A
  omega

lemma isFull_reindex {m n : ℕ} (e₁ : Fin m ≃ Fin n) (e₂ : Fin m ≃ Fin n)
    (A : Matrix (Fin m) (Fin m) R) :
    IsFull (A.submatrix e₁.symm e₂.symm) ↔ IsFull A := by
  have hmn : m = n := by simpa using Fintype.card_congr e₁
  subst hmn
  constructor
  · intro h s hs ⟨B, C, hBC⟩
    apply h s hs
    refine ⟨B.submatrix e₁.symm id, C.submatrix id e₂.symm, ?_⟩
    ext i j
    simp [Matrix.submatrix_apply, Matrix.mul_apply, hBC]
  · intro h s hs ⟨B, C, hBC⟩
    apply h s hs
    refine ⟨B.submatrix e₁ id, C.submatrix id e₂, ?_⟩
    ext i j
    have hij := congrArg (fun M => M (e₁ i) (e₂ j)) hBC
    simpa [Matrix.submatrix_apply, Matrix.mul_apply] using hij

lemma isFull_mul_left_unit {n : ℕ} {P A : Matrix (Fin n) (Fin n) R} (hP : IsUnit P) :
    IsFull (P * A) ↔ IsFull A := by
  rcases hP with ⟨u, rfl⟩
  constructor
  · intro h s hs ⟨B, C, hBC⟩
    exact h s hs ⟨u.1 * B, C, by rw [hBC, Matrix.mul_assoc]⟩
  · intro h s hs ⟨B, C, hBC⟩
    refine h s hs ⟨u.inv * B, C, ?_⟩
    have h1 : (u.inv : Matrix (Fin n) (Fin n) R) * ((u : Matrix (Fin n) (Fin n) R) * A) = A := by
      rw [← Matrix.mul_assoc, u.inv_val, Matrix.one_mul]
    rw [← h1, hBC, Matrix.mul_assoc]

lemma isFull_mul_right_unit {n : ℕ} {A Q : Matrix (Fin n) (Fin n) R} (hQ : IsUnit Q) :
    IsFull (A * Q) ↔ IsFull A := by
  rcases hQ with ⟨u, rfl⟩
  constructor
  · intro h s hs ⟨B, C, hBC⟩
    exact h s hs ⟨B, C * u.1, by rw [hBC, Matrix.mul_assoc]⟩
  · intro h s hs ⟨B, C, hBC⟩
    refine h s hs ⟨B, C * u.inv, ?_⟩
    have h1 : (A * (u : Matrix (Fin n) (Fin n) R)) * (u.inv : Matrix (Fin n) (Fin n) R) = A := by
      rw [Matrix.mul_assoc, u.val_inv, Matrix.mul_one]
    rw [← h1, hBC, Matrix.mul_assoc]

/-- Reindex a block matrix `Matrix.fromBlocks` to `Matrix (Fin (m + n)) (Fin (m + n)) R`. -/
def fromBlocksFin {m n : ℕ} (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin m) (Fin n) R)
    (C : Matrix (Fin n) (Fin m) R) (D : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  (Matrix.fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

lemma fromBlocksFin_mul {m n : ℕ}
    (A₁ : Matrix (Fin m) (Fin m) R) (B₁ : Matrix (Fin m) (Fin n) R)
    (C₁ : Matrix (Fin n) (Fin m) R) (D₁ : Matrix (Fin n) (Fin n) R)
    (A₂ : Matrix (Fin m) (Fin m) R) (B₂ : Matrix (Fin m) (Fin n) R)
    (C₂ : Matrix (Fin n) (Fin m) R) (D₂ : Matrix (Fin n) (Fin n) R) :
    fromBlocksFin A₁ B₁ C₁ D₁ * fromBlocksFin A₂ B₂ C₂ D₂ =
      fromBlocksFin (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext i j
  simp only [fromBlocksFin, Matrix.mul_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp finSumFinEquiv]
  have h := congrArg (fun M => M (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
    (Matrix.fromBlocks_multiply A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂)
  simpa [Matrix.mul_apply] using h

lemma fromBlocksFin_add {m n : ℕ}
    (A₁ : Matrix (Fin m) (Fin m) R) (B₁ : Matrix (Fin m) (Fin n) R)
    (C₁ : Matrix (Fin n) (Fin m) R) (D₁ : Matrix (Fin n) (Fin n) R)
    (A₂ : Matrix (Fin m) (Fin m) R) (B₂ : Matrix (Fin m) (Fin n) R)
    (C₂ : Matrix (Fin n) (Fin m) R) (D₂ : Matrix (Fin n) (Fin n) R) :
    fromBlocksFin A₁ B₁ C₁ D₁ + fromBlocksFin A₂ B₂ C₂ D₂ =
      fromBlocksFin (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext i j
  simp only [fromBlocksFin, Matrix.add_apply, Matrix.submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl

lemma fromBlocksFin_zero {m n : ℕ} :
    fromBlocksFin (0 : Matrix (Fin m) (Fin m) R) 0 0 (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  ext i j
  simp only [fromBlocksFin, Matrix.submatrix_apply, Matrix.zero_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl

lemma fromBlocksFin_one {m n : ℕ} :
    fromBlocksFin (1 : Matrix (Fin m) (Fin m) R) 0 0 (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  simp only [fromBlocksFin, Matrix.submatrix_apply, Matrix.fromBlocks_one, Matrix.one_apply]
  simp [finSumFinEquiv.symm.injective.eq_iff]

lemma fromBlocksFin_map {E : Type*} [Ring E] (ψ : R →+* E) {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin m) (Fin n) R)
    (C : Matrix (Fin n) (Fin m) R) (D : Matrix (Fin n) (Fin n) R) :
    (fromBlocksFin A B C D).map ψ =
      fromBlocksFin (A.map ψ) (B.map ψ) (C.map ψ) (D.map ψ) := by
  ext i j
  simp only [fromBlocksFin, Matrix.map_apply, Matrix.submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl

lemma isUnit_fromBlocksFin_upper {m n : ℕ} (B : Matrix (Fin m) (Fin n) R) :
    IsUnit (fromBlocksFin (1 : Matrix (Fin m) (Fin m) R) B 0 (1 : Matrix (Fin n) (Fin n) R)) := by
  refine ⟨⟨fromBlocksFin 1 B 0 1, fromBlocksFin 1 (-B) 0 1, ?_, ?_⟩, rfl⟩
  · rw [fromBlocksFin_mul]; simp [fromBlocksFin_one]
  · rw [fromBlocksFin_mul]; simp [fromBlocksFin_one]

lemma isUnit_fromBlocksFin_lower {m n : ℕ} (C : Matrix (Fin n) (Fin m) R) :
    IsUnit (fromBlocksFin (1 : Matrix (Fin m) (Fin m) R) 0 C (1 : Matrix (Fin n) (Fin n) R)) := by
  refine ⟨⟨fromBlocksFin 1 0 C 1, fromBlocksFin 1 0 (-C) 1, ?_, ?_⟩, rfl⟩
  · rw [fromBlocksFin_mul]; simp [fromBlocksFin_one]
  · rw [fromBlocksFin_mul]; simp [fromBlocksFin_one]

lemma isUnit_fromBlocksFin_diag {m n : ℕ} {A : Matrix (Fin m) (Fin m) R}
    {D : Matrix (Fin n) (Fin n) R} (hA : IsUnit A) (hD : IsUnit D) :
    IsUnit (fromBlocksFin A 0 0 D) := by
  rcases hA with ⟨uA, rfl⟩
  rcases hD with ⟨uD, rfl⟩
  refine ⟨⟨fromBlocksFin uA.1 0 0 uD.1, fromBlocksFin uA.inv 0 0 uD.inv, ?_, ?_⟩, rfl⟩
  · rw [fromBlocksFin_mul]; simp [fromBlocksFin_one]
  · rw [fromBlocksFin_mul]; simp [fromBlocksFin_one]

end BlockHelpers

/-! ### Part 4: Cohn's Uniqueness & Partial Specialization Lemma (Schur Complement Formula) -/

section CohnUniqueness

/-- Schur complement criterion over any division ring `E`: if `A ∈ GL_n(E)`, then the augmented
matrix `[[A, b], [c, 0]]` is invertible iff `c * A⁻¹ * b ≠ 0`. -/
lemma isUnit_augMat_iff_ne_zero {E : Type*} [DivisionRing E] {n : ℕ}
    (c : Matrix (Fin 1) (Fin n) E) (A : Matrix (Fin n) (Fin n) E) (b : Matrix (Fin n) (Fin 1) E)
    (uA : (Matrix (Fin n) (Fin n) E)ˣ) (huA : (uA : Matrix (Fin n) (Fin n) E) = A) :
    IsUnit (fromBlocksFin A b c 0) ↔ (c * uA.inv * b) 0 0 ≠ 0 := by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) E := fromBlocksFin 1 0 (-(c * uA.inv)) 1
  have hL : IsUnit L := isUnit_fromBlocksFin_lower (-(c * uA.inv))
  have hmul : L * fromBlocksFin A b c 0 = fromBlocksFin A b 0 (-(c * uA.inv * b)) := by
    dsimp only [L]
    rw [fromBlocksFin_mul]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.neg_mul, Matrix.mul_assoc, ← huA, Units.inv_val, Matrix.mul_one, neg_add_cancel]
  have hiff : IsUnit (fromBlocksFin A b c 0) ↔ IsUnit (fromBlocksFin A b 0 (-(c * uA.inv * b))) := by
    rw [← hmul]
    exact ⟨fun h => hL.mul h, fun h => by
      rcases hL with ⟨uL, huL⟩
      have : fromBlocksFin A b c 0 = uL.inv * (uL * fromBlocksFin A b c 0) := by
        rw [← Matrix.mul_assoc, Units.inv_val, Matrix.one_mul]
      rw [this, huL]; exact uL⁻¹.isUnit.mul h⟩
  rw [hiff]
  let x : E := (c * uA.inv * b) 0 0
  constructor
  · intro hU hx0
    have hblk0 : -(c * uA.inv * b) = 0 := by
      ext i j; fin_cases i; fin_cases j; change -((c * uA.inv * b) 0 0) = 0; rw [hx0, neg_zero]
    rw [hblk0] at hU
    -- If `fromBlocksFin A b 0 0` is a unit, its last row is `0` -> contradiction!
    rcases (isUnit_iff_exists_eq_mul_one _).mp hU with ⟨Q, hQ⟩
    have h01 := congrArg (fun M => M (finSumFinEquiv (Sum.inr 0)) (finSumFinEquiv (Sum.inr 0))) hQ
    simp only [fromBlocksFin, Matrix.mul_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.one_apply_eq] at h01
    have hzero : ∑ k : Fin (n + 1),
        (Matrix.fromBlocks A b (0 : Matrix (Fin 1) (Fin n) E) 0) (Sum.inr 0) (finSumFinEquiv.symm k) *
          Q k (finSumFinEquiv (Sum.inr 0)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      cases finSumFinEquiv.symm k <;> simp
    rw [hzero] at h01
    exact zero_ne_one h01
  · intro hne
    let xinv : Matrix (Fin 1) (Fin 1) E := Matrix.of fun _ _ => (-x)⁻¹
    refine ⟨⟨fromBlocksFin A b 0 (-(c * uA.inv * b)),
      fromBlocksFin uA.inv (-uA.inv * b * xinv) 0 xinv, ?_, ?_⟩, rfl⟩
    · rw [fromBlocksFin_mul]
      have hxx : -(c * uA.inv * b) * xinv = 1 := by
        ext i j; fin_cases i; fin_cases j
        simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.of_apply, Matrix.one_apply_eq,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, xinv]
        exact mul_inv_cancel₀ (neg_ne_zero.mpr hne)
      have h12 : A * (-uA.inv * b * xinv) + b * xinv = 0 := by
        rw [← huA, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc uA.val uA.inv, Units.val_inv, Matrix.one_mul, neg_add_cancel]
      rw [h12, hxx, ← huA, Units.val_inv]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      exact fromBlocksFin_one
    · rw [fromBlocksFin_mul]
      have hxx : xinv * -(c * uA.inv * b) = 1 := by
        ext i j; fin_cases i; fin_cases j
        simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.of_apply, Matrix.one_apply_eq,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, xinv]
        exact inv_mul_cancel₀ (neg_ne_zero.mpr hne)
      have h12 : uA.inv * b + (-uA.inv * b * xinv) * -(c * uA.inv * b) = 0 := by
        rw [Matrix.mul_assoc (-uA.inv * b) xinv, hxx, Matrix.mul_one,
          Matrix.neg_mul, add_neg_cancel]
      rw [h12, hxx, ← huA, Units.inv_val]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      exact fromBlocksFin_one

/-- Helper: representation of an element `d ∈ D` as `c * A⁻¹ * b` over `R` whose denominator
`A` is invertible in both `D` and `E`. -/
def HasRationalRep {R D E : Type*} [Ring R] [DivisionRing D] [DivisionRing E]
    (φ : R →+* D) (ψ : R →+* E) (d : D) : Prop :=
  ∃ (n : ℕ) (c : Matrix (Fin 1) (Fin n) R) (A : Matrix (Fin n) (Fin n) R)
    (b : Matrix (Fin n) (Fin 1) R) (uD : (Matrix (Fin n) (Fin n) D)ˣ),
    (uD : Matrix (Fin n) (Fin n) D) = A.map φ ∧
    IsUnit (A.map ψ) ∧
    d = ((c.map φ) * uD.inv * (b.map φ)) 0 0

/-- Helper: quadratic form `c * diag(A₁⁻¹, A₂⁻¹) * b` splits as sum. -/
private lemma blockDiag_quad {E : Type*} [Ring E] {n₁ n₂ : ℕ}
    (c₁ : Matrix (Fin 1) (Fin n₁) E) (c₂ : Matrix (Fin 1) (Fin n₂) E)
    (M₁ : Matrix (Fin n₁) (Fin n₁) E) (M₂ : Matrix (Fin n₂) (Fin n₂) E)
    (b₁ : Matrix (Fin n₁) (Fin 1) E) (b₂ : Matrix (Fin n₂) (Fin 1) E) :
    ((Matrix.of fun i j => match finSumFinEquiv.symm j with | Sum.inl j₁ => c₁ i j₁ | Sum.inr j₂ => c₂ i j₂) *
      fromBlocksFin M₁ 0 0 M₂ *
      (Matrix.of fun i j => match finSumFinEquiv.symm i with | Sum.inl i₁ => b₁ i₁ j | Sum.inr i₂ => b₂ i₂ j)) 0 0 =
    (c₁ * M₁ * b₁) 0 0 + (c₂ * M₂ * b₂) 0 0 := by
  simp only [Matrix.mul_apply, fromBlocksFin, Matrix.submatrix_apply, Matrix.of_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j₁ _ => ?_
    simp only [Equiv.symm_apply_apply]
    congr 1; rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  · refine Finset.sum_congr rfl fun j₂ _ => ?_
    simp only [Equiv.symm_apply_apply]
    congr 1; rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]

/-- Helper: quadratic form `c * [[M₁, M₁ b₁ c₂ M₂], [0, M₂]] * b` equals `(c₁ M₁ b₁) * (c₂ M₂ b₂)`. -/
private lemma blockUpper_quad {E : Type*} [Ring E] {n₁ n₂ : ℕ}
    (c₁ : Matrix (Fin 1) (Fin n₁) E) (c₂ : Matrix (Fin 1) (Fin n₂) E)
    (M₁ : Matrix (Fin n₁) (Fin n₁) E) (M₂ : Matrix (Fin n₂) (Fin n₂) E)
    (b₁ : Matrix (Fin n₁) (Fin 1) E) (b₂ : Matrix (Fin n₂) (Fin 1) E) :
    ((Matrix.of fun (i : Fin 1) (j : Fin (n₁ + n₂)) =>
        match finSumFinEquiv.symm j with | Sum.inl j₁ => c₁ i j₁ | Sum.inr _ => 0) *
      fromBlocksFin M₁ (M₁ * (b₁ * c₂) * M₂) 0 M₂ *
      (Matrix.of fun (i : Fin (n₁ + n₂)) (j : Fin 1) =>
        match finSumFinEquiv.symm i with | Sum.inl _ => 0 | Sum.inr i₂ => b₂ i₂ j)) 0 0 =
    (c₁ * M₁ * b₁) 0 0 * (c₂ * M₂ * b₂) 0 0 := by
  let cM : Matrix (Fin 1) (Fin (n₁ + n₂)) E :=
    Matrix.of fun i j => match finSumFinEquiv.symm j with | Sum.inl j₁ => c₁ i j₁ | Sum.inr _ => 0
  let bM : Matrix (Fin (n₁ + n₂)) (Fin 1) E :=
    Matrix.of fun i j => match finSumFinEquiv.symm i with | Sum.inl _ => 0 | Sum.inr i₂ => b₂ i₂ j
  change (cM * fromBlocksFin M₁ (M₁ * (b₁ * c₂) * M₂) 0 M₂ * bM) 0 0 = _
  calc (cM * fromBlocksFin M₁ (M₁ * (b₁ * c₂) * M₂) 0 M₂ * bM) 0 0
      = ∑ w : Fin n₂,
          (cM * fromBlocksFin M₁ (M₁ * (b₁ * c₂) * M₂) 0 M₂) 0 (finSumFinEquiv (Sum.inr w)) * b₂ w 0 := by
        rw [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        simp [bM]
    _ = ∑ w : Fin n₂, ((c₁ * M₁ * b₁) 0 0 * (c₂ * M₂) 0 w) * b₂ w 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        congr 1
        rw [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        simp only [cM, fromBlocksFin, Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply,
          zero_mul, Finset.sum_const_zero, add_zero, Matrix.fromBlocks_apply₁₂]
        change (c₁ * (M₁ * (b₁ * c₂) * M₂)) 0 w = _
        rw [show c₁ * (M₁ * (b₁ * c₂) * M₂) = (c₁ * M₁ * b₁) * (c₂ * M₂) by simp only [Matrix.mul_assoc]]
        simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    _ = (c₁ * M₁ * b₁) 0 0 * (c₂ * M₂ * b₂) 0 0 := by
        simp_rw [mul_assoc, ← Finset.mul_sum]; rfl

/-- Helper: unit for upper-triangular block matrix `[[u₁, -(b₁ c₂)], [0, u₂]]`. -/
private noncomputable def unitFromBlocksUpper {E : Type*} [Ring E] {n₁ n₂ : ℕ}
    (u₁ : (Matrix (Fin n₁) (Fin n₁) E)ˣ) (u₂ : (Matrix (Fin n₂) (Fin n₂) E)ˣ)
    (b₁ : Matrix (Fin n₁) (Fin 1) E) (c₂ : Matrix (Fin 1) (Fin n₂) E) :
    (Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) E)ˣ where
  val := fromBlocksFin u₁.1 (-(b₁ * c₂)) 0 u₂.1
  inv := fromBlocksFin u₁.inv (u₁.inv * (b₁ * c₂) * u₂.inv) 0 u₂.inv
  val_inv := by
    rw [fromBlocksFin_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Units.val_inv,
      Matrix.neg_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc u₁.val u₁.inv, Units.val_inv, Matrix.one_mul, add_neg_cancel,
      fromBlocksFin_one]
  inv_val := by
    rw [fromBlocksFin_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Units.inv_val,
      Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_one, neg_add_cancel, neg_zero, fromBlocksFin_one]

/-- Helper: unit for diagonal block matrix `[[u₁, 0], [0, u₂]]`. -/
private noncomputable def unitFromBlocksDiag {E : Type*} [Ring E] {n₁ n₂ : ℕ}
    (u₁ : (Matrix (Fin n₁) (Fin n₁) E)ˣ) (u₂ : (Matrix (Fin n₂) (Fin n₂) E)ˣ) :
    (Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) E)ˣ where
  val := fromBlocksFin u₁.1 0 0 u₂.1
  inv := fromBlocksFin u₁.inv 0 0 u₂.inv
  val_inv := by rw [fromBlocksFin_mul]; simp [fromBlocksFin_one]
  inv_val := by rw [fromBlocksFin_mul]; simp [fromBlocksFin_one]

/-- **Cohn's Partial Homomorphism / Specialization Lemma:**
Suppose `φ : R →+* D` and `ψ : R →+* E` are homomorphisms into division rings such that
every square matrix over `R` invertible over `E` is also invertible over `D`
(e.g., `φ` is universal, `isUnit_mapMatrix_of_universal`).
Let `S ⊆ D` be the set of elements `d ∈ D` having a rational representation `c A⁻¹ b` with
`A` invertible in `E`. Then:
1. `S` is a subring of `D` containing `φ.range`, and
2. there is a ring homomorphism `θ : S →+* E` sending `φ(r) ↦ ψ(r)` and
   `(c.map φ * A⁻¹ * b.map φ) 0 0 ↦ (c.map ψ * (A.map ψ)⁻¹ * b.map ψ) 0 0`.
In particular, if `S = ⊤` (for example, when `∀ A, IsUnit (A.map φ) ↔ IsUnit (A.map ψ)` and
`φ` is epic), this yields a ring homomorphism `D →+* E` extending `ψ`! -/
theorem exists_subring_hom_of_isUnit_imp {R D E : Type*} [Ring R] [DivisionRing D] [DivisionRing E]
    (φ : R →+* D) (ψ : R →+* E)
    (himp : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) R), IsUnit (A.map ψ) → IsUnit (A.map φ)) :
    ∃ (S : Subring D) (θ : S →+* E),
      (∀ d : D, d ∈ S ↔ HasRationalRep φ ψ d) ∧
      (∀ r : R, ∃ hr : φ r ∈ S, θ ⟨φ r, hr⟩ = ψ r) ∧
      (∀ {n : ℕ} (c : Matrix (Fin 1) (Fin n) R) (A : Matrix (Fin n) (Fin n) R)
        (b : Matrix (Fin n) (Fin 1) R) (uD : (Matrix (Fin n) (Fin n) D)ˣ)
        (uE : (Matrix (Fin n) (Fin n) E)ˣ),
        (uD : Matrix (Fin n) (Fin n) D) = A.map φ →
        (uE : Matrix (Fin n) (Fin n) E) = A.map ψ →
        ∃ hmem : ((c.map φ) * uD.inv * (b.map φ)) 0 0 ∈ S,
          θ ⟨((c.map φ) * uD.inv * (b.map φ)) 0 0, hmem⟩ = ((c.map ψ) * uE.inv * (b.map ψ)) 0 0) := by
  classical
  -- Step 1: well-definedness of `evalE`: if `c * A⁻¹ * b = 0` in `D` and `A` is invertible in `E`,
  -- then `c * A⁻¹ * b = 0` in `E`!
  have hzero_imp : ∀ {n : ℕ} (c : Matrix (Fin 1) (Fin n) R) (A : Matrix (Fin n) (Fin n) R)
      (b : Matrix (Fin n) (Fin 1) R)
      (uD : (Matrix (Fin n) (Fin n) D)ˣ) (uE : (Matrix (Fin n) (Fin n) E)ˣ),
      (uD : Matrix (Fin n) (Fin n) D) = A.map φ →
      (uE : Matrix (Fin n) (Fin n) E) = A.map ψ →
      ((c.map φ) * uD.inv * (b.map φ)) 0 0 = 0 →
      ((c.map ψ) * uE.inv * (b.map ψ)) 0 0 = 0 := by
    intro n c A b uD uE huD huE hD0
    by_contra hEne
    have hU_E : IsUnit ((fromBlocksFin A b c 0).map ψ) := by
      rw [fromBlocksFin_map, Matrix.map_zero ψ (map_zero ψ)]
      exact (isUnit_augMat_iff_ne_zero (c.map ψ) (A.map ψ) (b.map ψ) uE huE).mpr hEne
    have hU_D : IsUnit ((fromBlocksFin A b c 0).map φ) := himp _ hU_E
    rw [fromBlocksFin_map, Matrix.map_zero φ (map_zero φ)] at hU_D
    exact (isUnit_augMat_iff_ne_zero (c.map φ) (A.map φ) (b.map φ) uD huD).mp hU_D hD0
  -- Step 2: block-matrix closure of `HasRationalRep` under `0, 1, +, -, *`
  have hrep_ofR : ∀ r : R, HasRationalRep φ ψ (φ r) := by
    intro r
    refine ⟨1, 1, 1, Matrix.of fun _ _ => r, 1,
      by ext i j; fin_cases i; fin_cases j; simp,
      by rw [show (1 : Matrix (Fin 1) (Fin 1) R).map ψ = 1 by ext i j; fin_cases i; fin_cases j; simp]; exact isUnit_one, ?_⟩
    simp [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero]
  have hrep_neg : ∀ {d : D}, HasRationalRep φ ψ d → HasRationalRep φ ψ (-d) := by
    rintro d ⟨n, c, A, b, uD, huD, hAE, rfl⟩
    refine ⟨n, -c, A, b, uD, huD, hAE, ?_⟩
    simp [Matrix.map_neg]
  have hrep_add : ∀ {d₁ d₂ : D}, HasRationalRep φ ψ d₁ → HasRationalRep φ ψ d₂ →
      HasRationalRep φ ψ (d₁ + d₂) := by
    rintro d₁ d₂ ⟨n₁, c₁, A₁, b₁, uD₁, huD₁, hAE₁, rfl⟩ ⟨n₂, c₂, A₂, b₂, uD₂, huD₂, hAE₂, rfl⟩
    let c : Matrix (Fin 1) (Fin (n₁ + n₂)) R :=
      Matrix.of fun i j => match finSumFinEquiv.symm j with | Sum.inl j₁ => c₁ i j₁ | Sum.inr j₂ => c₂ i j₂
    let A : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R := fromBlocksFin A₁ 0 0 A₂
    let b : Matrix (Fin (n₁ + n₂)) (Fin 1) R :=
      Matrix.of fun i j => match finSumFinEquiv.symm i with | Sum.inl i₁ => b₁ i₁ j | Sum.inr i₂ => b₂ i₂ j
    let uD := unitFromBlocksDiag uD₁ uD₂
    have huD : (uD : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) D) = A.map φ := by
      simp [uD, unitFromBlocksDiag, A, fromBlocksFin_map, huD₁, huD₂]
    have hAE : IsUnit (A.map ψ) := by
      rw [show A.map ψ = fromBlocksFin (A₁.map ψ) 0 0 (A₂.map ψ) by simp [A, fromBlocksFin_map]]
      exact isUnit_fromBlocksFin_diag hAE₁ hAE₂
    refine ⟨n₁ + n₂, c, A, b, uD, huD, hAE, ?_⟩
    have hc : c.map φ = Matrix.of fun i j =>
        match finSumFinEquiv.symm j with | Sum.inl j₁ => (c₁.map φ) i j₁ | Sum.inr j₂ => (c₂.map φ) i j₂ := by
      ext i j; simp only [c, Matrix.map_apply, Matrix.of_apply]; cases finSumFinEquiv.symm j <;> rfl
    have hb : b.map φ = Matrix.of fun i j =>
        match finSumFinEquiv.symm i with | Sum.inl i₁ => (b₁.map φ) i₁ j | Sum.inr i₂ => (b₂.map φ) i₂ j := by
      ext i j; simp only [b, Matrix.map_apply, Matrix.of_apply]; cases finSumFinEquiv.symm i <;> rfl
    rw [hc, hb]; exact (blockDiag_quad (c₁.map φ) (c₂.map φ) uD₁.inv uD₂.inv (b₁.map φ) (b₂.map φ)).symm
  have hrep_mul : ∀ {d₁ d₂ : D}, HasRationalRep φ ψ d₁ → HasRationalRep φ ψ d₂ →
      HasRationalRep φ ψ (d₁ * d₂) := by
    rintro d₁ d₂ ⟨n₁, c₁, A₁, b₁, uD₁, huD₁, hAE₁, rfl⟩ ⟨n₂, c₂, A₂, b₂, uD₂, huD₂, hAE₂, rfl⟩
    let c : Matrix (Fin 1) (Fin (n₁ + n₂)) R :=
      Matrix.of fun i j => match finSumFinEquiv.symm j with | Sum.inl j₁ => c₁ i j₁ | Sum.inr _ => 0
    let A : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R := fromBlocksFin A₁ (-(b₁ * c₂)) 0 A₂
    let b : Matrix (Fin (n₁ + n₂)) (Fin 1) R :=
      Matrix.of fun i j => match finSumFinEquiv.symm i with | Sum.inl _ => 0 | Sum.inr i₂ => b₂ i₂ j
    let uD := unitFromBlocksUpper uD₁ uD₂ (b₁.map φ) (c₂.map φ)
    have huD : (uD : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) D) = A.map φ := by
      simp [uD, unitFromBlocksUpper, A, fromBlocksFin_map, huD₁, huD₂, Matrix.map_neg, Matrix.map_mul]
    have hAE : IsUnit (A.map ψ) := by
      rcases hAE₁ with ⟨uE₁, huE₁⟩; rcases hAE₂ with ⟨uE₂, huE₂⟩
      refine ⟨unitFromBlocksUpper uE₁ uE₂ (b₁.map ψ) (c₂.map ψ), ?_⟩
      simp [unitFromBlocksUpper, A, fromBlocksFin_map, huE₁, huE₂, Matrix.map_neg, Matrix.map_mul]
    refine ⟨n₁ + n₂, c, A, b, uD, huD, hAE, ?_⟩
    have hc : c.map φ = Matrix.of fun i j =>
        match finSumFinEquiv.symm j with | Sum.inl j₁ => (c₁.map φ) i j₁ | Sum.inr _ => 0 := by
      ext i j; simp only [c, Matrix.map_apply, Matrix.of_apply]; cases finSumFinEquiv.symm j <;> simp
    have hb : b.map φ = Matrix.of fun i j =>
        match finSumFinEquiv.symm i with | Sum.inl _ => 0 | Sum.inr i₂ => (b₂.map φ) i₂ j := by
      ext i j; simp only [b, Matrix.map_apply, Matrix.of_apply]; cases finSumFinEquiv.symm i <;> simp
    rw [hc, hb]; exact (blockUpper_quad (c₁.map φ) (c₂.map φ) uD₁.inv uD₂.inv (b₁.map φ) (b₂.map φ)).symm
  let S : Subring D :=
    { carrier := { d | HasRationalRep φ ψ d }
      mul_mem' := fun ha hb => hrep_mul ha hb
      one_mem' := by simpa using hrep_ofR 1
      add_mem' := fun ha hb => hrep_add ha hb
      zero_mem' := by simpa using hrep_ofR 0
      neg_mem' := fun ha => hrep_neg ha }
  -- Step 3: define `θ : S →+* E` via `Classical.choose` and verify independence of representation!
  have heval_eq : ∀ {n₁ n₂ : ℕ}
      (c₁ : Matrix (Fin 1) (Fin n₁) R) (A₁ : Matrix (Fin n₁) (Fin n₁) R) (b₁ : Matrix (Fin n₁) (Fin 1) R)
      (uD₁ : (Matrix (Fin n₁) (Fin n₁) D)ˣ) (uE₁ : (Matrix (Fin n₁) (Fin n₁) E)ˣ)
      (c₂ : Matrix (Fin 1) (Fin n₂) R) (A₂ : Matrix (Fin n₂) (Fin n₂) R) (b₂ : Matrix (Fin n₂) (Fin 1) R)
      (uD₂ : (Matrix (Fin n₂) (Fin n₂) D)ˣ) (uE₂ : (Matrix (Fin n₂) (Fin n₂) E)ˣ),
      (uD₁ : Matrix _ _ D) = A₁.map φ → (uE₁ : Matrix _ _ E) = A₁.map ψ →
      (uD₂ : Matrix _ _ D) = A₂.map φ → (uE₂ : Matrix _ _ E) = A₂.map ψ →
      ((c₁.map φ) * uD₁.inv * (b₁.map φ)) 0 0 = ((c₂.map φ) * uD₂.inv * (b₂.map φ)) 0 0 →
      ((c₁.map ψ) * uE₁.inv * (b₁.map ψ)) 0 0 = ((c₂.map ψ) * uE₂.inv * (b₂.map ψ)) 0 0 := by
    intro n₁ n₂ c₁ A₁ b₁ uD₁ uE₁ c₂ A₂ b₂ uD₂ uE₂ huD₁ huE₁ huD₂ huE₂ hEqD
    let c : Matrix (Fin 1) (Fin (n₁ + n₂)) R :=
      Matrix.of fun i j => match finSumFinEquiv.symm j with | Sum.inl j₁ => c₁ i j₁ | Sum.inr j₂ => -c₂ i j₂
    let A : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R := fromBlocksFin A₁ 0 0 A₂
    let b : Matrix (Fin (n₁ + n₂)) (Fin 1) R :=
      Matrix.of fun i j => match finSumFinEquiv.symm i with | Sum.inl i₁ => b₁ i₁ j | Sum.inr i₂ => b₂ i₂ j
    let uD := unitFromBlocksDiag uD₁ uD₂
    let uE := unitFromBlocksDiag uE₁ uE₂
    have hD_diff : ((c.map φ) * uD.inv * (b.map φ)) 0 0 =
        ((c₁.map φ) * uD₁.inv * (b₁.map φ)) 0 0 - ((c₂.map φ) * uD₂.inv * (b₂.map φ)) 0 0 := by
      have hc : c.map φ = Matrix.of fun i j =>
          match finSumFinEquiv.symm j with | Sum.inl j₁ => (c₁.map φ) i j₁ | Sum.inr j₂ => (-(c₂.map φ)) i j₂ := by
        ext i j; simp only [c, Matrix.map_apply, Matrix.of_apply]; cases finSumFinEquiv.symm j <;> simp
      have hb : b.map φ = Matrix.of fun i j =>
          match finSumFinEquiv.symm i with | Sum.inl i₁ => (b₁.map φ) i₁ j | Sum.inr i₂ => (b₂.map φ) i₂ j := by
        ext i j; simp only [b, Matrix.map_apply, Matrix.of_apply]; cases finSumFinEquiv.symm i <;> rfl
      rw [hc, hb]
      dsimp only [uD, unitFromBlocksDiag]
      rw [blockDiag_quad (c₁.map φ) (-(c₂.map φ)) uD₁.inv uD₂.inv (b₁.map φ) (b₂.map φ)]
      simp [sub_eq_add_neg]
    have hE_diff : ((c.map ψ) * uE.inv * (b.map ψ)) 0 0 =
        ((c₁.map ψ) * uE₁.inv * (b₁.map ψ)) 0 0 - ((c₂.map ψ) * uE₂.inv * (b₂.map ψ)) 0 0 := by
      have hc : c.map ψ = Matrix.of fun i j =>
          match finSumFinEquiv.symm j with | Sum.inl j₁ => (c₁.map ψ) i j₁ | Sum.inr j₂ => (-(c₂.map ψ)) i j₂ := by
        ext i j; simp only [c, Matrix.map_apply, Matrix.of_apply]; cases finSumFinEquiv.symm j <;> simp
      have hb : b.map ψ = Matrix.of fun i j =>
          match finSumFinEquiv.symm i with | Sum.inl i₁ => (b₁.map ψ) i₁ j | Sum.inr i₂ => (b₂.map ψ) i₂ j := by
        ext i j; simp only [b, Matrix.map_apply, Matrix.of_apply]; cases finSumFinEquiv.symm i <;> rfl
      rw [hc, hb]
      dsimp only [uE, unitFromBlocksDiag]
      rw [blockDiag_quad (c₁.map ψ) (-(c₂.map ψ)) uE₁.inv uE₂.inv (b₁.map ψ) (b₂.map ψ)]
      simp [sub_eq_add_neg]
    have h0E := hzero_imp c A b uD uE
      (by simp [uD, unitFromBlocksDiag, A, fromBlocksFin_map, huD₁, huD₂])
      (by simp [uE, unitFromBlocksDiag, A, fromBlocksFin_map, huE₁, huE₂])
      (by rw [hD_diff, hEqD, sub_self])
    rw [hE_diff] at h0E
    exact sub_eq_zero.mp h0E
  let evalOf (x : S) : E :=
    let n := Classical.choose x.2
    let h1 := Classical.choose_spec x.2
    let c := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let A := Classical.choose h2
    let h3 := Classical.choose_spec h2
    let b := Classical.choose h3
    let h4 := Classical.choose_spec h3
    let uD := Classical.choose h4
    let h5 := Classical.choose_spec h4
    let uE := Classical.choose h5.2.1
    ((c.map ψ) * uE.inv * (b.map ψ)) 0 0
  have heval_spec : ∀ {n : ℕ} (c : Matrix (Fin 1) (Fin n) R) (A : Matrix (Fin n) (Fin n) R)
      (b : Matrix (Fin n) (Fin 1) R) (uD : (Matrix (Fin n) (Fin n) D)ˣ)
      (uE : (Matrix (Fin n) (Fin n) E)ˣ)
      (huD : (uD : Matrix _ _ D) = A.map φ) (huE : (uE : Matrix _ _ E) = A.map ψ)
      (x : S), x.1 = ((c.map φ) * uD.inv * (b.map φ)) 0 0 →
      evalOf x = ((c.map ψ) * uE.inv * (b.map ψ)) 0 0 := by
    intro n c A b uD uE huD huE x hx
    dsimp only [evalOf]
    let h1 := Classical.choose_spec x.2
    let h2 := Classical.choose_spec h1
    let h3 := Classical.choose_spec h2
    let h4 := Classical.choose_spec h3
    let h5 := Classical.choose_spec h4
    exact heval_eq _ _ _ _ _ c A b uD uE h5.1 (Classical.choose_spec h5.2.1)
      huD huE (h5.2.2.symm.trans hx)
  let θ : S →+* E :=
    { toFun := evalOf
      map_one' := by
        have h := heval_spec (1 : Matrix (Fin 1) (Fin 1) R) 1 1 1 1
          (by ext i j; fin_cases i; fin_cases j; simp)
          (by ext i j; fin_cases i; fin_cases j; simp) 1
          (by simp [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero])
        simpa [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero] using h
      map_zero' := by
        have h := heval_spec (1 : Matrix (Fin 1) (Fin 1) R) 1 0 1 1
          (by ext i j; fin_cases i; fin_cases j; simp)
          (by ext i j; fin_cases i; fin_cases j; simp) 0
          (by simp [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero])
        simpa [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero] using h
      map_add' := fun x y => by
        rcases x.2 with ⟨n₁, c₁, A₁, b₁, uD₁, huD₁, ⟨uE₁, huE₁⟩, hx⟩
        rcases y.2 with ⟨n₂, c₂, A₂, b₂, uD₂, huD₂, ⟨uE₂, huE₂⟩, hy⟩
        rw [heval_spec c₁ A₁ b₁ uD₁ uE₁ huD₁ huE₁ x hx,
          heval_spec c₂ A₂ b₂ uD₂ uE₂ huD₂ huE₂ y hy]
        let c : Matrix (Fin 1) (Fin (n₁ + n₂)) R :=
          Matrix.of fun i j => match finSumFinEquiv.symm j with | Sum.inl j₁ => c₁ i j₁ | Sum.inr j₂ => c₂ i j₂
        let A : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R := fromBlocksFin A₁ 0 0 A₂
        let b : Matrix (Fin (n₁ + n₂)) (Fin 1) R :=
          Matrix.of fun i j => match finSumFinEquiv.symm i with | Sum.inl i₁ => b₁ i₁ j | Sum.inr i₂ => b₂ i₂ j
        let uD := unitFromBlocksDiag uD₁ uD₂
        let uE := unitFromBlocksDiag uE₁ uE₂
        have hcφ : c.map φ = Matrix.of fun i j =>
            match finSumFinEquiv.symm j with | Sum.inl j₁ => (c₁.map φ) i j₁ | Sum.inr j₂ => (c₂.map φ) i j₂ := by
          ext i j; simp only [c, Matrix.map_apply, Matrix.of_apply]; cases finSumFinEquiv.symm j <;> rfl
        have hbφ : b.map φ = Matrix.of fun i j =>
            match finSumFinEquiv.symm i with | Sum.inl i₁ => (b₁.map φ) i₁ j | Sum.inr i₂ => (b₂.map φ) i₂ j := by
          ext i j; simp only [b, Matrix.map_apply, Matrix.of_apply]; cases finSumFinEquiv.symm i <;> rfl
        have hcψ : c.map ψ = Matrix.of fun i j =>
            match finSumFinEquiv.symm j with | Sum.inl j₁ => (c₁.map ψ) i j₁ | Sum.inr j₂ => (c₂.map ψ) i j₂ := by
          ext i j; simp only [c, Matrix.map_apply, Matrix.of_apply]; cases finSumFinEquiv.symm j <;> rfl
        have hbψ : b.map ψ = Matrix.of fun i j =>
            match finSumFinEquiv.symm i with | Sum.inl i₁ => (b₁.map ψ) i₁ j | Sum.inr i₂ => (b₂.map ψ) i₂ j := by
          ext i j; simp only [b, Matrix.map_apply, Matrix.of_apply]; cases finSumFinEquiv.symm i <;> rfl
        have hsumD : (x + y).1 = ((c.map φ) * uD.inv * (b.map φ)) 0 0 := by
          change x.1 + y.1 = _; rw [hx, hy, hcφ, hbφ]
          exact (blockDiag_quad (c₁.map φ) (c₂.map φ) uD₁.inv uD₂.inv (b₁.map φ) (b₂.map φ)).symm
        rw [heval_spec c A b uD uE
          (by simp [uD, unitFromBlocksDiag, A, fromBlocksFin_map, huD₁, huD₂])
          (by simp [uE, unitFromBlocksDiag, A, fromBlocksFin_map, huE₁, huE₂]) (x + y) hsumD,
          hcψ, hbψ]
        exact blockDiag_quad (c₁.map ψ) (c₂.map ψ) uE₁.inv uE₂.inv (b₁.map ψ) (b₂.map ψ)
      map_mul' := fun x y => by
        rcases x.2 with ⟨n₁, c₁, A₁, b₁, uD₁, huD₁, ⟨uE₁, huE₁⟩, hx⟩
        rcases y.2 with ⟨n₂, c₂, A₂, b₂, uD₂, huD₂, ⟨uE₂, huE₂⟩, hy⟩
        rw [heval_spec c₁ A₁ b₁ uD₁ uE₁ huD₁ huE₁ x hx,
          heval_spec c₂ A₂ b₂ uD₂ uE₂ huD₂ huE₂ y hy]
        let c : Matrix (Fin 1) (Fin (n₁ + n₂)) R :=
          Matrix.of fun i j => match finSumFinEquiv.symm j with | Sum.inl j₁ => c₁ i j₁ | Sum.inr _ => 0
        let A : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R := fromBlocksFin A₁ (-(b₁ * c₂)) 0 A₂
        let b : Matrix (Fin (n₁ + n₂)) (Fin 1) R :=
          Matrix.of fun i j => match finSumFinEquiv.symm i with | Sum.inl _ => 0 | Sum.inr i₂ => b₂ i₂ j
        let uD := unitFromBlocksUpper uD₁ uD₂ (b₁.map φ) (c₂.map φ)
        let uE := unitFromBlocksUpper uE₁ uE₂ (b₁.map ψ) (c₂.map ψ)
        have hcφ : c.map φ = Matrix.of fun i j =>
            match finSumFinEquiv.symm j with | Sum.inl j₁ => (c₁.map φ) i j₁ | Sum.inr _ => 0 := by
          ext i j; simp only [c, Matrix.map_apply, Matrix.of_apply]; cases finSumFinEquiv.symm j <;> simp
        have hbφ : b.map φ = Matrix.of fun i j =>
            match finSumFinEquiv.symm i with | Sum.inl _ => 0 | Sum.inr i₂ => (b₂.map φ) i₂ j := by
          ext i j; simp only [b, Matrix.map_apply, Matrix.of_apply]; cases finSumFinEquiv.symm i <;> simp
        have hcψ : c.map ψ = Matrix.of fun i j =>
            match finSumFinEquiv.symm j with | Sum.inl j₁ => (c₁.map ψ) i j₁ | Sum.inr _ => 0 := by
          ext i j; simp only [c, Matrix.map_apply, Matrix.of_apply]; cases finSumFinEquiv.symm j <;> simp
        have hbψ : b.map ψ = Matrix.of fun i j =>
            match finSumFinEquiv.symm i with | Sum.inl _ => 0 | Sum.inr i₂ => (b₂.map ψ) i₂ j := by
          ext i j; simp only [b, Matrix.map_apply, Matrix.of_apply]; cases finSumFinEquiv.symm i <;> simp
        have hmulD : (x * y).1 = ((c.map φ) * uD.inv * (b.map φ)) 0 0 := by
          change x.1 * y.1 = _; rw [hx, hy, hcφ, hbφ]
          exact (blockUpper_quad (c₁.map φ) (c₂.map φ) uD₁.inv uD₂.inv (b₁.map φ) (b₂.map φ)).symm
        rw [heval_spec c A b uD uE
          (by simp [uD, unitFromBlocksUpper, A, fromBlocksFin_map, huD₁, huD₂, Matrix.map_neg, Matrix.map_mul])
          (by simp [uE, unitFromBlocksUpper, A, fromBlocksFin_map, huE₁, huE₂, Matrix.map_neg, Matrix.map_mul]) (x * y) hmulD,
          hcψ, hbψ]
        exact blockUpper_quad (c₁.map ψ) (c₂.map ψ) uE₁.inv uE₂.inv (b₁.map ψ) (b₂.map ψ) }
  refine ⟨S, θ, fun _ => Iff.rfl, ?_, ?_⟩
  · intro r
    refine ⟨hrep_ofR r, ?_⟩
    have h := heval_spec (1 : Matrix (Fin 1) (Fin 1) R) 1 (Matrix.of fun _ _ => r) 1 1
      (by ext i j; fin_cases i; fin_cases j; simp)
      (by ext i j; fin_cases i; fin_cases j; simp) ⟨φ r, hrep_ofR r⟩
      (by simp [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero])
    simpa [θ, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero] using h
  · intro n c A b uD uE huD huE
    have hmem : ((c.map φ) * uD.inv * (b.map φ)) 0 0 ∈ S :=
      ⟨n, c, A, b, uD, huD, ⟨uE, huE⟩, rfl⟩
    exact ⟨hmem, heval_spec c A b uD uE huD huE ⟨_, hmem⟩ rfl⟩

/-- **Cohn's Uniqueness Theorem:** If `φ : R →+* D` is an epic division `R`-ring and
`ψ : R →+* E` is any division `R`-ring inverting the exact same square matrices over `R`,
then there is a ring homomorphism `θ : D →+* E` with `θ.comp φ = ψ`. -/
theorem exists_ringHom_of_isUnit_iff {R D E : Type*} [Ring R] [DivisionRing D] [DivisionRing E]
    (φ : R →+* D) (ψ : R →+* E)
    (hepic : ∀ S : Subring D, (∀ x ∈ S, x⁻¹ ∈ S) → φ.range ≤ S → S = ⊤)
    (hiff : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) R), IsUnit (A.map φ) ↔ IsUnit (A.map ψ)) :
    ∃ θ : D →+* E, θ.comp φ = ψ := by
  obtain ⟨S, θS, hSmem, hSr, _⟩ := exists_subring_hom_of_isUnit_imp φ ψ (fun A h => (hiff A).mpr h)
  -- Show `S` is closed under inverses and contains `φ.range`, so `S = ⊤`!
  have hSinv : ∀ d ∈ S, d⁻¹ ∈ S := by
    intro d hd
    by_cases hd0 : d = 0
    · subst hd0; simp [S.zero_mem]
    · rw [hSmem] at hd ⊢
      rcases hd with ⟨n, c, A, b, uD, huD, hAE, rfl⟩
      have hU_D : IsUnit ((fromBlocksFin A b c 0).map φ) := by
        rw [fromBlocksFin_map, Matrix.map_zero φ (map_zero φ)]
        exact (isUnit_augMat_iff_ne_zero (c.map φ) (A.map φ) (b.map φ) uD huD).mpr hd0
      have hU_E : IsUnit ((fromBlocksFin A b c 0).map ψ) := (hiff _).mp hU_D
      rcases hU_D with ⟨uM, huM⟩
      let c' : Matrix (Fin 1) (Fin (n + 1)) R :=
        Matrix.of fun _ j => match finSumFinEquiv.symm j with | Sum.inl _ => 0 | Sum.inr _ => -1
      let b' : Matrix (Fin (n + 1)) (Fin 1) R :=
        Matrix.of fun i _ => match finSumFinEquiv.symm i with | Sum.inl _ => 0 | Sum.inr _ => 1
      refine ⟨n + 1, c', fromBlocksFin A b c 0, b', uM, huM, hU_E, ?_⟩
      -- Verify `((c'.map φ) * uM.inv * (b'.map φ)) 0 0 = (((c.map φ) * uD.inv * (b.map φ)) 0 0)⁻¹`!
      let x : D := ((c.map φ) * uD.inv * (b.map φ)) 0 0
      let xinv : Matrix (Fin 1) (Fin 1) D := Matrix.of fun _ _ => (-x)⁻¹
      let Minv : Matrix (Fin (n + 1)) (Fin (n + 1)) D :=
        fromBlocksFin (uD.inv + uD.inv * (b.map φ) * xinv * (c.map φ) * uD.inv)
          (-(uD.inv * (b.map φ) * xinv))
          (-(xinv * (c.map φ) * uD.inv))
          xinv
      have hMinv : (fromBlocksFin A b c 0).map φ * Minv = 1 := by
        rw [fromBlocksFin_map, Matrix.map_zero φ (map_zero φ)]
        dsimp only [Minv]
        rw [fromBlocksFin_mul]
        have hxx : xinv * ((c.map φ) * uD.inv * (b.map φ)) = -1 := by
          ext i j; fin_cases i; fin_cases j
          simp only [xinv, Matrix.mul_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply_eq,
            Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
          change (-x)⁻¹ * x = -1
          rw [inv_neg, neg_mul, inv_mul_cancel₀ hd0]
        have hxx' : ((c.map φ) * uD.inv * (b.map φ)) * xinv = -1 := by
          ext i j; fin_cases i; fin_cases j
          simp only [xinv, Matrix.mul_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply_eq,
            Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
          change x * (-x)⁻¹ = -1
          rw [inv_neg, mul_neg, mul_inv_cancel₀ hd0]
        have h11 : A.map φ * (uD.inv + uD.inv * b.map φ * xinv * c.map φ * uD.inv) +
            b.map φ * -(xinv * c.map φ * uD.inv) = 1 := by
          rw [Matrix.mul_add, ← huD, Units.val_inv, Matrix.mul_neg]
          have hterm : uD.val * (uD.inv * b.map φ * xinv * c.map φ * uD.inv) =
              b.map φ * (xinv * c.map φ * uD.inv) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc uD.val uD.inv, Units.val_inv, Matrix.one_mul]
          rw [hterm, add_neg_cancel_right]
        have h12 : A.map φ * -(uD.inv * b.map φ * xinv) + b.map φ * xinv = 0 := by
          rw [Matrix.mul_neg, ← huD]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc uD.val uD.inv, Units.val_inv, Matrix.one_mul, neg_add_cancel]
        have h21 : c.map φ * (uD.inv + uD.inv * b.map φ * xinv * c.map φ * uD.inv) + 0 = 0 := by
          rw [add_zero, Matrix.mul_add]
          have hterm : c.map φ * (uD.inv * b.map φ * xinv * c.map φ * uD.inv) =
              ((c.map φ * uD.inv * b.map φ) * xinv) * (c.map φ * uD.inv) := by
            simp only [Matrix.mul_assoc]
          rw [hterm, hxx', Matrix.neg_mul, Matrix.one_mul, add_neg_cancel]
        have h22 : c.map φ * -(uD.inv * b.map φ * xinv) + 0 = 1 := by
          rw [add_zero, Matrix.mul_neg]
          have hterm : c.map φ * (uD.inv * b.map φ * xinv) =
              (c.map φ * uD.inv * b.map φ) * xinv := by simp only [Matrix.mul_assoc]
          rw [hterm, hxx', neg_neg]
        rw [Matrix.zero_mul, Matrix.zero_mul, h11, h12, h21, h22, fromBlocksFin_one]
      have huM_inv : (uM.inv : Matrix (Fin (n + 1)) (Fin (n + 1)) D) = Minv := by
        calc (uM.inv : Matrix _ _ D) = uM.inv * 1 := (Matrix.mul_one _).symm
          _ = uM.inv * ((uM : Matrix _ _ D) * Minv) := by rw [huM, hMinv]
          _ = Minv := by rw [← Matrix.mul_assoc, Units.inv_val, Matrix.one_mul]
      rw [huM_inv]
      simp only [Matrix.mul_apply, Matrix.map_apply, c', b', Minv, fromBlocksFin,
        Matrix.submatrix_apply, Matrix.of_apply, xinv]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp only [Equiv.symm_apply_apply, map_zero, map_one, mul_zero, Finset.sum_const_zero,
        zero_add, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp only [Equiv.symm_apply_apply, map_zero, map_neg, map_one, zero_mul,
        Finset.sum_const_zero, zero_add, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, inv_neg, neg_mul,
        one_mul, neg_neg]
      simp [x, Matrix.mul_apply, Matrix.map_apply]
  have hSrange : φ.range ≤ S := by
    rintro _ ⟨r, rfl⟩
    exact (hSr r).1
  have hStop : S = ⊤ := hepic S hSinv hSrange
  let θ : D →+* E :=
    { toFun := fun d => θS ⟨d, hStop.symm ▸ trivial⟩
      map_one' := θS.map_one
      map_mul' := fun a b => θS.map_mul ⟨a, hStop.symm ▸ trivial⟩ ⟨b, hStop.symm ▸ trivial⟩
      map_zero' := θS.map_zero
      map_add' := fun a b => θS.map_add ⟨a, hStop.symm ▸ trivial⟩ ⟨b, hStop.symm ▸ trivial⟩ }
  refine ⟨θ, ?_⟩
  ext r
  exact (hSr r).2

end CohnUniqueness

end JaikinZapirain2403
