module

public import Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.List.Shortlex
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Order.WellFoundedSet

/-!
# MagnusMalcevNeumann: the Malcev–Neumann division ring `K((F, ≺))`

* Parts 1–2 — the Magnus embedding and a bi-invariant total order `≺` on a free group of
  arbitrary rank (Shimbireva, Neumann, Vinogradov), packaged as `OrderedFreeGroup α`.
* Parts 3–4 — formal series with well-ordered support `MNSeries K G` and Neumann's lemma, giving the
  Malcev–Neumann division ring `𝓜 = K((G, ≺))` containing `K[G]` (Malcev 1948, Neumann 1949).
-/

@[expose] public section

namespace JaikinZapirain2403

/-! ### Part 1: Noncommutative Formal Word Series `List α → ℤ` and Magnus Embedding -/

section Magnus

/-- Formal power series in noncommuting variables `α` over `ℤ`, represented as functions `List α → ℤ`. -/
structure WordSeries (α : Type*) where
  coeff : List α → ℤ

namespace WordSeries

variable {α : Type*}

@[ext]
lemma ext {f g : WordSeries α} (h : ∀ w, f.coeff w = g.coeff w) : f = g := by
  cases f; cases g; congr; exact funext h

instance : Zero (WordSeries α) := ⟨⟨fun _ => 0⟩⟩
instance : Add (WordSeries α) := ⟨fun f g => ⟨fun w => f.coeff w + g.coeff w⟩⟩
instance : Neg (WordSeries α) := ⟨fun f => ⟨fun w => -f.coeff w⟩⟩
instance : Sub (WordSeries α) := ⟨fun f g => ⟨fun w => f.coeff w - g.coeff w⟩⟩

instance : One (WordSeries α) := ⟨⟨fun w => if w = [] then 1 else 0⟩⟩

/-- Cauchy convolution multiplication on `WordSeries α`. -/
def mul (f g : WordSeries α) : WordSeries α :=
  ⟨fun w => ∑ k : Fin (w.length + 1), f.coeff (w.take k.1) * g.coeff (w.drop k.1)⟩

instance : Mul (WordSeries α) := ⟨mul⟩

@[simp] lemma coeff_zero (w : List α) : (0 : WordSeries α).coeff w = 0 := rfl
@[simp] lemma coeff_add (f g : WordSeries α) (w : List α) :
    (f + g).coeff w = f.coeff w + g.coeff w := rfl
@[simp] lemma coeff_neg (f : WordSeries α) (w : List α) : (-f).coeff w = -f.coeff w := rfl
@[simp] lemma coeff_sub (f g : WordSeries α) (w : List α) :
    (f - g).coeff w = f.coeff w - g.coeff w := rfl
@[simp] lemma coeff_one (w : List α) : (1 : WordSeries α).coeff w = if w = [] then 1 else 0 := rfl
lemma coeff_mul (f g : WordSeries α) (w : List α) :
    (f * g).coeff w = ∑ k : Fin (w.length + 1), f.coeff (w.take k.1) * g.coeff (w.drop k.1) := rfl

lemma coeff_mul_eq_range (f g : WordSeries α) (w : List α) :
    (f * g).coeff w = ∑ k ∈ Finset.range (w.length + 1), f.coeff (w.take k) * g.coeff (w.drop k) := by
  rw [coeff_mul]
  exact Fin.sum_univ_eq_sum_range (fun k => f.coeff (w.take k) * g.coeff (w.drop k)) (w.length + 1)

instance : AddCommGroup (WordSeries α) where
  add_assoc a b c := by ext w; exact add_assoc _ _ _
  zero_add a := by ext w; exact zero_add _
  add_zero a := by ext w; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext w; exact neg_add_cancel _
  add_comm a b := by ext w; exact add_comm _ _
  sub_eq_add_neg a b := by ext w; exact sub_eq_add_neg _ _

lemma one_mul' (f : WordSeries α) : 1 * f = f := by
  ext w
  rw [coeff_mul_eq_range, Finset.sum_eq_single 0]
  · simp
  · intro k hk hne
    have htake : w.take k ≠ [] := by
      intro h0
      have hlen : (w.take k).length = 0 := by rw [h0]; rfl
      rw [List.length_take] at hlen
      have hk_lt : k < w.length + 1 := Finset.mem_range.mp hk
      omega
    simp [htake]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim

lemma mul_one' (f : WordSeries α) : f * 1 = f := by
  ext w
  rw [coeff_mul_eq_range, Finset.sum_eq_single w.length]
  · simp
  · intro k hk hne
    have hdrop : w.drop k ≠ [] := by
      intro h0
      have hlen : (w.drop k).length = 0 := by rw [h0]; rfl
      rw [List.length_drop] at hlen
      have hk_lt : k < w.length + 1 := Finset.mem_range.mp hk
      omega
    simp [hdrop]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

lemma mul_assoc' (f g h : WordSeries α) : f * g * h = f * (g * h) := by
  ext w
  rw [coeff_mul_eq_range, coeff_mul_eq_range]
  simp only [coeff_mul_eq_range, Finset.sum_mul, Finset.mul_sum]
  -- Left: `∑ b ∈ range (n+1), ∑ a ∈ range (min b n + 1), f(w.take a) * g((w.take b).drop a) * h(w.drop b)`
  -- Right: `∑ a ∈ range (n+1), ∑ c ∈ range (n - a + 1), f(w.take a) * (g((w.drop a).take c) * h(w.drop (a + c)))`
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (w.length + 1)).sigma (fun b => Finset.range (b + 1)) |>.map
      ⟨fun p => (p.2, p.1), fun ⟨b₁, a₁⟩ ⟨b₂, a₂⟩ hpq => by
        simp only [Prod.mk.injEq] at hpq
        exact Sigma.ext hpq.2 (heq_of_eq hpq.1)⟩
  have hlhs : (∑ b ∈ Finset.range (w.length + 1),
      ∑ a ∈ Finset.range ((w.take b).length + 1),
        f.coeff ((w.take b).take a) * g.coeff ((w.take b).drop a) * h.coeff (w.drop b)) =
      ∑ p ∈ S, f.coeff (w.take p.1) * g.coeff ((w.take p.2).drop p.1) * h.coeff (w.drop p.2) := by
    rw [Finset.sum_map, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb_le : b ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [List.length_take_of_le hb_le]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_le : a ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [List.take_take, Nat.min_eq_left ha_le]
    rfl
  have hrhs : (∑ a ∈ Finset.range (w.length + 1),
      ∑ c ∈ Finset.range ((w.drop a).length + 1),
        f.coeff (w.take a) * (g.coeff ((w.drop a).take c) * h.coeff ((w.drop a).drop c))) =
      ∑ p ∈ S, f.coeff (w.take p.1) * g.coeff ((w.take p.2).drop p.1) * h.coeff (w.drop p.2) := by
    let T : Finset (ℕ × ℕ) :=
      (Finset.range (w.length + 1)).sigma (fun a => Finset.range (w.length - a + 1)) |>.map
        ⟨fun p => (p.1, p.1 + p.2), fun ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ hpq => by
          have h1 : a₁ = a₂ := congrArg Prod.fst hpq
          have h2 : a₁ + c₁ = a₂ + c₂ := congrArg Prod.snd hpq
          subst h1
          have hc : c₁ = c₂ := by omega
          subst hc; rfl⟩
    have hST : T = S := by
      ext ⟨a, b⟩
      simp only [T, S, Finset.mem_map, Finset.mem_sigma, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨a', c⟩, ⟨ha', hc⟩, heq⟩
        have ha_lt : a' < w.length + 1 := Finset.mem_range.mp ha'
        have hc_lt : c < w.length - a' + 1 := Finset.mem_range.mp hc
        have h1 : a' = a := congrArg Prod.fst heq
        have h2 : a' + c = b := congrArg Prod.snd heq
        subst h1; subst h2
        have h1' : a' + c < w.length + 1 := by omega
        have h2' : a' < a' + c + 1 := by omega
        exact ⟨⟨a' + c, a'⟩, ⟨Finset.mem_range.mpr h1', Finset.mem_range.mpr h2'⟩, rfl⟩
      · rintro ⟨⟨b', a'⟩, ⟨hb', ha'⟩, heq⟩
        have hb_lt : b' < w.length + 1 := Finset.mem_range.mp hb'
        have ha_lt : a' < b' + 1 := Finset.mem_range.mp ha'
        have h1 : a' = a := congrArg Prod.fst heq
        have h2 : b' = b := congrArg Prod.snd heq
        subst h1; subst h2
        have h1' : a' < w.length + 1 := by omega
        have h2' : b' - a' < w.length - a' + 1 := by omega
        have h3' : a' + (b' - a') = b' := by omega
        exact ⟨⟨a', b' - a'⟩, ⟨Finset.mem_range.mpr h1', Finset.mem_range.mpr h2'⟩,
          Prod.ext rfl h3'⟩
    rw [← hST, Finset.sum_map, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [List.length_drop]
    refine Finset.sum_congr rfl fun c hc => ?_
    change f.coeff (w.take a) * (g.coeff ((w.drop a).take c) * h.coeff ((w.drop a).drop c)) =
      f.coeff (w.take a) * g.coeff ((w.take (a + c)).drop a) * h.coeff (w.drop (a + c))
    have htake : (w.drop a).take c = (w.take (a + c)).drop a := by
      rw [List.drop_take, Nat.add_sub_cancel_left]
    have hdrop : (w.drop a).drop c = w.drop (a + c) := by
      rw [List.drop_drop, Nat.add_comm]
    rw [htake, hdrop, ← mul_assoc]
  exact hlhs.trans hrhs.symm

instance : Ring (WordSeries α) where
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  left_distrib a b c := by
    ext w; simp only [coeff_mul, coeff_add, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext w; simp only [coeff_mul, coeff_add, add_mul, Finset.sum_add_distrib]
  zero_mul a := by ext w; simp [coeff_mul]
  mul_zero a := by ext w; simp [coeff_mul]

/-- Elementary Magnus generator `1 + X_a`. -/
noncomputable def elemPos (a : α) : WordSeries α :=
  open Classical in ⟨fun w => if w = [] then 1 else if w = [a] then 1 else 0⟩

@[simp] lemma coeff_elemPos_nil (a : α) : (elemPos a).coeff [] = 1 := by
  classical simp [elemPos]

@[simp] lemma coeff_elemPos_singleton (a x : α) [Decidable (x = a)] :
    (elemPos a).coeff [x] = if x = a then 1 else 0 := by
  classical
  change (if ([x] : List α) = [] then 1 else if [x] = [a] then 1 else 0) = _
  by_cases h : x = a
  · subst h; simp
  · simp [h]

lemma coeff_elemPos_of_ne (a : α) {w : List α} (h0 : w ≠ []) (h1 : w ≠ [a]) :
    (elemPos a).coeff w = 0 := by
  classical
  change (if w = [] then 1 else if w = [a] then 1 else 0) = 0
  simp [h0, h1]

/-- Explicit closed-form inverse `(1 + X_a)⁻¹ = ∑_{k ≥ 0} (-1)^k X_a^k`. -/
noncomputable def elemNeg (a : α) : WordSeries α :=
  open Classical in ⟨fun w => if ∀ x ∈ w, x = a then (-1 : ℤ) ^ w.length else 0⟩

lemma coeff_elemNeg_of_all (a : α) {w : List α} (h : ∀ x ∈ w, x = a) :
    (elemNeg a).coeff w = (-1 : ℤ) ^ w.length := by
  classical
  change (if ∀ x ∈ w, x = a then (-1 : ℤ) ^ w.length else 0) = _
  rw [if_pos h]

lemma coeff_elemNeg_of_not_all (a : α) {w : List α} (h : ¬ ∀ x ∈ w, x = a) :
    (elemNeg a).coeff w = 0 := by
  classical
  change (if ∀ x ∈ w, x = a then (-1 : ℤ) ^ w.length else 0) = _
  rw [if_neg h]

@[simp] lemma coeff_elemNeg_nil (a : α) : (elemNeg a).coeff [] = 1 := by
  rw [coeff_elemNeg_of_all a (by simp)]; simp

@[simp] lemma coeff_elemNeg_singleton (a : α) : (elemNeg a).coeff [a] = -1 := by
  rw [coeff_elemNeg_of_all a (by simp)]; simp

lemma elemPos_mul_elemNeg (a : α) : elemPos a * elemNeg a = 1 := by
  classical
  ext w
  rw [coeff_mul_eq_range, coeff_one]
  cases w with
  | nil => simp [elemPos, elemNeg]
  | cons hd tl =>
    simp only [List.cons_ne_nil, ite_false, List.length_cons]
    have hsplit : ∑ k ∈ Finset.range (tl.length + 1 + 1),
        (elemPos a).coeff ((hd :: tl).take k) * (elemNeg a).coeff ((hd :: tl).drop k) =
        (elemPos a).coeff [] * (elemNeg a).coeff (hd :: tl) +
        (elemPos a).coeff [hd] * (elemNeg a).coeff tl := by
      rw [Finset.sum_eq_add 0 1 (by omega)]
      · simp
      · rintro k hk ⟨h0, h1⟩
        have hk2 : 2 ≤ k := by omega
        have hlen : ((hd :: tl).take k).length ≥ 2 ∨ k > tl.length + 1 := by
          rw [List.length_take]; simp only [List.length_cons]
          have hlt : k < tl.length + 2 := Finset.mem_range.mp hk
          by_cases htl : tl.length = 0
          · omega
          · left; omega
        have hne0 : (hd :: tl).take k ≠ [] := by
          intro h; have := congrArg List.length h
          rw [List.length_take] at this; simp only [List.length_cons, List.length_nil] at this
          have hlt : k < tl.length + 2 := Finset.mem_range.mp hk
          omega
        have hne1 : (hd :: tl).take k ≠ [a] := by
          intro h; have := congrArg List.length h
          rw [List.length_take] at this; simp only [List.length_cons, List.length_nil] at this
          have hlt : k < tl.length + 2 := Finset.mem_range.mp hk
          rcases hlen with h2 | h2 <;> omega
        rw [coeff_elemPos_of_ne a hne0 hne1, zero_mul]
      · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
      · intro h1; exact (h1 (Finset.mem_range.mpr (by omega))).elim
    rw [hsplit]
    by_cases hhd : hd = a
    · subst hhd
      by_cases htl : ∀ x ∈ tl, x = hd
      · have hall : ∀ x ∈ hd :: tl, x = hd := by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact rfl; exact htl x hx'
        rw [coeff_elemPos_nil, coeff_elemPos_singleton, if_pos rfl,
          coeff_elemNeg_of_all hd hall, coeff_elemNeg_of_all hd htl, List.length_cons, pow_succ]
        ring
      · have hnot : ¬ ∀ x ∈ hd :: tl, x = hd := fun h =>
          htl fun x hx => h x (List.mem_cons_of_mem hd hx)
        rw [coeff_elemNeg_of_not_all hd hnot, coeff_elemNeg_of_not_all hd htl]
        ring
    · have hnot : ¬ ∀ x ∈ hd :: tl, x = a := fun h => hhd (h hd List.mem_cons_self)
      rw [coeff_elemNeg_of_not_all a hnot, coeff_elemPos_singleton, if_neg hhd]
      ring

lemma elemNeg_mul_elemPos (a : α) : elemNeg a * elemPos a = 1 := by
  classical
  ext w
  rw [coeff_mul_eq_range, coeff_one]
  cases w with
  | nil => simp [elemPos, elemNeg]
  | cons hd tl =>
    simp only [List.cons_ne_nil, ite_false]
    let n := (hd :: tl).length
    have hsplit : ∑ k ∈ Finset.range (n + 1),
        (elemNeg a).coeff ((hd :: tl).take k) * (elemPos a).coeff ((hd :: tl).drop k) =
        (elemNeg a).coeff ((hd :: tl).take (n - 1)) * (elemPos a).coeff ((hd :: tl).drop (n - 1)) +
        (elemNeg a).coeff (hd :: tl) * (elemPos a).coeff [] := by
      have hne_idx : n - 1 ≠ n := by simp only [n, List.length_cons]; omega
      rw [Finset.sum_eq_add (n - 1) n hne_idx]
      · simp [n]
      · rintro k hk ⟨h1, h2⟩
        have hlt : k < n + 1 := Finset.mem_range.mp hk
        have hlen_drop : ((hd :: tl).drop k).length ≥ 2 := by
          rw [List.length_drop]; simp only [n] at *; omega
        have hne0 : (hd :: tl).drop k ≠ [] := fun h => by
          have := congrArg List.length h; rw [List.length_nil] at this; omega
        have hne1 : (hd :: tl).drop k ≠ [a] := fun h => by
          have := congrArg List.length h; rw [List.length_singleton] at this; omega
        rw [coeff_elemPos_of_ne a hne0 hne1, mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    rw [hsplit]
    have hne : hd :: tl ≠ [] := List.cons_ne_nil hd tl
    have hdrop1 : (hd :: tl).drop (n - 1) = [(hd :: tl).getLast hne] := by
      have hlen : ((hd :: tl).drop (n - 1)).length = 1 := by
        rw [List.length_drop]; simp only [n, List.length_cons]; omega
      cases h : (hd :: tl).drop (n - 1) with
      | nil => simp [h] at hlen
      | cons x rest =>
        cases rest with
        | nil =>
          have hcat := List.take_append_drop (n - 1) (hd :: tl)
          rw [h] at hcat
          have hgl : (hd :: tl).getLast hne = x := by
            have := congrArg (fun l => l.getLast?) hcat
            rw [List.getLast?_eq_some_getLast hne, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x [])] at this
            simpa using this.symm
          rw [hgl]
        | cons _ _ => simp [h] at hlen
    have htake_len : ((hd :: tl).take (n - 1)).length = n - 1 := by
      rw [List.length_take]; simp only [n]; omega
    rw [hdrop1]
    by_cases hlast : (hd :: tl).getLast hne = a
    · rw [hlast]
      by_cases hpre : ∀ x ∈ (hd :: tl).take (n - 1), x = a
      · have hall : ∀ x ∈ hd :: tl, x = a := by
          intro x hx
          have hcat := List.take_append_drop (n - 1) (hd :: tl)
          rw [← hcat, List.mem_append, hdrop1, hlast] at hx
          rcases hx with hx | hx
          · exact hpre x hx
          · exact List.mem_singleton.mp hx
        have hn_eq : (hd :: tl).length = (n - 1) + 1 := by simp only [n, List.length_cons]; omega
        rw [coeff_elemPos_singleton, if_pos rfl, coeff_elemPos_nil,
          coeff_elemNeg_of_all a hpre, coeff_elemNeg_of_all a hall, htake_len, hn_eq, pow_succ]
        ring
      · have hnot : ¬ ∀ x ∈ hd :: tl, x = a := fun h =>
          hpre fun x hx => h x (List.mem_of_mem_take hx)
        rw [coeff_elemNeg_of_not_all a hpre, coeff_elemNeg_of_not_all a hnot]
        ring
    · have hnot : ¬ ∀ x ∈ hd :: tl, x = a := fun h => hlast (h _ (List.getLast_mem hne))
      rw [coeff_elemPos_singleton, if_neg hlast, coeff_elemNeg_of_not_all a hnot]
      ring

/-- The Magnus group homomorphism `FreeGroup α →* (WordSeries α)ˣ`. -/
noncomputable def magnusHom : FreeGroup α →* (WordSeries α)ˣ :=
  FreeGroup.lift fun a => ⟨elemPos a, elemNeg a, elemPos_mul_elemNeg a, elemNeg_mul_elemPos a⟩

lemma coeff_one_magnusHom (g : FreeGroup α) : ((magnusHom g : WordSeries α)).coeff [] = 1 := by
  induction g using FreeGroup.induction_on with
  | one => simp [magnusHom]
  | of a => simp [magnusHom, elemPos]
  | inv_of a => simp [magnusHom, elemNeg]
  | mul x y hx hy =>
      rw [map_mul, Units.val_mul, coeff_mul_eq_range]
      simp [hx, hy]

/-- Elementary syllable power `(1 + X_a)^e` is supported only on powers of `a`, with
coefficient `1` at `[]` and coefficient `e` at `[a]`. -/
lemma magnusHom_of_zpow_props (a : α) (e : ℤ) :
    ((magnusHom (FreeGroup.of a ^ e) : WordSeries α)).coeff [] = 1 ∧
    ((magnusHom (FreeGroup.of a ^ e) : WordSeries α)).coeff [a] = e ∧
    ∀ w : List α, (∃ x ∈ w, x ≠ a) →
      ((magnusHom (FreeGroup.of a ^ e) : WordSeries α)).coeff w = 0 := by
  have hpos : ∀ n : ℕ,
      ((magnusHom (FreeGroup.of a ^ n) : WordSeries α)).coeff [] = 1 ∧
      ((magnusHom (FreeGroup.of a ^ n) : WordSeries α)).coeff [a] = (n : ℤ) ∧
      ∀ w : List α, (∃ x ∈ w, x ≠ a) →
        ((magnusHom (FreeGroup.of a ^ n) : WordSeries α)).coeff w = 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp, by simp, fun w ⟨x, hx, _⟩ => ?_⟩
      have hne : w ≠ [] := fun h => by rw [h] at hx; cases hx
      simp [hne]
    | succ n ih =>
      rw [pow_succ, map_mul, Units.val_mul]
      have hof : (magnusHom (FreeGroup.of a) : WordSeries α) = elemPos a := by simp [magnusHom]
      rw [hof]
      refine ⟨?_, ?_, ?_⟩
      · rw [coeff_mul_eq_range, List.length_nil, Finset.sum_range_one,
          List.take_nil, List.drop_nil, ih.1, coeff_elemPos_nil, one_mul]
      · rw [coeff_mul_eq_range, List.length_singleton, Finset.sum_range_succ, Finset.sum_range_one]
        classical
        simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
          List.take_nil, List.drop_nil, ih.1, ih.2.1, coeff_elemPos_nil, coeff_elemPos_singleton,
          if_pos rfl]
        push_cast; ring
      · intro w ⟨x, hx, hxa⟩
        rw [coeff_mul_eq_range]
        refine Finset.sum_eq_zero fun k hk => ?_
        by_cases hx_take : x ∈ w.take k
        · rw [ih.2.2 _ ⟨x, hx_take, hxa⟩, zero_mul]
        · have hx_drop : x ∈ w.drop k := by
            have := List.take_append_drop k w
            rw [← this, List.mem_append] at hx
            exact hx.resolve_left hx_take
          have hne0 : w.drop k ≠ [] := fun h => by rw [h] at hx_drop; cases hx_drop
          have hne1 : w.drop k ≠ [a] := fun h => by
            rw [h] at hx_drop; exact hxa (List.mem_singleton.mp hx_drop)
          rw [coeff_elemPos_of_ne a hne0 hne1, mul_zero]
  have hneg : ∀ n : ℕ,
      ((magnusHom ((FreeGroup.of a)⁻¹ ^ n) : WordSeries α)).coeff [] = 1 ∧
      ((magnusHom ((FreeGroup.of a)⁻¹ ^ n) : WordSeries α)).coeff [a] = -(n : ℤ) ∧
      ∀ w : List α, (∃ x ∈ w, x ≠ a) →
        ((magnusHom ((FreeGroup.of a)⁻¹ ^ n) : WordSeries α)).coeff w = 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp, by simp, fun w ⟨x, hx, _⟩ => ?_⟩
      have hne : w ≠ [] := fun h => by rw [h] at hx; cases hx
      simp [hne]
    | succ n ih =>
      rw [pow_succ, map_mul, Units.val_mul]
      have hof : (magnusHom (FreeGroup.of a)⁻¹ : WordSeries α) = elemNeg a := by
        simp [magnusHom]
      rw [hof]
      refine ⟨?_, ?_, ?_⟩
      · rw [coeff_mul_eq_range, List.length_nil, Finset.sum_range_one,
          List.take_nil, List.drop_nil, ih.1, coeff_elemNeg_nil, one_mul]
      · rw [coeff_mul_eq_range, List.length_singleton, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
          List.take_nil, List.drop_nil, ih.1, ih.2.1, coeff_elemNeg_nil, coeff_elemNeg_singleton]
        push_cast; ring
      · intro w ⟨x, hx, hxa⟩
        rw [coeff_mul_eq_range]
        refine Finset.sum_eq_zero fun k hk => ?_
        by_cases hx_take : x ∈ w.take k
        · rw [ih.2.2 _ ⟨x, hx_take, hxa⟩, zero_mul]
        · have hx_drop : x ∈ w.drop k := by
            have := List.take_append_drop k w
            rw [← this, List.mem_append] at hx
            exact hx.resolve_left hx_take
          have hnot : ¬ ∀ y ∈ w.drop k, y = a := fun h => hxa (h x hx_drop)
          rw [coeff_elemNeg_of_not_all a hnot, mul_zero]
  cases e with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpos n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    simpa [Int.negSucc_eq] using hneg (n + 1)

/-- Convert a reduced word in `List (α × Bool)` into non-empty syllables `List (α × ℤ)` with
adjacent distinct letters and nonzero exponents. -/
private noncomputable def toSyllables : List (α × Bool) → List (α × ℤ) :=
  List.foldr (fun (p : α × Bool) acc =>
    let e : ℤ := if p.2 then 1 else -1
    match acc with
    | [] => [(p.1, e)]
    | (a', e') :: tl =>
        open Classical in if p.1 = a' then (p.1, e + e') :: tl else (p.1, e) :: (a', e') :: tl) []

@[simp] private lemma toSyllables_nil : toSyllables ([] : List (α × Bool)) = [] := rfl

@[simp] private lemma toSyllables_cons (a : α) (b : Bool) (rest : List (α × Bool)) :
    toSyllables ((a, b) :: rest) =
      let e : ℤ := if b then 1 else -1
      match toSyllables rest with
      | [] => [(a, e)]
      | (a', e') :: tl =>
          open Classical in if a = a' then (a, e + e') :: tl else (a, e) :: (a', e') :: tl := rfl

private def sylProd : List (α × ℤ) → FreeGroup α :=
  List.foldr (fun (p : α × ℤ) acc => FreeGroup.of p.1 ^ p.2 * acc) 1

@[simp] private lemma sylProd_nil : sylProd ([] : List (α × ℤ)) = 1 := rfl
@[simp] private lemma sylProd_cons (a : α) (e : ℤ) (tl : List (α × ℤ)) :
    sylProd ((a, e) :: tl) = FreeGroup.of a ^ e * sylProd tl := rfl

private lemma toSyllables_props (w : List (α × Bool)) (hw : FreeGroup.IsReduced w) :
    sylProd (toSyllables w) = FreeGroup.mk w ∧
    (∀ p ∈ toSyllables w, p.2 ≠ 0) ∧
    (toSyllables w).IsChain (fun p q => p.1 ≠ q.1) ∧
    (∀ a b t, w = (a, b) :: t → ∃ e tl, toSyllables w = (a, e) :: tl ∧
      (b = true → 0 < e) ∧ (b = false → e < 0)) := by
  classical
  induction w with
  | nil =>
    refine ⟨rfl, by simp [toSyllables], by simp [toSyllables], fun _ _ _ h => by cases h⟩
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    have htl : FreeGroup.IsReduced tl := List.IsChain.tail hw
    obtain ⟨hprod, hnz, hch, hhead⟩ := ih htl
    cases tl with
    | nil =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · cases b <;> simp [toSyllables, sylProd, FreeGroup.of]
        rfl
      · intro p hp
        simp only [toSyllables_cons, toSyllables_nil, List.mem_singleton] at hp; subst hp
        cases b <;> simp
      · simp [toSyllables]
      · intro a' b' t' heq
        cases heq
        refine ⟨if b then 1 else -1, [], by simp [toSyllables], ?_, ?_⟩ <;>
          intro h <;> simp [h]
    | cons hd2 tl2 =>
      rcases hd2 with ⟨a₂, b₂⟩
      obtain ⟨e₂, rest, hts2, hpos2, hneg2⟩ := hhead a₂ b₂ tl2 rfl
      have hrel : a = a₂ → b = b₂ := (List.isChain_cons_cons.mp hw).1
      have hts_step : toSyllables ((a, b) :: (a₂, b₂) :: tl2) =
          if a = a₂ then (a, (if b then (1 : ℤ) else -1) + e₂) :: rest
          else (a, if b then (1 : ℤ) else -1) :: (a₂, e₂) :: rest := by
        rw [toSyllables_cons, hts2]
      rw [hts_step]
      by_cases ha : a = a₂
      · subst ha
        have hb : b = b₂ := hrel rfl
        subst hb
        have he_sign : (b = true → 0 < (if b then (1 : ℤ) else -1) + e₂) ∧
            (b = false → (if b then (1 : ℤ) else -1) + e₂ < 0) := by
          cases b
          · exact ⟨(fun h => by cases h), (fun _ => by have := hneg2 rfl; change (-1 : ℤ) + e₂ < 0; omega)⟩
          · exact ⟨(fun _ => by have := hpos2 rfl; change (1 : ℤ) + e₂ > 0; omega), (fun h => by cases h)⟩
        rw [if_pos rfl]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [sylProd_cons, zpow_add, mul_assoc]
          have h1 : FreeGroup.of a ^ (if b then (1 : ℤ) else -1) = FreeGroup.mk [(a, b)] := by
            cases b <;> simp [FreeGroup.of]; rfl
          rw [h1, show FreeGroup.of a ^ e₂ * sylProd rest = sylProd ((a, e₂) :: rest) from rfl,
            ← hts2, hprod]
          rfl
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · cases b
            · have := he_sign.2 rfl; omega
            · have := he_sign.1 rfl; omega
          · exact hnz p (by rw [hts2]; exact List.mem_cons_of_mem _ hp')
        · rw [hts2] at hch
          cases rest with
          | nil => simp
          | cons hd3 tl3 =>
            rw [List.isChain_cons_cons] at hch ⊢
            exact ⟨hch.1, hch.2⟩
        · intro a' b' t' heq
          cases heq
          exact ⟨(if b then 1 else -1) + e₂, rest, rfl, he_sign.1, he_sign.2⟩
      · rw [if_neg ha]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [sylProd_cons]
          have h1 : FreeGroup.of a ^ (if b then (1 : ℤ) else -1) = FreeGroup.mk [(a, b)] := by
            cases b <;> simp [FreeGroup.of]; rfl
          rw [h1, show FreeGroup.of a₂ ^ e₂ * sylProd rest = sylProd ((a₂, e₂) :: rest) from rfl,
            ← hts2, hprod]
          rfl
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · cases b <;> simp
          · exact hnz p (by rw [hts2]; exact hp')
        · rw [List.isChain_cons_cons]
          exact ⟨ha, hts2 ▸ hch⟩
        · intro a' b' t' heq
          cases heq
          refine ⟨if b then 1 else -1, (a₂, e₂) :: rest, rfl, ?_, ?_⟩ <;>
            intro h <;> simp [h]

/-- Stutter-free word vanishing and exact carrier-word evaluation for `magnusHom`. -/
private lemma magnusHom_sylProd_eval (L : List (α × ℤ)) :
    (∀ u : List α, u.IsChain (· ≠ ·) → L.length < u.length →
      ((magnusHom (sylProd L) : WordSeries α)).coeff u = 0) ∧
    (L.IsChain (fun p q => p.1 ≠ q.1) →
      ((magnusHom (sylProd L) : WordSeries α)).coeff (L.map Prod.fst) = (L.map Prod.snd).prod) := by
  induction L with
  | nil =>
    refine ⟨fun u _ hu => ?_, fun _ => by simp [sylProd]⟩
    have hne : u ≠ [] := fun h => by rw [h] at hu; simp at hu
    simp [sylProd, hne]
  | cons hd tl ih =>
    rcases hd with ⟨a, e⟩
    obtain ⟨h1, h2, h3⟩ := magnusHom_of_zpow_props a e
    have hmul_stutter : ∀ u : List α, u.IsChain (· ≠ ·) → u ≠ [] →
        ((magnusHom (sylProd ((a, e) :: tl)) : WordSeries α)).coeff u =
        ((magnusHom (sylProd tl) : WordSeries α)).coeff u +
        (open Classical in if u.head? = some a then
          e * ((magnusHom (sylProd tl) : WordSeries α)).coeff u.tail else 0) := by
      classical
      intro u hu hne
      simp only [sylProd_cons, map_mul, Units.val_mul, coeff_mul_eq_range]
      cases u with
      | nil => exact (hne rfl).elim
      | cons x rest =>
        simp only [List.length_cons, List.head?_cons, Option.some.injEq, List.tail_cons]
        rw [Finset.sum_eq_add 0 1 (by omega)]
        · simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
            List.take_nil, List.drop_nil, h1, one_mul]
          congr 1
          by_cases hxa : x = a
          · subst hxa; rw [h2, if_pos rfl]
          · rw [h3 [x] ⟨x, List.mem_singleton_self x, hxa⟩, zero_mul, if_neg hxa]
        · rintro k hk ⟨h0, h1k⟩
          have hk2 : 2 ≤ k := by omega
          have hlt : k < rest.length + 2 := Finset.mem_range.mp hk
          cases rest with
          | nil => simp only [List.length_nil] at hlt; omega
          | cons y rest2 =>
            have hxy : x ≠ y := (List.isChain_cons_cons.mp hu).1
            have hx_mem : x ∈ (x :: y :: rest2).take k := by
              cases k with
              | zero => omega
              | succ k' => simp
            have hy_mem : y ∈ (x :: y :: rest2).take k := by
              cases k with
              | zero => omega
              | succ k' =>
                cases k' with
                | zero => omega
                | succ k'' => simp
            have hex : ∃ z ∈ (x :: y :: rest2).take k, z ≠ a := by
              by_cases hxa : x = a
              · exact ⟨y, hy_mem, fun hya => hxy (hxa.trans hya.symm)⟩
              · exact ⟨x, hx_mem, hxa⟩
            rw [h3 _ hex, zero_mul]
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    refine ⟨?_, ?_⟩
    · intro u hu hlen
      have hne : u ≠ [] := fun h => by rw [h] at hlen; simp at hlen
      rw [hmul_stutter u hu hne]
      have htl1 : ((magnusHom (sylProd tl) : WordSeries α)).coeff u = 0 :=
        ih.1 u hu (by simp only [List.length_cons] at hlen; omega)
      have htl2 : ((magnusHom (sylProd tl) : WordSeries α)).coeff u.tail = 0 := by
        apply ih.1 u.tail (List.IsChain.tail hu)
        cases u with
        | nil => exact (hne rfl).elim
        | cons _ _ => simp only [List.length_cons, List.tail_cons] at hlen ⊢; omega
      rw [htl1, htl2]
      split_ifs <;> simp
    · intro hch
      have hst : ((a, e) :: tl).map Prod.fst |>.IsChain (· ≠ ·) := by
        rw [List.isChain_map]; exact hch
      rw [hmul_stutter _ hst (List.cons_ne_nil _ _)]
      simp only [List.map_cons, List.head?_cons, ite_true, List.tail_cons, List.prod_cons]
      have htl1 : ((magnusHom (sylProd tl) : WordSeries α)).coeff (a :: tl.map Prod.fst) = 0 :=
        ih.1 _ hst (by simp)
      rw [htl1, zero_add, ih.2 (List.IsChain.tail hch)]

/-- **Magnus's Theorem:** The Magnus homomorphism `FreeGroup α →* (WordSeries α)ˣ` is injective. -/
theorem magnusHom_injective : Function.Injective (magnusHom (α := α)) := by
  classical
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hg1
  have htw_ne : g.toWord ≠ [] := fun h => hg1 (FreeGroup.toWord_eq_nil_iff.mp h)
  obtain ⟨hprod, hnz, hch, hhead⟩ := toSyllables_props g.toWord FreeGroup.isReduced_toWord
  have hL_ne : toSyllables g.toWord ≠ [] := by
    cases hw : g.toWord with
    | nil => exact (htw_ne hw).elim
    | cons hd tl =>
      obtain ⟨e, rest, hts, _, _⟩ := hhead hd.1 hd.2 tl hw
      rw [hw] at hts
      rw [hts]; exact List.cons_ne_nil _ _
  have hge : sylProd (toSyllables g.toWord) = g := by rw [hprod, FreeGroup.mk_toWord]
  have heval := (magnusHom_sylProd_eval (toSyllables g.toWord)).2 hch
  rw [hge, hg, Units.val_one, coeff_one] at heval
  have hmap_ne : (toSyllables g.toWord).map Prod.fst ≠ [] := by
    cases h : toSyllables g.toWord with
    | nil => exact (hL_ne h).elim
    | cons _ _ => simp
  rw [if_neg hmap_ne] at heval
  have hprod_ne : ((toSyllables g.toWord).map Prod.snd).prod ≠ 0 := by
    have haux : ∀ L : List ℤ, (∀ x ∈ L, x ≠ 0) → L.prod ≠ 0 := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a l ih =>
        intro h
        rw [List.prod_cons]
        exact mul_ne_zero (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))
    apply haux
    rintro e he
    rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
    exact hnz p hp
  exact hprod_ne heval.symm

/-! ### Part 2: Shortlex Bi-Invariant Total Order on `FreeGroup α` -/

/-- Shortlex order on `List α` induced by `WellOrderingRel` on `α`. -/
abbrev slt (u v : List α) : Prop :=
  List.Shortlex (WellOrderingRel (α := α)) u v

private lemma slt_wf : WellFounded (slt (α := α)) :=
  List.Shortlex.wf WellOrderingRel.isWellOrder.wf

private lemma slt_irrefl (u : List α) : ¬ slt u u := by
  intro h
  exact WellFounded.not_lt_min slt_wf {u} (Set.mem_singleton u) (by
    have hmin : slt_wf.min {u} ⟨u, rfl⟩ = u := Set.mem_singleton_iff.mp (slt_wf.min_mem _ _)
    rwa [hmin])

private lemma listLex_wo_trans {l₁ l₂ l₃ : List α}
    (h12 : List.Lex (WellOrderingRel (α := α)) l₁ l₂)
    (h23 : List.Lex (WellOrderingRel (α := α)) l₂ l₃) :
    List.Lex (WellOrderingRel (α := α)) l₁ l₃ := by
  induction h12 generalizing l₃ with
  | nil =>
      cases h23 with
      | rel _ => exact List.Lex.nil
      | cons _ => exact List.Lex.nil
  | rel hab =>
      cases h23 with
      | rel hbc => exact List.Lex.rel (trans_of WellOrderingRel hab hbc)
      | cons _ => exact List.Lex.rel hab
  | cons _ ih =>
      cases h23 with
      | rel hbc => exact List.Lex.rel hbc
      | cons h23' => exact List.Lex.cons (ih h23')

private lemma listLex_wo_trich (l₁ l₂ : List α) :
    List.Lex (WellOrderingRel (α := α)) l₁ l₂ ∨ l₁ = l₂ ∨
    List.Lex (WellOrderingRel (α := α)) l₂ l₁ := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => exact Or.inr (Or.inl rfl)
      | cons _ _ => exact Or.inl List.Lex.nil
  | cons a s ih =>
      cases l₂ with
      | nil => exact Or.inr (Or.inr List.Lex.nil)
      | cons b t =>
          rcases trichotomous_of WellOrderingRel a b with hab | rfl | hba
          · exact Or.inl (List.Lex.rel hab)
          · rcases ih t with h | rfl | h
            · exact Or.inl (List.Lex.cons h)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (List.Lex.cons h))
          · exact Or.inr (Or.inr (List.Lex.rel hba))

private lemma slt_trans {u v w : List α} (h1 : slt u v) (h2 : slt v w) : slt u w := by
  change Prod.Lex (· < ·) (List.Lex WellOrderingRel) (u.length, u) (v.length, v) at h1
  change Prod.Lex (· < ·) (List.Lex WellOrderingRel) (v.length, v) (w.length, w) at h2
  change Prod.Lex (· < ·) (List.Lex WellOrderingRel) (u.length, u) (w.length, w)
  rw [Prod.lex_def] at h1 h2 ⊢
  rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, listLex_wo_trans l1 l2⟩

private lemma slt_trich (u v : List α) : slt u v ∨ u = v ∨ slt v u := by
  rcases lt_trichotomy u.length v.length with h | h | h
  · exact Or.inl (List.Shortlex.of_length_lt h)
  · rcases listLex_wo_trich u v with hl | rfl | hl
    · exact Or.inl (List.Shortlex.of_lex h hl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (List.Shortlex.of_lex h.symm hl))
  · exact Or.inr (Or.inr (List.Shortlex.of_length_lt h))

private lemma slt_of_length_lt {u v : List α} (h : u.length < v.length) : slt u v :=
  List.Shortlex.of_length_lt h

private lemma length_le_of_not_slt {u v : List α} (h : ¬ slt v u) : u.length ≤ v.length := by
  by_contra hlt; push Not at hlt; exact h (slt_of_length_lt hlt)

private lemma coeff_mul_min_word {f g : WordSeries α} (hf0 : f.coeff [] = 1) (hg0 : g.coeff [] = 1)
    {u₀ : List α} (hu₀ : u₀ ≠ [])
    (hf : ∀ w, slt w u₀ → w ≠ [] → f.coeff w = 0)
    (hg : ∀ w, slt w u₀ → w ≠ [] → g.coeff w = 0) :
    (∀ w, slt w u₀ → w ≠ [] → (f * g).coeff w = 0) ∧
    (f * g).coeff u₀ = f.coeff u₀ + g.coeff u₀ := by
  have hsum : ∀ w : List α, ¬ slt u₀ w → w ≠ [] →
      (f * g).coeff w = f.coeff w + g.coeff w := by
    intro w hwle hwne
    rw [coeff_mul_eq_range]
    have hlen : 1 ≤ w.length := List.length_pos_of_ne_nil hwne
    rw [Finset.sum_eq_add 0 w.length (by omega)]
    · simp [hf0, hg0, add_comm]
    · rintro k hk ⟨h0, hwn⟩
      have hk_lt : k < w.length + 1 := Finset.mem_range.mp hk
      have hlen_take : (w.take k).length < w.length := by
        rw [List.length_take]; omega
      have htake_ne : w.take k ≠ [] := fun h => by
        have h1 : min k w.length = 0 := by
          simpa [List.length_take] using congrArg List.length h
        omega
      have htake_lt : slt (w.take k) u₀ := by
        have hw_len : w.length ≤ u₀.length := length_le_of_not_slt hwle
        exact slt_of_length_lt (by omega)
      rw [hf (w.take k) htake_lt htake_ne, zero_mul]
    · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
  refine ⟨fun w hw hwne => ?_, hsum u₀ (slt_irrefl u₀) hu₀⟩
  rw [hsum w (fun h => slt_irrefl w (slt_trans hw h)) hwne, hf w hw hwne, hg w hw hwne, add_zero]

private lemma coeff_conj_min_word {H Hinv f_plus : WordSeries α}
    (hH0 : H.coeff [] = 1) (hHinv0 : Hinv.coeff [] = 1) {u₀ w : List α}
    (hf : ∀ v, slt v u₀ → f_plus.coeff v = 0) (hwle : ¬ slt u₀ w) :
    (H * f_plus * Hinv).coeff w = open Classical in if w = u₀ then f_plus.coeff u₀ else 0 := by
  classical
  have hw_len : w.length ≤ u₀.length := length_le_of_not_slt hwle
  have hHf_zero : ∀ v : List α, slt v u₀ → (H * f_plus).coeff v = 0 := by
    intro v hv
    have hv_len : v.length ≤ u₀.length := length_le_of_not_slt (fun h => slt_irrefl v (slt_trans hv h))
    rw [coeff_mul_eq_range]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hlt : k < v.length + 1 := Finset.mem_range.mp hk
    by_cases hk0 : k = 0
    · subst hk0; simp [hf v hv]
    · have hdrop_lt : (v.drop k).length < u₀.length := by rw [List.length_drop]; omega
      rw [hf (v.drop k) (slt_of_length_lt hdrop_lt), mul_zero]
  split_ifs with hwu₀
  · subst hwu₀
    rw [coeff_mul_eq_range, Finset.sum_eq_single w.length]
    · simp only [List.take_length, List.drop_length, hHinv0, mul_one]
      rw [coeff_mul_eq_range, Finset.sum_eq_single 0]
      · simp [hH0]
      · intro k hk h0
        have hlt : k < w.length + 1 := Finset.mem_range.mp hk
        have hdrop_lt : (w.drop k).length < w.length := by rw [List.length_drop]; omega
        rw [hf (w.drop k) (slt_of_length_lt hdrop_lt), mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    · intro k hk hwn
      have hlt : k < w.length + 1 := Finset.mem_range.mp hk
      have htake_lt : (w.take k).length < w.length := by rw [List.length_take]; omega
      rw [hHf_zero (w.take k) (slt_of_length_lt htake_lt), zero_mul]
    · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
  · rw [coeff_mul_eq_range]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hlt : k < w.length + 1 := Finset.mem_range.mp hk
    by_cases hkn : k = w.length
    · subst hkn
      have hwf : slt w u₀ := by
        rcases slt_trich w u₀ with h | h | h
        · exact h
        · exact (hwu₀ h).elim
        · exact (hwle h).elim
      simp [hHf_zero w hwf]
    · have htake_lt : (w.take k).length < u₀.length := by rw [List.length_take]; omega
      rw [hHf_zero (w.take k) (slt_of_length_lt htake_lt), zero_mul]

/-- The Magnus bi-positive cone on `FreeGroup α`. -/
def magnusPos (g : FreeGroup α) : Prop :=
  ∃ u₀ : List α, u₀ ≠ [] ∧
    (∀ w, slt w u₀ → w ≠ [] → ((magnusHom g : WordSeries α)).coeff w = 0) ∧
    0 < ((magnusHom g : WordSeries α)).coeff u₀

lemma magnusPos_not_one : ¬ magnusPos (1 : FreeGroup α) := by
  rintro ⟨u₀, hu₀, _, hpos⟩
  simp only [map_one, Units.val_one, coeff_one, if_neg hu₀] at hpos
  exact lt_irrefl 0 hpos

lemma magnusPos_mul {g h : FreeGroup α} (hg : magnusPos g) (hh : magnusPos h) :
    magnusPos (g * h) := by
  rcases hg with ⟨u₁, hu₁, hmin₁, hpos₁⟩
  rcases hh with ⟨u₂, hu₂, hmin₂, hpos₂⟩
  have h1 := coeff_one_magnusHom g
  have h2 := coeff_one_magnusHom h
  rcases slt_trich u₁ u₂ with h12 | rfl | h21
  · obtain ⟨hmin, hval⟩ := coeff_mul_min_word h1 h2 hu₁ hmin₁
      (fun w hw hwne => hmin₂ w (slt_trans hw h12) hwne)
    refine ⟨u₁, hu₁, ?_, ?_⟩
    · simpa [map_mul] using hmin
    · rw [map_mul, Units.val_mul, hval, hmin₂ u₁ h12 hu₁, add_zero]; exact hpos₁
  · obtain ⟨hmin, hval⟩ := coeff_mul_min_word h1 h2 hu₁ hmin₁ hmin₂
    refine ⟨u₁, hu₁, ?_, ?_⟩
    · simpa [map_mul] using hmin
    · rw [map_mul, Units.val_mul, hval]; exact add_pos hpos₁ hpos₂
  · obtain ⟨hmin, hval⟩ := coeff_mul_min_word h1 h2 hu₂
      (fun w hw hwne => hmin₁ w (slt_trans hw h21) hwne) hmin₂
    refine ⟨u₂, hu₂, ?_, ?_⟩
    · simpa [map_mul] using hmin
    · rw [map_mul, Units.val_mul, hval, hmin₁ u₂ h21 hu₂, zero_add]; exact hpos₂

lemma magnusPos_conj (h : FreeGroup α) {g : FreeGroup α} (hg : magnusPos g) :
    magnusPos (h * g * h⁻¹) := by
  classical
  rcases hg with ⟨u₀, hu₀, hmin, hpos⟩
  let f_plus : WordSeries α := (magnusHom g : WordSeries α) - 1
  have hf_min : ∀ w, slt w u₀ → f_plus.coeff w = 0 := fun w hw => by
    by_cases hw0 : w = []
    · subst hw0; simp [f_plus, coeff_one_magnusHom g]
    · rw [coeff_sub, coeff_one, if_neg hw0, hmin w hw hw0, sub_zero]
  have hconj : (magnusHom (h * g * h⁻¹) : WordSeries α) =
      1 + (magnusHom h : WordSeries α) * f_plus * (magnusHom h⁻¹ : WordSeries α) := by
    have hHinv : (magnusHom h : WordSeries α) * (magnusHom h⁻¹ : WordSeries α) = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul,
      show (magnusHom g : WordSeries α) = 1 + f_plus by simp [f_plus],
      mul_add, mul_one, add_mul, hHinv]
  refine ⟨u₀, hu₀, fun w hw hwne => ?_, ?_⟩
  · rw [hconj, coeff_add, coeff_one, if_neg hwne, zero_add,
      coeff_conj_min_word (coeff_one_magnusHom h) (coeff_one_magnusHom h⁻¹) hf_min
        (fun hlt => slt_irrefl w (slt_trans hw hlt)),
      if_neg (fun heq : w = u₀ => slt_irrefl u₀ (heq ▸ hw))]
  · rw [hconj, coeff_add, coeff_one, if_neg hu₀, zero_add,
      coeff_conj_min_word (coeff_one_magnusHom h) (coeff_one_magnusHom h⁻¹) hf_min
        (slt_irrefl u₀),
      if_pos rfl]
    simpa [f_plus, hu₀] using hpos

lemma magnusPos_trich (g : FreeGroup α) : g = 1 ∨ magnusPos g ∨ magnusPos g⁻¹ := by
  by_cases hg1 : g = 1
  · exact Or.inl hg1
  · right
    let S : Set (List α) := {w | w ≠ [] ∧ ((magnusHom g : WordSeries α)).coeff w ≠ 0}
    have hSne : S.Nonempty := by
      by_contra hS
      rw [Set.not_nonempty_iff_eq_empty] at hS
      apply hg1
      apply magnusHom_injective
      apply Units.ext
      ext w
      rw [map_one, Units.val_one, coeff_one]
      split_ifs with hw0
      · subst hw0; exact coeff_one_magnusHom g
      · by_contra hne0
        have hwS : w ∈ S := ⟨hw0, hne0⟩
        rw [hS] at hwS; exact hwS
    let u₀ : List α := slt_wf.min S hSne
    have hu₀_mem : u₀ ∈ S := slt_wf.min_mem S hSne
    have hu₀_min : ∀ w, slt w u₀ → w ≠ [] → ((magnusHom g : WordSeries α)).coeff w = 0 :=
      fun w hw hwne => by_contra fun hne0 => slt_wf.not_lt_min S ⟨hwne, hne0⟩ hw
    -- Same minimal vanishing holds for `g⁻¹`
    have hinv_min : ∀ w, slt w u₀ → w ≠ [] → ((magnusHom g⁻¹ : WordSeries α)).coeff w = 0 := by
      intro w
      induction w using slt_wf.induction with
      | h w ih =>
        intro hwlt hwne
        have hprod0 : ((magnusHom g : WordSeries α) * (magnusHom g⁻¹ : WordSeries α)).coeff w = 0 := by
          rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, coeff_one,
            if_neg hwne]
        rw [coeff_mul_eq_range, Finset.sum_eq_single 0] at hprod0
        · simpa [coeff_one_magnusHom g] using hprod0
        · intro k hk hk0
          have hlt : k < w.length + 1 := Finset.mem_range.mp hk
          by_cases hkw : k = w.length
          · subst hkw; simp [hu₀_min w hwlt hwne]
          · have hdrop_lt : (w.drop k).length < w.length := by rw [List.length_drop]; omega
            have hdrop_ne : w.drop k ≠ [] := fun h => by
              have := congrArg List.length h; rw [List.length_drop] at this; simp at this; omega
            have hslt : slt (w.drop k) w := slt_of_length_lt hdrop_lt
            rw [ih (w.drop k) hslt (slt_trans hslt hwlt) hdrop_ne, mul_zero]
        · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    obtain ⟨_, hval⟩ := coeff_mul_min_word (coeff_one_magnusHom g) (coeff_one_magnusHom g⁻¹)
      hu₀_mem.1 hu₀_min hinv_min
    have hprod_u₀ : ((magnusHom g : WordSeries α) * (magnusHom g⁻¹ : WordSeries α)).coeff u₀ = 0 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, coeff_one,
        if_neg hu₀_mem.1]
    have hsum0 : ((magnusHom g : WordSeries α)).coeff u₀ +
        ((magnusHom g⁻¹ : WordSeries α)).coeff u₀ = 0 := hval.symm.trans hprod_u₀
    rcases lt_trichotomy 0 (((magnusHom g : WordSeries α)).coeff u₀) with hpos | heq0 | hneg
    · exact Or.inl ⟨u₀, hu₀_mem.1, hu₀_min, hpos⟩
    · exact (hu₀_mem.2 heq0.symm).elim
    · exact Or.inr ⟨u₀, hu₀_mem.1, hinv_min, by omega⟩

end WordSeries

/-- Type synonym for `FreeGroup α` equipped with the Magnus bi-invariant linear order. -/
def OrderedFreeGroup (α : Type*) : Type _ := FreeGroup α

namespace OrderedFreeGroup

variable {α : Type*}

instance : Group (OrderedFreeGroup α) := inferInstanceAs (Group (FreeGroup α))

/-- Equivalence with `FreeGroup α`. -/
def equiv : OrderedFreeGroup α ≃* FreeGroup α := MulEquiv.refl (FreeGroup α)

noncomputable instance instLinearOrder : LinearOrder (OrderedFreeGroup α) := by
  classical
  let lt : OrderedFreeGroup α → OrderedFreeGroup α → Prop :=
    fun g h => WordSeries.magnusPos ((equiv g)⁻¹ * equiv h)
  have hlt_irrefl : ∀ g, ¬ lt g g := fun g => by
    simp only [lt, inv_mul_cancel]; exact WordSeries.magnusPos_not_one
  have hlt_trans : ∀ a b c, lt a b → lt b c → lt a c := fun a b c hab hbc => by
    have h := WordSeries.magnusPos_mul hab hbc
    have heq : ((equiv a)⁻¹ * equiv b) * ((equiv b)⁻¹ * equiv c) = (equiv a)⁻¹ * equiv c := by
      rw [mul_assoc, ← mul_assoc (equiv b), mul_inv_cancel, one_mul]
    rw [heq] at h
    exact h
  have hlt_trich : ∀ a b, lt a b ∨ a = b ∨ lt b a := fun a b => by
    rcases WordSeries.magnusPos_trich ((equiv a)⁻¹ * equiv b) with h | h | h
    · exact Or.inr (Or.inl (equiv.injective (inv_mul_eq_one.mp h)))
    · exact Or.inl h
    · have heq : ((equiv a)⁻¹ * equiv b)⁻¹ = (equiv b)⁻¹ * equiv a := by simp
      rw [heq] at h
      exact Or.inr (Or.inr h)
  let le : OrderedFreeGroup α → OrderedFreeGroup α → Prop := fun a b => lt a b ∨ a = b
  exact
    { le := le
      lt := lt
      le_refl := fun a => Or.inr rfl
      le_trans := fun a b c hab hbc => by
        rcases hab with hab | rfl
        · rcases hbc with hbc | rfl
          · exact Or.inl (hlt_trans a b c hab hbc)
          · exact Or.inl hab
        · exact hbc
      le_antisymm := fun a b hab hba => by
        rcases hab with hab | rfl
        · rcases hba with hba | rfl
          · exact (hlt_irrefl a (hlt_trans a b a hab hba)).elim
          · rfl
        · rfl
      le_total := fun a b => by
        rcases hlt_trich a b with h | rfl | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inl h)
      lt_iff_le_not_ge := fun a b => by
        constructor
        · intro h
          refine ⟨Or.inl h, ?_⟩
          rintro (hba | rfl)
          · exact hlt_irrefl a (hlt_trans a b a h hba)
          · exact hlt_irrefl _ h
        · rintro ⟨h | rfl, hnot⟩
          · exact h
          · exact (hnot (Or.inr rfl)).elim
      toDecidableLE := Classical.decRel le }

instance instMulLeftStrictMono : MulLeftStrictMono (OrderedFreeGroup α) where
  elim g a b hab := by
    change WordSeries.magnusPos ((equiv a)⁻¹ * equiv b) at hab
    change WordSeries.magnusPos ((equiv (g * a))⁻¹ * equiv (g * b))
    have heq : (equiv (g * a))⁻¹ * equiv (g * b) = (equiv a)⁻¹ * equiv b := by
      simp [map_mul, mul_assoc]
    rw [heq]; exact hab

instance instMulRightStrictMono : MulRightStrictMono (OrderedFreeGroup α) where
  elim g a b hab := by
    change WordSeries.magnusPos ((equiv a)⁻¹ * equiv b) at hab
    change WordSeries.magnusPos ((equiv (a * g))⁻¹ * equiv (b * g))
    have hconj := WordSeries.magnusPos_conj (equiv g)⁻¹ hab
    have heq : (equiv (a * g))⁻¹ * equiv (b * g) =
        (equiv g)⁻¹ * ((equiv a)⁻¹ * equiv b) * ((equiv g)⁻¹)⁻¹ := by
      simp [map_mul, mul_assoc]
    rw [heq]; exact hconj

end OrderedFreeGroup

end Magnus

/-! ### Part 3: Malcev–Neumann Division Ring `MNSeries K G` -/

section MalcevNeumann

/-- Malcev–Neumann formal power series over a field `K` and a bi-ordered group `G`. -/
structure MNSeries (K G : Type*) [Field K] [Group G] [LinearOrder G] where
  coeff : G → K
  isWF_support : (Function.support coeff).IsWF

namespace MNSeries

variable {K G : Type*} [Field K] [Group G] [LinearOrder G]
  [MulLeftStrictMono G] [MulRightStrictMono G]

private lemma bi_mul_le_left {a b : G} (h : a ≤ b) (c : G) : c * a ≤ c * b := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact le_of_lt (mul_lt_mul_right hlt c)
  · exact le_refl _

private lemma bi_mul_le_right {a b : G} (h : a ≤ b) (c : G) : a * c ≤ b * c := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact le_of_lt (mul_lt_mul_left hlt c)
  · exact le_refl _

private lemma bi_mul_le_mul {a b c d : G} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  (bi_mul_le_right h1 c).trans (bi_mul_le_left h2 b)

@[ext]
lemma ext {f g : MNSeries K G} (h : ∀ x, f.coeff x = g.coeff x) : f = g := by
  cases f; cases g; congr; exact funext h

lemma isPWO_support (f : MNSeries K G) : (Function.support f.coeff).IsPWO :=
  f.isWF_support.isPWO

noncomputable instance : Zero (MNSeries K G) :=
  ⟨⟨0, by simp [Function.support_zero]⟩⟩

noncomputable instance : Add (MNSeries K G) :=
  ⟨fun f g => ⟨f.coeff + g.coeff,
    (f.isWF_support.union g.isWF_support).mono (Function.support_add _ _)⟩⟩

noncomputable instance : Neg (MNSeries K G) :=
  ⟨fun f => ⟨-f.coeff, by simpa [Function.support_neg] using f.isWF_support⟩⟩

noncomputable def single (g : G) (c : K) : MNSeries K G :=
  ⟨by classical exact fun x => if x = g then c else 0,
    (Set.finite_singleton g).isWF.mono (by
      intro x hx
      simp only [Function.mem_support, Set.mem_singleton_iff] at hx ⊢
      by_contra hne; exact hx (if_neg hne))⟩

@[simp] lemma coeff_zero (x : G) : (0 : MNSeries K G).coeff x = 0 := rfl
@[simp] lemma coeff_add (f g : MNSeries K G) (x : G) :
    (f + g).coeff x = f.coeff x + g.coeff x := rfl
@[simp] lemma coeff_neg (f : MNSeries K G) (x : G) : (-f).coeff x = -f.coeff x := rfl

lemma coeff_single (g : G) (c : K) (x : G) :
    (single g c).coeff x = by classical exact if x = g then c else 0 := rfl

noncomputable instance : One (MNSeries K G) := ⟨single 1 1⟩

noncomputable instance : AddCommGroup (MNSeries K G) where
  add_assoc a b c := by ext x; exact add_assoc _ _ _
  zero_add a := by ext x; exact zero_add _
  add_zero a := by ext x; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact neg_add_cancel _
  add_comm a b := by ext x; exact add_comm _ _

@[simp] lemma coeff_sub (f g : MNSeries K G) (x : G) :
    (f - g).coeff x = f.coeff x - g.coeff x := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, sub_eq_add_neg]

/-- The antidiagonal `{(a, b) ∈ s × t | a * b = x}` is finite when `s` and `t` are well-ordered. -/
lemma finite_mulAntidiag {s t : Set G} (hs : s.IsWF) (ht : t.IsWF) (x : G) :
    ({p : G × G | p.1 ∈ s ∧ p.2 ∈ t ∧ p.1 * p.2 = x}).Finite := by
  by_contra hinf
  let A : Set G := {a : G | a ∈ s ∧ a⁻¹ * x ∈ t}
  have hA_inf : A.Infinite := by
    intro hfin
    apply hinf
    refine (hfin.image (fun a => (a, a⁻¹ * x))).subset ?_
    rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    refine ⟨a, ⟨ha, ?_⟩, Prod.ext rfl ?_⟩
    · exact (eq_inv_mul_of_mul_eq hab) ▸ hb
    · exact (eq_inv_mul_of_mul_eq hab).symm
  let e : ℕ ↪ A := hA_inf.natEmbedding
  let f : ℕ → G := fun k => (e k).1
  have hf_inj : Function.Injective f := fun i j hij => e.injective (Subtype.ext hij)
  have hf_mem : ∀ k, f k ∈ s := fun k => (e k).2.1
  obtain ⟨φ, hφ_mono⟩ := hs.isPWO.exists_monotone_subseq hf_mem
  have hstrict : StrictMono (f ∘ φ) :=
    hφ_mono.strictMono_of_injective (hf_inj.comp φ.injective)
  have hanti : StrictAnti (fun k => (f (φ k))⁻¹ * x) := by
    intro i j hij
    have hlt : f (φ i) < f (φ j) := hstrict hij
    have hinv : (f (φ j))⁻¹ < (f (φ i))⁻¹ := by
      have h1 := mul_lt_mul_right hlt (f (φ i))⁻¹
      rw [inv_mul_cancel] at h1
      have h2 := mul_lt_mul_left h1 (f (φ j))⁻¹
      simpa [mul_assoc] using h2
    exact mul_lt_mul_left hinv x
  have hmem_t : ∀ k, (f (φ k))⁻¹ * x ∈ t := fun k => (e (φ k)).2.2
  exact (Set.isWF_iff_no_descending_seq.mp ht) _ hanti hmem_t

/-- Pointwise product of two well-ordered sets is well-ordered. -/
lemma isWF_mul {s t : Set G} (hs : s.IsWF) (ht : t.IsWF) :
    ({z : G | ∃ a ∈ s, ∃ b ∈ t, a * b = z}).IsWF := by
  have hprod : (s ×ˢ t).IsPWO := hs.isPWO.prod ht.isPWO
  have hmono : Monotone (fun p : G × G => p.1 * p.2) := fun p q hpq =>
    bi_mul_le_mul hpq.1 hpq.2
  have him : ((fun p : G × G => p.1 * p.2) '' (s ×ˢ t)).IsPWO :=
    hprod.image_of_monotone hmono
  have heq : (fun p : G × G => p.1 * p.2) '' (s ×ˢ t) = {z : G | ∃ a ∈ s, ∃ b ∈ t, a * b = z} := by
    ext x
    simp only [Set.mem_image, Set.mem_prod, Prod.exists, Set.mem_setOf_eq]
    exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hab⟩ => ⟨a, ha, b, hb, hab⟩,
      fun ⟨a, ha, b, hb, hab⟩ => ⟨a, b, ⟨ha, hb⟩, hab⟩⟩
  rw [← heq]
  exact him.isWF

/-- Convolution multiplication on `MNSeries K G`. -/
noncomputable def mul (f g : MNSeries K G) : MNSeries K G where
  coeff x :=
    ∑ p ∈ (finite_mulAntidiag f.isWF_support g.isWF_support x).toFinset,
      f.coeff p.1 * g.coeff p.2
  isWF_support := by
    refine (isWF_mul f.isWF_support g.isWF_support).mono ?_
    intro x hx
    simp only [Function.mem_support] at hx
    obtain ⟨p, hp, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    rw [Set.Finite.mem_toFinset] at hp
    exact ⟨p.1, hp.1, p.2, hp.2.1, hp.2.2⟩

noncomputable instance : Mul (MNSeries K G) := ⟨mul⟩

lemma coeff_mul (f g : MNSeries K G) (x : G) :
    (f * g).coeff x =
      ∑ p ∈ (finite_mulAntidiag f.isWF_support g.isWF_support x).toFinset,
        f.coeff p.1 * g.coeff p.2 := rfl

lemma coeff_mul_eq_sum_of_subset (f g : MNSeries K G) (x : G)
    {S : Finset (G × G)}
    (hsub : ∀ a b, f.coeff a ≠ 0 → g.coeff b ≠ 0 → a * b = x → (a, b) ∈ S)
    (hmul : ∀ p ∈ S, p.1 * p.2 = x) :
    (f * g).coeff x = ∑ p ∈ S, f.coeff p.1 * g.coeff p.2 := by
  rw [coeff_mul]
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    rw [Set.Finite.mem_toFinset] at hp
    exact hsub p.1 p.2 hp.1 hp.2.1 hp.2.2
  · intro p hp
    rw [Finset.mem_sdiff, Set.Finite.mem_toFinset] at hp
    by_cases hf : f.coeff p.1 = 0
    · rw [hf, zero_mul]
    · by_cases hg : g.coeff p.2 = 0
      · rw [hg, mul_zero]
      · exact (hp.2 ⟨hf, hg, hmul p hp.1⟩).elim

lemma coeff_single_mul (a : G) (c : K) (f : MNSeries K G) (x : G) :
    (single a c * f).coeff x = c * f.coeff (a⁻¹ * x) := by
  classical
  let S : Finset (G × G) := {(a, a⁻¹ * x)}
  rw [coeff_mul_eq_sum_of_subset (single a c) f x (S := S)]
  · simp [S, coeff_single]
  · intro u v hu _ huv
    have hua : u = a := by
      simp only [coeff_single] at hu
      by_contra hne; exact hu (if_neg hne)
    subst hua
    simp [S, eq_inv_mul_of_mul_eq huv]
  · intro p hp
    have := Finset.mem_singleton.mp hp
    subst this
    simp

lemma coeff_mul_single (f : MNSeries K G) (b : G) (c : K) (x : G) :
    (f * single b c).coeff x = f.coeff (x * b⁻¹) * c := by
  classical
  let S : Finset (G × G) := {(x * b⁻¹, b)}
  rw [coeff_mul_eq_sum_of_subset f (single b c) x (S := S)]
  · simp [S, coeff_single]
  · intro u v _ hv huv
    have hvb : v = b := by
      simp only [coeff_single] at hv
      by_contra hne; exact hv (if_neg hne)
    subst hvb
    simp [S, eq_mul_inv_of_mul_eq huv]
  · intro p hp
    have := Finset.mem_singleton.mp hp
    subst this
    simp

lemma single_mul_single (a b : G) (c d : K) :
    single a c * single b d = single (a * b) (c * d) := by
  classical
  ext x
  rw [coeff_single_mul, coeff_single, coeff_single]
  by_cases hx : x = a * b
  · subst hx; simp
  · have hne : a⁻¹ * x ≠ b := fun h => hx (eq_mul_of_inv_mul_eq h)
    simp [hx, hne]

lemma one_mul' (f : MNSeries K G) : 1 * f = f := by
  ext x; change (single 1 1 * f).coeff x = f.coeff x
  rw [coeff_single_mul, inv_one, one_mul, one_mul]

lemma mul_one' (f : MNSeries K G) : f * 1 = f := by
  ext x; change (f * single 1 1).coeff x = f.coeff x
  rw [coeff_mul_single, inv_one, mul_one, mul_one]

lemma zero_mul' (f : MNSeries K G) : 0 * f = 0 := by
  ext x; rw [coeff_mul]; exact Finset.sum_eq_zero fun _ _ => by simp

lemma mul_zero' (f : MNSeries K G) : f * 0 = 0 := by
  ext x; rw [coeff_mul]; exact Finset.sum_eq_zero fun _ _ => by simp

lemma left_distrib' (f g h : MNSeries K G) : f * (g + h) = f * g + f * h := by
  classical
  ext x
  let S := (finite_mulAntidiag f.isWF_support (g.isWF_support.union h.isWF_support) x).toFinset
  have h1 : (f * (g + h)).coeff x = ∑ p ∈ S, f.coeff p.1 * (g.coeff p.2 + h.coeff p.2) :=
    coeff_mul_eq_sum_of_subset f (g + h) x
      (fun a b ha hbc hab => by
        rw [Set.Finite.mem_toFinset]
        exact ⟨ha, Function.support_add g.coeff h.coeff hbc, hab⟩)
      (fun p hp => (Set.Finite.mem_toFinset _ |>.mp hp).2.2)
  have h2 : (f * g).coeff x = ∑ p ∈ S, f.coeff p.1 * g.coeff p.2 :=
    coeff_mul_eq_sum_of_subset f g x
      (fun a b ha hb hab => by
        rw [Set.Finite.mem_toFinset]; exact ⟨ha, Or.inl hb, hab⟩)
      (fun p hp => (Set.Finite.mem_toFinset _ |>.mp hp).2.2)
  have h3 : (f * h).coeff x = ∑ p ∈ S, f.coeff p.1 * h.coeff p.2 :=
    coeff_mul_eq_sum_of_subset f h x
      (fun a b ha hb hab => by
        rw [Set.Finite.mem_toFinset]; exact ⟨ha, Or.inr hb, hab⟩)
      (fun p hp => (Set.Finite.mem_toFinset _ |>.mp hp).2.2)
  rw [coeff_add, h1, h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _

lemma right_distrib' (f g h : MNSeries K G) : (f + g) * h = f * h + g * h := by
  classical
  ext x
  let S := (finite_mulAntidiag (f.isWF_support.union g.isWF_support) h.isWF_support x).toFinset
  have h1 : ((f + g) * h).coeff x = ∑ p ∈ S, (f.coeff p.1 + g.coeff p.1) * h.coeff p.2 :=
    coeff_mul_eq_sum_of_subset (f + g) h x
      (fun a b hab hc hmul => by
        rw [Set.Finite.mem_toFinset]
        exact ⟨Function.support_add f.coeff g.coeff hab, hc, hmul⟩)
      (fun p hp => (Set.Finite.mem_toFinset _ |>.mp hp).2.2)
  have h2 : (f * h).coeff x = ∑ p ∈ S, f.coeff p.1 * h.coeff p.2 :=
    coeff_mul_eq_sum_of_subset f h x
      (fun a b ha hb hab => by
        rw [Set.Finite.mem_toFinset]; exact ⟨Or.inl ha, hb, hab⟩)
      (fun p hp => (Set.Finite.mem_toFinset _ |>.mp hp).2.2)
  have h3 : (g * h).coeff x = ∑ p ∈ S, g.coeff p.1 * h.coeff p.2 :=
    coeff_mul_eq_sum_of_subset g h x
      (fun a b ha hb hab => by
        rw [Set.Finite.mem_toFinset]; exact ⟨Or.inr ha, hb, hab⟩)
      (fun p hp => (Set.Finite.mem_toFinset _ |>.mp hp).2.2)
  rw [coeff_add, h1, h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => add_mul _ _ _

lemma mul_assoc' (f g h : MNSeries K G) : f * g * h = f * (g * h) := by
  classical
  ext x
  let sf := Function.support f.coeff
  let sg := Function.support g.coeff
  let sh := Function.support h.coeff
  have hsf := f.isWF_support
  have hsg := g.isWF_support
  have hsh := h.isWF_support
  have hfinT : ({t : G × G × G | t.1 ∈ sf ∧ t.2.1 ∈ sg ∧ t.2.2 ∈ sh ∧
      t.1 * t.2.1 * t.2.2 = x}).Finite := by
    have h1 := finite_mulAntidiag (isWF_mul hsf hsg) hsh x
    have h2 : ∀ u : G, ({p : G × G | p.1 ∈ sf ∧ p.2 ∈ sg ∧ p.1 * p.2 = u}).Finite :=
      fun u => finite_mulAntidiag hsf hsg u
    refine (h1.biUnion fun p _ => (h2 p.1).image fun q => (q.1, q.2, p.2)).subset ?_
    rintro ⟨a, b, c⟩ ⟨ha, hb, hc, habc⟩
    refine Set.mem_biUnion (x := (a * b, c)) ⟨⟨a, ha, b, hb, rfl⟩, hc, habc⟩ ?_
    exact ⟨(a, b), ⟨ha, hb, rfl⟩, rfl⟩
  let T := hfinT.toFinset
  have hlhs : ((f * g) * h).coeff x = ∑ t ∈ T, f.coeff t.1 * g.coeff t.2.1 * h.coeff t.2.2 := by
    let S1 := (finite_mulAntidiag (isWF_mul hsf hsg) hsh x).toFinset
    rw [coeff_mul_eq_sum_of_subset (f * g) h x (S := S1)]
    · have hinner : ∀ p ∈ S1, (f * g).coeff p.1 * h.coeff p.2 =
          ∑ q ∈ (finite_mulAntidiag hsf hsg p.1).toFinset,
            f.coeff q.1 * g.coeff q.2 * h.coeff p.2 := fun p _ => by
        rw [coeff_mul, Finset.sum_mul]
      rw [Finset.sum_congr rfl hinner]
      rw [← Finset.sum_sigma (s := S1) (t := fun p => (finite_mulAntidiag hsf hsg p.1).toFinset)
        (f := fun s => f.coeff s.2.1 * g.coeff s.2.2 * h.coeff s.1.2)]
      refine Finset.sum_bij (fun s _ => (s.2.1, s.2.2, s.1.2)) ?_ ?_ ?_ ?_
      · rintro ⟨⟨u, c⟩, ⟨a, b⟩⟩ hs
        simp only [Finset.mem_sigma, S1, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hs
        rw [Set.Finite.mem_toFinset]
        exact ⟨hs.2.1, hs.2.2.1, hs.1.2.1, by rw [hs.2.2.2, hs.1.2.2]⟩
      · rintro ⟨⟨u₁, c₁⟩, ⟨a₁, b₁⟩⟩ hs₁ ⟨⟨u₂, c₂⟩, ⟨a₂, b₂⟩⟩ hs₂ heq
        simp only [Prod.mk.injEq] at heq
        simp only [Finset.mem_sigma, S1, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hs₁ hs₂
        rcases heq with ⟨rfl, rfl, rfl⟩
        have hu : u₁ = u₂ := hs₁.2.2.2.symm.trans hs₂.2.2.2
        subst hu; rfl
      · rintro ⟨a, b, c⟩ ht
        rw [Set.Finite.mem_toFinset] at ht
        refine ⟨⟨(a * b, c), (a, b)⟩, ?_, rfl⟩
        rw [Finset.mem_sigma]
        refine ⟨(Set.Finite.mem_toFinset _).mpr ⟨⟨a, ht.1, b, ht.2.1, rfl⟩, ht.2.2.1, ht.2.2.2⟩,
          (Set.Finite.mem_toFinset _).mpr ⟨ht.1, ht.2.1, rfl⟩⟩
      · intro _ _; rfl
    · intro u c hfg hc huc
      rw [Set.Finite.mem_toFinset]
      refine ⟨?_, hc, huc⟩
      obtain ⟨q, hq, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hfg
      rw [Set.Finite.mem_toFinset] at hq
      exact ⟨q.1, hq.1, q.2, hq.2.1, hq.2.2⟩
    · intro p hp; exact (Set.Finite.mem_toFinset _ |>.mp hp).2.2
  have hrhs : (f * (g * h)).coeff x = ∑ t ∈ T, f.coeff t.1 * (g.coeff t.2.1 * h.coeff t.2.2) := by
    let S2 := (finite_mulAntidiag hsf (isWF_mul hsg hsh) x).toFinset
    rw [coeff_mul_eq_sum_of_subset f (g * h) x (S := S2)]
    · have hinner : ∀ p ∈ S2, f.coeff p.1 * (g * h).coeff p.2 =
          ∑ q ∈ (finite_mulAntidiag hsg hsh p.2).toFinset,
            f.coeff p.1 * (g.coeff q.1 * h.coeff q.2) := fun p _ => by
        rw [coeff_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl hinner]
      rw [← Finset.sum_sigma (s := S2) (t := fun p => (finite_mulAntidiag hsg hsh p.2).toFinset)
        (f := fun s => f.coeff s.1.1 * (g.coeff s.2.1 * h.coeff s.2.2))]
      refine Finset.sum_bij (fun s _ => (s.1.1, s.2.1, s.2.2)) ?_ ?_ ?_ ?_
      · rintro ⟨⟨a, v⟩, ⟨b, c⟩⟩ hs
        simp only [Finset.mem_sigma, S2, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hs
        rw [Set.Finite.mem_toFinset]
        exact ⟨hs.1.1, hs.2.1, hs.2.2.1, by rw [mul_assoc, hs.2.2.2, hs.1.2.2]⟩
      · rintro ⟨⟨a₁, v₁⟩, ⟨b₁, c₁⟩⟩ hs₁ ⟨⟨a₂, v₂⟩, ⟨b₂, c₂⟩⟩ hs₂ heq
        simp only [Prod.mk.injEq] at heq
        simp only [Finset.mem_sigma, S2, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hs₁ hs₂
        rcases heq with ⟨rfl, rfl, rfl⟩
        have hv : v₁ = v₂ := hs₁.2.2.2.symm.trans hs₂.2.2.2
        subst hv; rfl
      · rintro ⟨a, b, c⟩ ht
        rw [Set.Finite.mem_toFinset] at ht
        refine ⟨⟨(a, b * c), (b, c)⟩, ?_, rfl⟩
        rw [Finset.mem_sigma]
        refine ⟨(Set.Finite.mem_toFinset _).mpr ⟨ht.1, ⟨b, ht.2.1, c, ht.2.2.1, rfl⟩,
            by rw [← mul_assoc, ht.2.2.2]⟩,
          (Set.Finite.mem_toFinset _).mpr ⟨ht.2.1, ht.2.2.1, rfl⟩⟩
      · intro _ _; rfl
    · intro a v ha hgh hav
      rw [Set.Finite.mem_toFinset]
      refine ⟨ha, ?_, hav⟩
      obtain ⟨q, hq, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hgh
      rw [Set.Finite.mem_toFinset] at hq
      exact ⟨q.1, hq.1, q.2, hq.2.1, hq.2.2⟩
    · intro p hp; exact (Set.Finite.mem_toFinset _ |>.mp hp).2.2
  rw [hlhs, hrhs]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

section DivisionRingBuild

noncomputable local instance instRing : Ring (MNSeries K G) where
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  zero_mul := zero_mul'
  mul_zero := mul_zero'

instance instNontrivial : Nontrivial (MNSeries K G) :=
  ⟨⟨1, 0, fun h => by
    have := congrArg (fun f : MNSeries K G => f.coeff 1) h
    simp [show (1 : MNSeries K G) = single 1 1 from rfl, coeff_single] at this⟩⟩

/-! ### Part 4: Neumann's Lemma and `DivisionRing (MNSeries K G)` -/

private lemma one_le_list_prod {l : List G} (h : ∀ x ∈ l, (1 : G) ≤ x) : (1 : G) ≤ l.prod := by
  induction l with
  | nil => exact le_refl 1
  | cons a l ih =>
    have ha : (1 : G) ≤ a := h a List.mem_cons_self
    have hl : (1 : G) ≤ l.prod := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simpa [List.prod_cons] using bi_mul_le_mul ha hl

private lemma sublistForall₂_prod_le {l₁ l₂ : List G}
    (hsub : List.SublistForall₂ (· ≤ ·) l₁ l₂) (hpos : ∀ x ∈ l₂, (1 : G) ≤ x) :
    l₁.prod ≤ l₂.prod := by
  induction hsub with
  | nil => simpa using one_le_list_prod hpos
  | @cons_right b l₁ l₂ _ ih =>
    have hb : 1 ≤ b := hpos b List.mem_cons_self
    have htl : l₁.prod ≤ l₂.prod := ih (fun x hx => hpos x (List.mem_cons_of_mem b hx))
    simpa [List.prod_cons] using bi_mul_le_mul hb htl
  | @cons a b l₁ l₂ hab _ ih =>
    have htl : l₁.prod ≤ l₂.prod := ih (fun x hx => hpos x (List.mem_cons_of_mem b hx))
    simpa [List.prod_cons] using bi_mul_le_mul hab htl

private lemma sublistForall₂_prod_lt {l₁ l₂ : List G}
    (hsub : List.SublistForall₂ (· ≤ ·) l₁ l₂)
    (hlt : l₁.length < l₂.length) (hpos : ∀ x ∈ l₂, (1 : G) < x) : l₁.prod < l₂.prod := by
  induction hsub with
  | @nil l₂ =>
    cases l₂ with
    | nil => simp at hlt
    | cons b l₂ =>
      have hb : (1 : G) < b := hpos b List.mem_cons_self
      have htl : (1 : G) ≤ l₂.prod :=
        one_le_list_prod (fun x hx => le_of_lt (hpos x (List.mem_cons_of_mem b hx)))
      simpa [List.prod_cons] using lt_of_lt_of_le hb (by simpa using bi_mul_le_left htl b)
  | @cons_right b l₁ l₂ h _ =>
    have hb : 1 < b := hpos b List.mem_cons_self
    have htl : l₁.prod ≤ l₂.prod :=
      sublistForall₂_prod_le h (fun x hx => le_of_lt (hpos x (List.mem_cons_of_mem b hx)))
    have h1 : l₁.prod < b * l₁.prod := by simpa using mul_lt_mul_left hb l₁.prod
    exact lt_of_lt_of_le h1 (bi_mul_le_left htl b)
  | @cons a b l₁ l₂ hab _ ih =>
    simp only [List.length_cons] at hlt
    have htl : l₁.prod < l₂.prod :=
      ih (by omega) (fun x hx => hpos x (List.mem_cons_of_mem b hx))
    have h1 : a * l₁.prod < a * l₂.prod := mul_lt_mul_right htl a
    exact lt_of_lt_of_le h1 (bi_mul_le_right hab l₂.prod)

/-- Noncommutative Neumann's Lemma (Part 1): submonoid closure of a well-ordered set of
elements `≥ 1` is well-ordered. -/
lemma isWF_submonoid_closure {S : Set G}
    (hpos : ∀ x ∈ S, (1 : G) ≤ x) (hS : S.IsWF) :
    (Submonoid.closure S : Set G).IsWF := by
  rw [Submonoid.closure_eq_image_prod]
  have hPWO : ({L : List G | ∀ x ∈ L, x ∈ S}).PartiallyWellOrderedOn (List.SublistForall₂ (· ≤ ·)) :=
    hS.isPWO.partiallyWellOrderedOn_sublistForall₂ (· ≤ ·)
  have himPWO : (List.prod '' {L : List G | ∀ x ∈ L, x ∈ S}).IsPWO := by
    rw [Set.IsPWO, Set.partiallyWellOrderedOn_iff_exists_lt]
    rintro f hf
    choose L hL_mem hL_prod using hf
    obtain ⟨i, j, hij, hsub⟩ := hPWO.exists_lt hL_mem
    refine ⟨i, j, hij, ?_⟩
    rw [← hL_prod i, ← hL_prod j]
    exact sublistForall₂_prod_le hsub (fun x hx => hpos x (hL_mem j x hx))
  exact himPWO.isWF

lemma exists_list_of_pow_coeff_ne_zero (h : MNSeries K G) (n : ℕ) :
    ∀ (x : G), (h ^ n).coeff x ≠ 0 →
      ∃ L : List G, L.length = n ∧ (∀ a ∈ L, a ∈ Function.support h.coeff) ∧ L.prod = x := by
  induction n with
  | zero =>
    intro x hx
    have hx1 : x = 1 := by
      simp only [pow_zero] at hx
      change (single (1 : G) (1 : K)).coeff x ≠ 0 at hx
      simp only [coeff_single] at hx
      by_contra hne; exact hx (if_neg hne)
    exact ⟨[], rfl, (fun _ h => by cases h), hx1.symm⟩
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    obtain ⟨p, hp, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    rw [Set.Finite.mem_toFinset] at hp
    obtain ⟨L, hlen, hmem, hprod⟩ := ih p.1 hp.1
    refine ⟨L ++ [p.2], by simp [hlen], ?_, by simp [hprod, hp.2.2]⟩
    intro a ha
    rcases List.mem_append.mp ha with ha' | ha'
    · exact hmem a ha'
    · exact (List.mem_singleton.mp ha') ▸ hp.2.1

/-- Noncommutative Neumann's Lemma (Part 2): if `supp h ⊆ {g | 1 < g}`, then every `x : G`
lies in `supp (h ^ n)` for only finitely many `n : ℕ`. -/
lemma finite_pow_support {h : MNSeries K G}
    (hpos : ∀ g ∈ Function.support h.coeff, (1 : G) < g) (x : G) :
    ({n : ℕ | (h ^ n).coeff x ≠ 0}).Finite := by
  by_contra hinf
  have hinf' : Set.Infinite {n : ℕ | (h ^ n).coeff x ≠ 0} := hinf
  let e : ℕ ↪ {n : ℕ | (h ^ n).coeff x ≠ 0} := hinf'.natEmbedding
  have hmono_ex : ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i, (h ^ (k i)).coeff x ≠ 0 := by
    let f : ℕ → ℕ := fun i => (e i).1
    have hf_inj : Function.Injective f := fun i j hij => e.injective (Subtype.ext hij)
    obtain ⟨φ, hφ⟩ := (Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set ℕ)).exists_monotone_subseq
      (f := f) (fun _ => Set.mem_univ _)
    exact ⟨f ∘ φ, hφ.strictMono_of_injective (hf_inj.comp φ.injective), fun i => (e (φ i)).2⟩
  obtain ⟨k, hk_strict, hk_mem⟩ := hmono_ex
  have hexL : ∀ i, ∃ L : List G, L.length = k i ∧
      (∀ a ∈ L, a ∈ Function.support h.coeff) ∧ L.prod = x :=
    fun i => exists_list_of_pow_coeff_ne_zero h (k i) x (hk_mem i)
  choose L hL_len hL_mem hL_prod using hexL
  have hpwo := h.isWF_support.isPWO.partiallyWellOrderedOn_sublistForall₂ (· ≤ ·)
  obtain ⟨i, j, hij, hsub⟩ := hpwo.exists_lt (fun i => hL_mem i)
  have hlt : (L i).prod < (L j).prod :=
    sublistForall₂_prod_lt hsub (by rw [hL_len i, hL_len j]; exact hk_strict hij)
      (fun a ha => hpos a (hL_mem j a ha))
  rw [hL_prod i, hL_prod j] at hlt
  exact lt_irrefl x hlt

/-- Geometric series `∑_{k ≥ 0} h^k` for `h` with strictly positive support `supp h ⊆ {g | 1 < g}`. -/
noncomputable def geomInv (h : MNSeries K G)
    (hpos : ∀ g ∈ Function.support h.coeff, (1 : G) < g) : MNSeries K G where
  coeff x := ∑ k ∈ (finite_pow_support hpos x).toFinset, (h ^ k).coeff x
  isWF_support := by
    refine (isWF_submonoid_closure (fun g hg => le_of_lt (hpos g hg)) h.isWF_support).mono ?_
    intro x hx
    simp only [Function.mem_support] at hx
    obtain ⟨k, _, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨L, _, hL_mem, hL_prod⟩ := exists_list_of_pow_coeff_ne_zero h k x hkne
    rw [Submonoid.closure_eq_image_prod]
    exact ⟨L, hL_mem, hL_prod⟩

lemma one_sub_mul_geomInv (h : MNSeries K G)
    (hpos : ∀ g ∈ Function.support h.coeff, (1 : G) < g) :
    (1 - h) * geomInv h hpos = 1 := by
  classical
  rw [sub_mul, one_mul]
  ext x
  rw [coeff_sub]
  have hcl_wf : (Submonoid.closure (Function.support h.coeff) : Set G).IsWF :=
    isWF_submonoid_closure (fun g hg => le_of_lt (hpos g hg)) h.isWF_support
  have hpow_sub : ∀ (k : ℕ) (y : G), (h ^ k).coeff y ≠ 0 →
      y ∈ (Submonoid.closure (Function.support h.coeff) : Set G) := by
    intro k y hy
    obtain ⟨L, _, hL_mem, hL_prod⟩ := exists_list_of_pow_coeff_ne_zero h k y hy
    rw [Submonoid.closure_eq_image_prod]
    exact ⟨L, hL_mem, hL_prod⟩
  have hgeom_sub : ∀ y : G, (geomInv h hpos).coeff y ≠ 0 →
      y ∈ (Submonoid.closure (Function.support h.coeff) : Set G) := by
    intro y hy
    obtain ⟨k, _, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact hpow_sub k y hkne
  let S := (finite_mulAntidiag h.isWF_support hcl_wf x).toFinset
  let bnd : G × G → ℕ := fun q => (finite_pow_support hpos q.2).toFinset.sup id + 1
  let N : ℕ := max ((finite_pow_support hpos x).toFinset.sup id + 1) (S.sup bnd)
  have hgeom_x : (geomInv h hpos).coeff x = ∑ k ∈ Finset.range (N + 1), (h ^ k).coeff x := by
    change ∑ k ∈ (finite_pow_support hpos x).toFinset, (h ^ k).coeff x = _
    refine Finset.sum_subset ?_ ?_
    · intro k hk
      rw [Finset.mem_range]
      have h1 : k ≤ (finite_pow_support hpos x).toFinset.sup id := Finset.le_sup (f := id) hk
      omega
    · intro k _ hk
      by_contra hne; exact hk ((Set.Finite.mem_toFinset _).mpr hne)
  have hmul_x : (h * geomInv h hpos).coeff x =
      ∑ k ∈ Finset.range N, (h ^ (k + 1)).coeff x := by
    have hgeom_p : ∀ p ∈ S,
        (geomInv h hpos).coeff p.2 = ∑ k ∈ Finset.range N, (h ^ k).coeff p.2 := by
      intro p hp
      change ∑ k ∈ (finite_pow_support hpos p.2).toFinset, (h ^ k).coeff p.2 = _
      refine Finset.sum_subset ?_ ?_
      · intro k hk
        rw [Finset.mem_range]
        have h1 : k ≤ (finite_pow_support hpos p.2).toFinset.sup id := Finset.le_sup (f := id) hk
        have h2 : bnd p ≤ S.sup bnd := Finset.le_sup (f := bnd) hp
        have h3 : S.sup bnd ≤ N := le_max_right _ _
        exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (h2.trans h3))
      · intro k _ hk
        by_contra hne; exact hk ((Set.Finite.mem_toFinset _).mpr hne)
    rw [coeff_mul_eq_sum_of_subset h (geomInv h hpos) x (S := S)
      (fun a b ha hb hab => (Set.Finite.mem_toFinset _).mpr ⟨ha, hgeom_sub b hb, hab⟩)
      (fun p hp => ((Set.Finite.mem_toFinset _).mp hp).2.2)]
    have h1 : ∑ p ∈ S, h.coeff p.1 * (geomInv h hpos).coeff p.2 =
        ∑ p ∈ S, ∑ k ∈ Finset.range N, h.coeff p.1 * (h ^ k).coeff p.2 :=
      Finset.sum_congr rfl fun p hp => by rw [hgeom_p p hp, Finset.mul_sum]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ']
    symm
    exact coeff_mul_eq_sum_of_subset h (h ^ k) x (S := S)
      (fun a b ha hbk hab => (Set.Finite.mem_toFinset _).mpr ⟨ha, hpow_sub k b hbk, hab⟩)
      (fun p hp => ((Set.Finite.mem_toFinset _).mp hp).2.2)
  rw [hgeom_x, hmul_x, Finset.sum_range_succ']
  simp only [pow_zero]
  ring

lemma geomInv_mul_one_sub (h : MNSeries K G)
    (hpos : ∀ g ∈ Function.support h.coeff, (1 : G) < g) :
    geomInv h hpos * (1 - h) = 1 := by
  classical
  rw [mul_sub, mul_one]
  ext x
  rw [coeff_sub]
  have hcl_wf : (Submonoid.closure (Function.support h.coeff) : Set G).IsWF :=
    isWF_submonoid_closure (fun g hg => le_of_lt (hpos g hg)) h.isWF_support
  have hpow_sub : ∀ (k : ℕ) (y : G), (h ^ k).coeff y ≠ 0 →
      y ∈ (Submonoid.closure (Function.support h.coeff) : Set G) := by
    intro k y hy
    obtain ⟨L, _, hL_mem, hL_prod⟩ := exists_list_of_pow_coeff_ne_zero h k y hy
    rw [Submonoid.closure_eq_image_prod]
    exact ⟨L, hL_mem, hL_prod⟩
  have hgeom_sub : ∀ y : G, (geomInv h hpos).coeff y ≠ 0 →
      y ∈ (Submonoid.closure (Function.support h.coeff) : Set G) := by
    intro y hy
    obtain ⟨k, _, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact hpow_sub k y hkne
  let S := (finite_mulAntidiag hcl_wf h.isWF_support x).toFinset
  let bnd : G × G → ℕ := fun q => (finite_pow_support hpos q.1).toFinset.sup id + 1
  let N : ℕ := max ((finite_pow_support hpos x).toFinset.sup id + 1) (S.sup bnd)
  have hgeom_x : (geomInv h hpos).coeff x = ∑ k ∈ Finset.range (N + 1), (h ^ k).coeff x := by
    change ∑ k ∈ (finite_pow_support hpos x).toFinset, (h ^ k).coeff x = _
    refine Finset.sum_subset ?_ ?_
    · intro k hk
      rw [Finset.mem_range]
      have h1 : k ≤ (finite_pow_support hpos x).toFinset.sup id := Finset.le_sup (f := id) hk
      omega
    · intro k _ hk
      by_contra hne; exact hk ((Set.Finite.mem_toFinset _).mpr hne)
  have hmul_x : (geomInv h hpos * h).coeff x =
      ∑ k ∈ Finset.range N, (h ^ (k + 1)).coeff x := by
    have hgeom_p : ∀ p ∈ S,
        (geomInv h hpos).coeff p.1 = ∑ k ∈ Finset.range N, (h ^ k).coeff p.1 := by
      intro p hp
      change ∑ k ∈ (finite_pow_support hpos p.1).toFinset, (h ^ k).coeff p.1 = _
      refine Finset.sum_subset ?_ ?_
      · intro k hk
        rw [Finset.mem_range]
        have h1 : k ≤ (finite_pow_support hpos p.1).toFinset.sup id := Finset.le_sup (f := id) hk
        have h2 : bnd p ≤ S.sup bnd := Finset.le_sup (f := bnd) hp
        have h3 : S.sup bnd ≤ N := le_max_right _ _
        exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (h2.trans h3))
      · intro k _ hk
        by_contra hne; exact hk ((Set.Finite.mem_toFinset _).mpr hne)
    rw [coeff_mul_eq_sum_of_subset (geomInv h hpos) h x (S := S)
      (fun a b ha hb hab => (Set.Finite.mem_toFinset _).mpr ⟨hgeom_sub a ha, hb, hab⟩)
      (fun p hp => ((Set.Finite.mem_toFinset _).mp hp).2.2)]
    have h1 : ∑ p ∈ S, (geomInv h hpos).coeff p.1 * h.coeff p.2 =
        ∑ p ∈ S, ∑ k ∈ Finset.range N, (h ^ k).coeff p.1 * h.coeff p.2 :=
      Finset.sum_congr rfl fun p hp => by rw [hgeom_p p hp, Finset.sum_mul]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]
    symm
    exact coeff_mul_eq_sum_of_subset (h ^ k) h x (S := S)
      (fun a b hak hb hab => (Set.Finite.mem_toFinset _).mpr ⟨hpow_sub k a hak, hb, hab⟩)
      (fun p hp => ((Set.Finite.mem_toFinset _).mp hp).2.2)
  rw [hgeom_x, hmul_x, Finset.sum_range_succ']
  simp only [pow_zero]
  ring

/-- Minimum element of the support of a nonzero `MNSeries`. -/
noncomputable def minSupp (f : MNSeries K G) (hf : f ≠ 0) : G :=
  f.isWF_support.min (by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hf; ext x
    by_contra hne
    have : x ∈ Function.support f.coeff := hne
    rw [h] at this; exact this)

lemma minSupp_mem (f : MNSeries K G) (hf : f ≠ 0) :
    f.coeff (minSupp f hf) ≠ 0 :=
  f.isWF_support.min_mem _

lemma minSupp_le (f : MNSeries K G) (hf : f ≠ 0) {x : G} (hx : f.coeff x ≠ 0) :
    minSupp f hf ≤ x :=
  le_of_not_gt (f.isWF_support.not_lt_min _ hx)

/-- Multiplicative inverse on `MNSeries K G`. -/
noncomputable def inv (f : MNSeries K G) : MNSeries K G := by
  classical
  exact if hf : f = 0 then 0 else
    let g₀ := minSupp f hf
    let c₀ := f.coeff g₀
    let h := 1 - single g₀⁻¹ c₀⁻¹ * f
    have hpos : ∀ x ∈ Function.support h.coeff, (1 : G) < x := by
      intro x hx
      simp only [h, Function.mem_support, coeff_sub, coeff_single_mul] at hx
      change (single (1 : G) (1 : K)).coeff x - c₀⁻¹ * f.coeff (g₀⁻¹⁻¹ * x) ≠ 0 at hx
      rw [inv_inv, coeff_single] at hx
      by_cases hx1 : x = 1
      · subst hx1
        rw [if_pos rfl, mul_one, inv_mul_cancel₀ (minSupp_mem f hf), sub_self] at hx
        exact (hx rfl).elim
      · rw [if_neg hx1, zero_sub, neg_ne_zero] at hx
        have hfx : f.coeff (g₀ * x) ≠ 0 := fun h0 => hx (by rw [h0, mul_zero])
        have hle : g₀ ≤ g₀ * x := minSupp_le f hf hfx
        have hle1 : (1 : G) ≤ x := by
          have := bi_mul_le_left hle g₀⁻¹
          simpa [mul_assoc] using this
        exact lt_of_le_of_ne hle1 (Ne.symm hx1)
    geomInv h hpos * single g₀⁻¹ c₀⁻¹

noncomputable instance : Inv (MNSeries K G) := ⟨inv⟩

lemma mul_inv_cancel' (f : MNSeries K G) (hf : f ≠ 0) : f * f⁻¹ = 1 := by
  classical
  change f * inv f = 1
  simp only [inv, dif_neg hf]
  set g₀ := minSupp f hf
  set c₀ := f.coeff g₀
  set h := 1 - single g₀⁻¹ c₀⁻¹ * f
  have hc₀ : c₀ ≠ 0 := minSupp_mem f hf
  have hsingle_inv : single g₀ c₀ * single g₀⁻¹ c₀⁻¹ = 1 := by
    rw [single_mul_single, mul_inv_cancel, mul_inv_cancel₀ hc₀]; rfl
  have hsingle_inv' : single g₀⁻¹ c₀⁻¹ * single g₀ c₀ = 1 := by
    rw [single_mul_single, inv_mul_cancel, inv_mul_cancel₀ hc₀]; rfl
  have hf_eq : f = single g₀ c₀ * (1 - h) := by
    simp only [h, sub_sub_cancel, ← mul_assoc, hsingle_inv, one_mul]
  conv_lhs => arg 1; rw [hf_eq]
  rw [mul_assoc, ← mul_assoc (1 - h), one_sub_mul_geomInv, one_mul, hsingle_inv]

lemma inv_mul_cancel' (f : MNSeries K G) (hf : f ≠ 0) : f⁻¹ * f = 1 := by
  classical
  change inv f * f = 1
  simp only [inv, dif_neg hf]
  set g₀ := minSupp f hf
  set c₀ := f.coeff g₀
  set h := 1 - single g₀⁻¹ c₀⁻¹ * f
  have hsingle_f : single g₀⁻¹ c₀⁻¹ * f = 1 - h := by simp [h]
  calc (geomInv h _ * single g₀⁻¹ c₀⁻¹) * f
      = geomInv h _ * (single g₀⁻¹ c₀⁻¹ * f) := mul_assoc _ _ _
    _ = geomInv h _ * (1 - h) := by rw [hsingle_f]
    _ = 1 := geomInv_mul_one_sub h _

end DivisionRingBuild

/-- **Malcev–Neumann Theorem:** `MNSeries K G` is a division ring. -/
noncomputable instance instDivisionRing : DivisionRing (MNSeries K G) where
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  inv := inv
  exists_pair_ne := ⟨1, 0, fun h => by
    have := congrArg (fun f : MNSeries K G => f.coeff 1) h
    simp [show (1 : MNSeries K G) = single 1 1 from rfl, coeff_single] at this⟩
  mul_inv_cancel := mul_inv_cancel'
  inv_zero := by classical change inv (0 : MNSeries K G) = 0; simp [inv]
  nnqsmul := _
  qsmul := _

/-- Canonical ring embedding `K[G] →+* MNSeries K G`. -/
noncomputable def ofMonoidAlgebra : MonoidAlgebra K G →+* MNSeries K G where
  toFun r := ⟨fun g => r.coeff g, (r.coeff.support.finite_toSet).isWF.mono (fun _ hg =>
    Finsupp.mem_support_iff.mpr (Function.mem_support.mp hg))⟩
  map_one' := by
    classical
    ext x
    change (1 : MonoidAlgebra K G).coeff x = (single (1 : G) (1 : K)).coeff x
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, coeff_single]
    by_cases hx : x = 1
    · subst hx; simp
    · simp [hx]
  map_zero' := by
    ext x
    rw [MNSeries.coeff_zero]
    change (0 : MonoidAlgebra K G).coeff x = 0
    rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  map_add' r s := by
    ext x
    rw [MNSeries.coeff_add]
    change (r + s).coeff x = r.coeff x + s.coeff x
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_mul' r s := by
    classical
    ext x
    change (r * s).coeff x = _
    have hmul_rs : (r * s).coeff x =
        ∑ p ∈ (r.coeff.support ×ˢ s.coeff.support).filter (fun p => p.1 * p.2 = x),
          r.coeff p.1 * s.coeff p.2 := by
      rw [MonoidAlgebra.coeff_mul]
      simp only [Finsupp.sum]
      rw [Finset.sum_filter, Finset.sum_product]
    rw [hmul_rs]
    symm
    exact coeff_mul_eq_sum_of_subset _ _ x
      (S := (r.coeff.support ×ˢ s.coeff.support).filter (fun p => p.1 * p.2 = x))
      (fun a b ha hb hab => by
        rw [Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff,
          Finsupp.mem_support_iff]
        exact ⟨⟨ha, hb⟩, hab⟩)
      (fun p hp => (Finset.mem_filter.mp hp).2)

@[simp]
lemma coeff_ofMonoidAlgebra (r : MonoidAlgebra K G) (g : G) :
    (ofMonoidAlgebra r).coeff g = r.coeff g := rfl

lemma ofMonoidAlgebra_single (g : G) (c : K) :
    ofMonoidAlgebra (MonoidAlgebra.single g c) = single g c := by
  classical
  ext x
  rw [coeff_ofMonoidAlgebra, MonoidAlgebra.coeff_single, coeff_single]
  by_cases hx : x = g
  · subst hx; simp
  · simp [hx]

/-- Canonical ring embedding `K[FreeGroup α] →+* MNSeries K (OrderedFreeGroup α)`. -/
noncomputable def ofFreeGroupAlgebra (K α : Type*) [Field K] :
    MonoidAlgebra K (FreeGroup α) →+* MNSeries K (OrderedFreeGroup α) :=
  ofMonoidAlgebra.comp (MonoidAlgebra.mapDomainRingHom K OrderedFreeGroup.equiv.symm.toMonoidHom)

lemma ofFreeGroupAlgebra_single (K α : Type*) [Field K] (g : FreeGroup α) (c : K) :
    ofFreeGroupAlgebra K α (MonoidAlgebra.single g c) = single (OrderedFreeGroup.equiv.symm g) c := by
  simp only [ofFreeGroupAlgebra, RingHom.comp_apply, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single, MulEquiv.toMonoidHom_eq_coe, ofMonoidAlgebra_single]
  rfl

@[simp]
lemma coeff_ofFreeGroupAlgebra (K α : Type*) [Field K]
    (r : MonoidAlgebra K (FreeGroup α)) (g : OrderedFreeGroup α) :
    (ofFreeGroupAlgebra K α r).coeff g = r.coeff (OrderedFreeGroup.equiv g) := by
  classical
  refine MonoidAlgebra.induction_linear
    (motive := fun r => (ofFreeGroupAlgebra K α r).coeff g = r.coeff (OrderedFreeGroup.equiv g))
    r ?_ ?_ ?_
  · rw [map_zero (ofFreeGroupAlgebra K α), coeff_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · intro r₁ r₂ ih₁ ih₂
    rw [map_add (ofFreeGroupAlgebra K α), coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      ih₁, ih₂]
  · intro x c
    rw [ofFreeGroupAlgebra_single, coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : x = OrderedFreeGroup.equiv g
    · rw [h, OrderedFreeGroup.equiv.symm_apply_apply]
      simp
    · have h' : g ≠ OrderedFreeGroup.equiv.symm x := by
        intro heq
        apply h
        have := congrArg OrderedFreeGroup.equiv heq
        simpa using this.symm
      simp [h, h']

end MNSeries

end MalcevNeumann

end JaikinZapirain2403

