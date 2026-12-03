module

public import Mathlib

/-!
# The Salié evaluation

For a finite field `F` of odd characteristic, `η` its quadratic character, `ψ` an additive character
and `a, b ≠ 0`,

  `∑ x, η x * ψ (a * x + b * x⁻¹) = η a * τ(η, ψ) * ∑_{y ^ 2 = 4ab} ψ y`.

The proof is elementary: group by `y = a x + b / x`, count roots of the quadratic `z² - y z + ab`
through the identity `(z - s)² = z (y - 2 s)` (valid when `s² = ab`), and evaluate the twisted
sum `∑ y, ψ y * η (y - 2 s) = ψ (2 s) * τ`.
-/

@[expose] public section

open Finset

namespace OverZ

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "q" => quadraticChar F

/-- Nonzero values of the quadratic character square to `1`. -/
lemma qc_sq {x : F} (hx : x ≠ 0) : q x * q x = 1 := by
  rw [← pow_two]; exact quadraticChar_sq_one hx

/-- If `x y` is a nonzero square then `q x = q y`. -/
lemma qc_eq_of_mul_sq {x y w : F} (h : x * y = w ^ 2) (hw : w ≠ 0) : q x = q y := by
  have hx : x ≠ 0 := by rintro rfl; simp at h; exact hw (pow_eq_zero_iff (by norm_num) |>.mp h.symm)
  have hxy : q x * q y = 1 := by rw [← map_mul, h, quadraticChar_sq_one' hw]
  have := qc_sq hx
  calc q x = q x * (q x * q y) := by rw [hxy, mul_one]
    _ = (q x * q x) * q y := by ring
    _ = q y := by rw [this, one_mul]

variable (hF : ringChar F ≠ 2)
include hF

lemma two_ne_zero' : (2 : F) ≠ 0 := Ring.two_ne_zero hF

/-- The number of roots of `z² - y z + c` is `q (y² - 4c) + 1`. -/
lemma card_roots (y c : F) :
    ((#{z : F | z ^ 2 - y * z + c = 0} : ℕ) : ℤ) = q (y ^ 2 - 4 * c) + 1 := by
  rw [← quadraticChar_card_sqrts hF]
  have h2 := two_ne_zero' hF
  congr 1
  refine Finset.card_nbij' (fun z => 2 * z - y) (fun w => (w + y) / 2) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Set.coe_toFinset] at hz ⊢
    linear_combination 4 * hz
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Set.coe_toFinset] at hw ⊢
    field_simp
    linear_combination hw
  · intro z _; field_simp; ring
  · intro w _; field_simp; ring

/-- Roots of `z² - y z + c` against square roots of `c`. -/
lemma sum_roots (y c : F) (hc : c ≠ 0) :
    ∑ z ∈ {z : F | z ^ 2 - y * z + c = 0}, q z =
      ∑ s ∈ {s : F | s ^ 2 = c}, q (y - 2 * s) := by
  have h2 := two_ne_zero' hF
  by_cases hsq : IsSquare c
  · obtain ⟨s₀, hs₀⟩ := hsq
    have hs₀0 : s₀ ≠ 0 := by rintro rfl; simp at hs₀; exact hc hs₀
    have hne : s₀ ≠ -s₀ := by
      intro h; apply hs₀0
      have : (2 : F) * s₀ = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left h2
    have hT : ({s : F | s ^ 2 = c} : Finset F) = {s₀, -s₀} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hs₀]
      rw [← sq, sq_eq_sq_iff_eq_or_eq_neg]
    rw [hT, Finset.sum_pair hne]
    by_cases hy1 : y = 2 * s₀
    · subst hy1
      have hS : ({z : F | z ^ 2 - 2 * s₀ * z + c = 0} : Finset F) = {s₀} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hs₀]
        constructor
        · intro h
          have : (z - s₀) ^ 2 = 0 := by linear_combination h
          exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)
        · rintro rfl; ring
      rw [hS, Finset.sum_singleton]
      have h4 : q (4 * s₀) = q s₀ := by
        rw [map_mul, show (4 : F) = 2 ^ 2 by norm_num, quadraticChar_sq_one' h2, one_mul]
      simp only [sub_self, quadraticChar_zero, zero_add]
      rw [show 2 * s₀ - 2 * -s₀ = 4 * s₀ by ring, h4]
    by_cases hy2 : y = -(2 * s₀)
    · subst hy2
      have hS : ({z : F | z ^ 2 - -(2 * s₀) * z + c = 0} : Finset F) = {-s₀} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hs₀]
        constructor
        · intro h
          have : (z + s₀) ^ 2 = 0 := by linear_combination h
          have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
          linear_combination this
        · rintro rfl; ring
      rw [hS, Finset.sum_singleton]
      have h4 : q (-(4 * s₀)) = q (-s₀) := by
        rw [show -(4 * s₀) = 2 ^ 2 * -s₀ by ring, map_mul, quadraticChar_sq_one' h2, one_mul]
      rw [show -(2 * s₀) - 2 * s₀ = -(4 * s₀) by ring, h4,
        show -(2 * s₀) - 2 * -s₀ = 0 by ring, quadraticChar_zero, add_zero]
    -- generic case: every root has q z = q (y - 2 s₀)
    have hym : y - 2 * s₀ ≠ 0 := fun h => hy1 (by linear_combination h)
    have hyp : y + 2 * s₀ ≠ 0 := fun h => hy2 (by linear_combination h)
    have hall : ∀ z ∈ ({z : F | z ^ 2 - y * z + c = 0} : Finset F), q z = q (y - 2 * s₀) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs₀] at hz
      have hzs : z - s₀ ≠ 0 := by
        intro h
        have hz' : z = s₀ := sub_eq_zero.mp h
        subst hz'
        apply hym
        have : z * (2 * z - y) = 0 := by linear_combination hz
        have := (mul_eq_zero.mp this).resolve_left hs₀0
        linear_combination -this
      exact qc_eq_of_mul_sq (by linear_combination -hz) hzs
    rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, card_roots hF,
      show y ^ 2 - 4 * c = (y - 2 * s₀) * (y + 2 * s₀) by rw [hs₀]; ring, map_mul]
    have := qc_sq hym
    rw [show 2 * -s₀ = -(2 * s₀) by ring, sub_neg_eq_add]
    linear_combination (q (y + 2 * s₀)) * this
  · -- `c` is not a square: no square roots, and roots pair off with opposite signs
    have hT : ({s : F | s ^ 2 = c} : Finset F) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; exact hsq ⟨s, by rw [← h]; ring⟩
    rw [hT, Finset.sum_empty]
    have hqc : q c = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hsq
    refine Finset.sum_involution (fun z _ => y - z) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hz0 : z ≠ 0 := by rintro rfl; simp at hz; exact hc hz
      have hprod : q z * q (y - z) = -1 := by
        rw [← map_mul, show z * (y - z) = c by linear_combination -hz, hqc]
      have := qc_sq hz0
      linear_combination (q z) * hprod - (q (y - z)) * this
    · intro z hz _ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      apply hsq
      refine ⟨z, ?_⟩
      have : y = 2 * z := by linear_combination h
      subst this; linear_combination hz
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      linear_combination hz
    · intro z _; ring

/-- The fibres of `x ↦ a x + b x⁻¹` against the roots of `z² - y z + ab`. -/
lemma sum_fibre {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (y : F) :
    ∑ x ∈ {x : F | a * x + b * x⁻¹ = y}, q x =
      q a * ∑ z ∈ {z : F | z ^ 2 - y * z + a * b = 0}, q z := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [← Finset.sum_filter_ne_zero]
  have hqa := qc_sq ha
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun x => a * x) (fun z => z / a) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hx ⊢
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    rw [← hx.1]
    field_simp
    ring
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hz ⊢
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz; exact hab (mul_eq_zero.mpr hz)
    have hq : q (z / a) ≠ 0 := by
      rw [Ne, quadraticChar_eq_zero_iff]; exact div_ne_zero hz0 ha
    refine ⟨?_, hq⟩
    field_simp
    linear_combination hz
  · intro x _; field_simp
  · intro z _; field_simp
  · intro x _
    rw [map_mul, ← mul_assoc, hqa, one_mul]

variable (ψ : AddChar F ℂ)

/-- **Salié's evaluation.** For `a ≠ 0` and `b ≠ 0`,
`∑ x, η(x) ψ(a x + b/x) = η(a) τ(η, ψ) ∑_{y² = 4ab} ψ(y)`, with `η` the quadratic character. -/
theorem salie {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ x, (q x : ℂ) * ψ (a * x + b * x⁻¹) =
      (q a : ℂ) * (∑ x, (q x : ℂ) * ψ x) * ∑ y ∈ {y : F | y ^ 2 = 4 * a * b}, ψ y := by
  have h2 := two_ne_zero' hF
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  set τ := ∑ x, (q x : ℂ) * ψ x with hτ
  -- group by y = a x + b / x
  have S1 : ∑ x, (q x : ℂ) * ψ (a * x + b * x⁻¹) =
      ∑ y, ψ y * ((∑ x ∈ {x : F | a * x + b * x⁻¹ = y}, q x : ℤ) : ℂ) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun x => a * x + b * x⁻¹)]
    refine Fintype.sum_congr _ _ (fun y => ?_)
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [hx, mul_comm]
  -- the fibres
  have S2 : ∀ y, ((∑ x ∈ {x : F | a * x + b * x⁻¹ = y}, q x : ℤ) : ℂ) =
      (q a : ℂ) * ∑ s ∈ {s : F | s ^ 2 = a * b}, (q (y - 2 * s) : ℂ) := by
    intro y
    rw [sum_fibre hF ha hb, sum_roots hF y (a * b) hab]
    push_cast; rfl
  -- twisted Gauss sum
  have S3 : ∀ s : F, ∑ y, ψ y * (q (y - 2 * s) : ℂ) = ψ (2 * s) * τ := by
    intro s
    rw [hτ, Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addRight (2 * s)) _ _ (fun w => ?_)).symm
    simp only [Equiv.coe_addRight, add_sub_cancel_right, AddChar.map_add_eq_mul]
    ring
  -- square roots of 4ab
  have S4 : ∑ s ∈ {s : F | s ^ 2 = a * b}, ψ (2 * s) =
      ∑ y ∈ {y : F | y ^ 2 = 4 * a * b}, ψ y := by
    refine Finset.sum_nbij' (fun s => 2 * s) (fun y => y / 2) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hs ⊢
      rw [mul_pow, hs]; ring
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hy ⊢
      rw [div_pow, hy]; field_simp; ring
    · intro s _; field_simp
    · intro y _; field_simp
    · intro s _; rfl
  rw [S1]
  simp_rw [S2]
  calc ∑ y, ψ y * ((q a : ℂ) * ∑ s ∈ {s : F | s ^ 2 = a * b}, (q (y - 2 * s) : ℂ))
      = (q a : ℂ) * ∑ s ∈ {s : F | s ^ 2 = a * b}, ∑ y, ψ y * (q (y - 2 * s) : ℂ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun s _ => Fintype.sum_congr _ _ (fun y => by ring))
    _ = (q a : ℂ) * ∑ s ∈ {s : F | s ^ 2 = a * b}, ψ (2 * s) * τ := by
        simp_rw [S3]
    _ = (q a : ℂ) * τ * ∑ y ∈ {y : F | y ^ 2 = 4 * a * b}, ψ y := by
        rw [← S4, ← Finset.sum_mul]; ring

end OverZ
