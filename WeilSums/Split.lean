module

public import WeilSums.Salie
public import WeilSums.Inert

/-!
# The split case of the uniform octic identity

Let `F` be a finite field of odd characteristic in which `2` is a square, and `ρ` a character of
`F^×` with `ρ⁴ = η`. On the split algebra `F × F` take `κ(x, y) = ρ(x) ρ(y)⁵`, trace `x + y` and
norm `x y`. Then for every `b`,

  `∑_{x, y} ρ(x) ρ(y)⁵ ψ(x + y + 4 b x y) = ρ(2)² τ(η) ∑_y ρ(y)² ψ(b y² + y)`.

Fibre by fibre over `m = x y` the left side is `ρ(m)⁵` times a Salié sum, which the Salié
evaluation turns into the root sum of the right side.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace WeilSums

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "q" => quadraticChar F

variable (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ) (ρ : MulChar F ℂ)
variable (hρ : ∀ n : F, ρ n ^ 4 = ηc n) (h2sq : ηc (2 : F) = 1)

lemma ρ_inv_mul {x : F} (hx : x ≠ 0) : ρ x⁻¹ * ρ x = 1 := by
  rw [← map_mul, inv_mul_cancel₀ hx, map_one]

include hρ in
lemma ρ_pow_eight {x : F} (hx : x ≠ 0) : ρ x ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hρ, ηc_sq hx]

include hF hρ in
/-- The fibre over `m = x y`. -/
lemma split_fibre (m : F) :
    ∑ x, ρ x * ρ (m * x⁻¹) ^ 5 * ψ (x + m * x⁻¹) =
      ρ m ^ 5 * ∑ x, ηc x * ψ (1 * x + m * x⁻¹) := by
  rw [Finset.mul_sum]
  refine Fintype.sum_congr _ _ (fun x => ?_)
  by_cases hx : x = 0
  · subst hx; simp [ηc, MulChar.map_zero]
  · rw [map_mul, mul_pow, one_mul]
    have h1 := ρ_inv_mul ρ hx
    have h8 := ρ_pow_eight ρ hρ hx
    -- ρ(x) ρ(x⁻¹)⁵ = ρ(x⁻¹)⁴ = η(x⁻¹) = η(x)
    have hinv4 : ρ x⁻¹ ^ 4 = ηc x := by
      rw [hρ, ηc, ηc, qc_inv]
    have key : ρ x * ρ x⁻¹ ^ 5 = ηc x := by
      rw [← hinv4]; linear_combination (ρ x⁻¹ ^ 4) * h1
    rw [show ρ x * (ρ m ^ 5 * ρ x⁻¹ ^ 5) = ρ m ^ 5 * (ρ x * ρ x⁻¹ ^ 5) by ring, key]
    ring

include hF hρ h2sq in
/-- **The split case of the uniform identity.** -/
theorem split_identity (b : F) :
    ∑ x, ∑ y, ρ x * ρ y ^ 5 * ψ (x + y + 4 * b * (x * y)) =
      ρ 2 ^ 2 * (∑ w, ηc w * ψ w) * ∑ y, ρ y ^ 2 * ψ (b * y ^ 2 + y) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  set τ := ∑ w, ηc w * ψ w with hτ
  -- substitute y = m / x for x ≠ 0
  have L1 : ∑ x, ∑ y, ρ x * ρ y ^ 5 * ψ (x + y + 4 * b * (x * y)) =
      ∑ x, ∑ m, ρ x * ρ (m * x⁻¹) ^ 5 * ψ (x + m * x⁻¹) * ψ (4 * b * m) := by
    refine Fintype.sum_congr _ _ (fun x => ?_)
    by_cases hx : x = 0
    · subst hx; simp [MulChar.map_zero]
    · refine Fintype.sum_equiv (Equiv.mulLeft₀ x hx) _ _ (fun y => ?_)
      show _ = ρ x * ρ (x * y * x⁻¹) ^ 5 * ψ (x + x * y * x⁻¹) * ψ (4 * b * (x * y))
      rw [show x * y * x⁻¹ = y by field_simp, mul_assoc (ρ x * ρ y ^ 5),
        ← AddChar.map_add_eq_mul]
  have L2 : ∑ x, ∑ m, ρ x * ρ (m * x⁻¹) ^ 5 * ψ (x + m * x⁻¹) * ψ (4 * b * m) =
      ∑ m, ψ (4 * b * m) * (ρ m ^ 5 * ∑ x, ηc x * ψ (1 * x + m * x⁻¹)) := by
    rw [Finset.sum_comm]
    refine Fintype.sum_congr _ _ (fun m => ?_)
    rw [← split_fibre hF ψ ρ hρ m, Finset.mul_sum]
    exact Fintype.sum_congr _ _ (fun x => by ring)
  -- the right side by y²
  have R : ∑ y, ρ y ^ 2 * ψ (b * y ^ 2 + y) =
      ∑ n, ψ (b * n) * ∑ v ∈ {v : F | v ^ 2 = n}, ρ v ^ 2 * ψ v := by
    rw [← Finset.sum_fiberwise Finset.univ (fun y : F => y ^ 2)]
    refine Fintype.sum_congr _ _ (fun n => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    rw [Finset.mem_filter] at hy
    rw [← hy.2, AddChar.map_add_eq_mul]; ring
  -- pointwise
  have P : ∀ m : F, ρ m ^ 5 * ∑ x, ηc x * ψ (1 * x + m * x⁻¹) =
      ρ 2 ^ 2 * τ * ∑ v ∈ {v : F | v ^ 2 = 4 * m}, ρ v ^ 2 * ψ v := by
    intro m
    by_cases hm : m = 0
    · subst hm
      have : ({v : F | v ^ 2 = 4 * 0} : Finset F) = {0} := by ext v; simp
      rw [this, Finset.sum_singleton, MulChar.map_zero]; simp
    have hS := salie hF ψ (one_ne_zero) hm
    simp only [ηc] at hS ⊢
    rw [hS, map_one, Int.cast_one, one_mul, show 4 * 1 * m = 4 * m by ring]
    rw [← hτ]
    have e : ∀ v ∈ ({v : F | v ^ 2 = 4 * m} : Finset F),
        ρ m ^ 5 * (τ * ψ v) = ρ 2 ^ 2 * τ * (ρ v ^ 2 * ψ v) := by
      intro v hv
      rw [Finset.mem_filter] at hv
      have hv0 : v ≠ 0 := by
        rintro rfl; apply hm
        have := hv.2; simp at this
        exact this.resolve_left h4
      have hrel : ρ 2 ^ 2 * ρ m = ρ v ^ 2 := by
        rw [← map_pow, ← map_pow, ← map_mul, show (2 : F) ^ 2 * m = v ^ 2 by rw [hv.2]; ring]
      have hv8 := ρ_pow_eight ρ hρ hv0
      have h28 := ρ_pow_eight ρ hρ h2
      have h24 : ρ 2 ^ 4 = 1 := by rw [hρ, h2sq]
      have hm8 := ρ_pow_eight ρ hρ hm
      -- ρ(m)⁵ = ρ(m) ρ(m)⁴ and ρ(m)⁴ = ρ(v)⁸ / ρ(2)⁸ = 1
      have hm4 : ρ m ^ 4 = 1 := by
        have : (ρ 2 ^ 2 * ρ m) ^ 4 = (ρ v ^ 2) ^ 4 := by rw [hrel]
        rw [mul_pow, ← pow_mul, ← pow_mul] at this
        norm_num at this
        rw [h28, hv8, one_mul] at this; exact this
      have hm5 : ρ m ^ 5 = ρ m := by rw [pow_succ, hm4, one_mul]
      rw [hm5, ← hrel]
      linear_combination (ρ 2 ^ 2 * ρ m * τ * ψ v) * (ρ 2 ^ 4 - 1) * 0 +
        (-(ρ m * τ * ψ v)) * h24
    rw [Finset.mul_sum, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    exact Finset.sum_congr rfl e
  rw [L1, L2, R]
  simp_rw [P]
  rw [Finset.mul_sum _ (fun n => ψ (b * n) * ∑ v ∈ {v : F | v ^ 2 = n}, ρ v ^ 2 * ψ v)]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ (4 : F) h4)
    (fun m => ψ (4 * b * m) * (ρ 2 ^ 2 * τ * ∑ v ∈ {v : F | v ^ 2 = 4 * m}, ρ v ^ 2 * ψ v))
    (fun n => ρ 2 ^ 2 * τ * (ψ (b * n) * ∑ v ∈ {v : F | v ^ 2 = n}, ρ v ^ 2 * ψ v))
    (fun m => ?_)
  show _ = _ * (ψ (b * (4 * m)) * ∑ v ∈ {v : F | v ^ 2 = 4 * m}, ρ v ^ 2 * ψ v)
  rw [show b * (4 * m) = 4 * b * m by ring]; ring

/-- **The split identity for `|F| ≡ 1 (mod 8)`.** -/
theorem split_identity_of_card (h1 : Fintype.card F % 8 = 1) (ψ : AddChar F ℂ) (ρ : MulChar F ℂ)
    (hρ : ∀ n : F, ρ n ^ 4 = ηc n) (b : F) :
    ∑ x, ∑ y, ρ x * ρ y ^ 5 * ψ (x + y + 4 * b * (x * y)) =
      ρ 2 ^ 2 * (∑ w, ηc w * ψ w) * ∑ y, ρ y ^ 2 * ψ (b * y ^ 2 + y) := by
  have hF : ringChar F ≠ 2 := by
    intro h
    have := FiniteField.even_card_of_char_two h
    omega
  have h2sq : ηc (2 : F) = 1 := by
    have hsq : IsSquare (2 : F) := FiniteField.isSquare_two_iff.mpr (by omega)
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
    simp [ηc, (quadraticChar_one_iff_isSquare h2).mpr hsq]
  exact split_identity hF ψ ρ hρ h2sq b

end WeilSums
