module

public import OverZ.PhaseLaw

/-!
# The Mellin form of the Weil sums

For a finite field `F`, a multiplicative character `χ` and an additive character `ψ`, and `b ≠ 0`,

  `∑_φ φ(b) τ(φ⁻¹) τ(χ φ²) = (|F| - 1) W(b)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace OverZ

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable instance instFintypeMulChar : Fintype (MulChar F ℂ) := .ofFinite _

/-- Orthogonality over the characters. -/
lemma sum_mulChar (z : F) :
    ∑ φ : MulChar F ℂ, φ z = if z = 1 then ((Fintype.card F - 1 : ℕ) : ℂ) else 0 := by
  split_ifs with hz
  · subst hz
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have h := MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity F ℂ
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units] at h
    rw [h]
  · obtain ⟨φ, hφ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity F ℂ hz
    refine eq_zero_of_mul_eq_self_left hφ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective φ) _ _ fun _ ↦ rfl

/-- **Mellin form.** For `b ≠ 0`, `∑_φ φ(b) τ(φ⁻¹, ψ) τ(χ φ², ψ) = (|F| - 1) W(b)`; at `b = 0` the
left side vanishes. -/
theorem mellin (χ : MulChar F ℂ) (ψ : AddChar F ℂ) {b : F} (hb : b ≠ 0) :
    ∑ φ : MulChar F ℂ, φ b * gaussSum φ⁻¹ ψ * gaussSum (χ * φ ^ 2) ψ =
      ((Fintype.card F - 1 : ℕ) : ℂ) * W χ ψ b := by
  -- expand both Gauss sums
  have E : ∀ φ : MulChar F ℂ, φ b * gaussSum φ⁻¹ ψ * gaussSum (χ * φ ^ 2) ψ =
      ∑ u, ∑ v, χ v * ψ (u + v) * φ (b * u⁻¹ * v ^ 2) := by
    intro φ
    simp only [gaussSum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Fintype.sum_congr _ _ (fun u => Fintype.sum_congr _ _ (fun v => ?_))
    rw [MulChar.mul_apply, MulChar.pow_apply', MulChar.inv_apply', map_mul, map_mul, map_pow,
      AddChar.map_add_eq_mul]
    · ring
    · norm_num
  simp_rw [E]
  set N : ℂ := ((Fintype.card F - 1 : ℕ) : ℂ)
  calc ∑ φ : MulChar F ℂ, ∑ u, ∑ v, χ v * ψ (u + v) * φ (b * u⁻¹ * v ^ 2)
      = ∑ v, ∑ u, χ v * ψ (u + v) * ∑ φ : MulChar F ℂ, φ (b * u⁻¹ * v ^ 2) := by
        simp_rw [Finset.mul_sum]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = ∑ v, N * (χ v * ψ (b * v ^ 2 + v)) := by
        refine Fintype.sum_congr _ _ (fun v => ?_)
        simp_rw [sum_mulChar]
        by_cases hv : v = 0
        · subst hv; simp [MulChar.map_zero]
        · rw [Finset.sum_eq_single (b * v ^ 2)]
          · have : b * (b * v ^ 2)⁻¹ * v ^ 2 = 1 := by field_simp
            rw [ite_cond_eq_true _ _ (eq_true this)]; simp only [N]; ring
          · intro u _ hu
            rw [if_neg, mul_zero]
            intro h
            apply hu
            have hu0 : u ≠ 0 := by rintro rfl; simp at h
            field_simp at h
            linear_combination -h
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = N * W χ ψ b := by rw [W, Finset.mul_sum]

end OverZ
