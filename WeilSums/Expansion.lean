module

public import WeilSums.PhaseLaw

/-!
# The Gauss-sum expansion property

Every nontrivial character of a finite field, and every primitive Dirichlet character, has the
expansion `∑ h, χ⁻¹ h * ψ (h * y) = χ y * τ(χ⁻¹, ψ)`. So the phase law applies to them.
-/

@[expose] public section

open Finset ComplexConjugate

namespace WeilSums

/-- Nontrivial characters of a finite field have the Gauss-sum expansion. -/
theorem hasExpansion_of_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : MulChar F ℂ) (hχ : χ ≠ 1) (ψ : AddChar F ℂ) : HasExpansion χ ψ := by
  intro y
  by_cases hy : y = 0
  · subst hy
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, MulChar.map_zero, zero_mul]
    exact MulChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr hχ)
  · have h := gaussSum_mulShift_eq χ⁻¹ ψ (Units.mk0 y hy)
    rw [inv_inv, Units.val_mk0] at h
    rw [← h, gaussSum]
    refine Fintype.sum_congr _ _ (fun x => ?_)
    rw [AddChar.mulShift_apply, mul_comm y x]

/-- Primitive Dirichlet characters have the Gauss-sum expansion. -/
theorem hasExpansion_of_isPrimitive {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (ψ : AddChar (ZMod N) ℂ) : HasExpansion χ ψ := by
  intro y
  have hinv : (χ⁻¹).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]; exact hχ
  have h := gaussSum_mulShift_of_isPrimitive ψ hinv y
  rw [inv_inv] at h
  rw [← h, gaussSum]
  refine Fintype.sum_congr _ _ (fun x => ?_)
  rw [AddChar.mulShift_apply, mul_comm y x]

end WeilSums
