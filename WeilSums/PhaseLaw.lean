module

public import Mathlib

/-!
# The phase law for Weil sums with a quadratic phase

For a finite commutative ring `R`, a multiplicative character `χ` and an additive character `ψ`
of `R` with values in `ℂ`, put

  `W χ ψ b = ∑ y, χ y * ψ (b * y ^ 2 + y)`   and   `G ψ b = ∑ y, ψ (b * y ^ 2)`.

If `χ` has the Gauss-sum expansion `∑ h, χ⁻¹ h * ψ (h * y) = χ y * τ(χ⁻¹, ψ)` (true for every
nontrivial character of a finite field and every primitive Dirichlet character), and `4 * b * K = 1`,
then

  `τ(χ⁻¹, ψ) * W χ ψ b = G ψ b * χ⁻¹ (2 * b) * ψ (-K) * conj (W χ ψ b)`.

This is the self-dual identity (phase law) of the Weil sums `W(b)`.
-/

@[expose] public section

open Finset ComplexConjugate

namespace WeilSums

variable {R : Type*} [CommRing R] [Fintype R]

/-- The Weil sum with quadratic phase. -/
noncomputable def W (χ : MulChar R ℂ) (ψ : AddChar R ℂ) (b : R) : ℂ :=
  ∑ y, χ y * ψ (b * y ^ 2 + y)

/-- The quadratic Gauss sum with parameter `b`. -/
noncomputable def G (ψ : AddChar R ℂ) (b : R) : ℂ :=
  ∑ y, ψ (b * y ^ 2)

/-- The Gauss-sum expansion property of a multiplicative character. -/
def HasExpansion (χ : MulChar R ℂ) (ψ : AddChar R ℂ) : Prop :=
  ∀ y : R, ∑ h, χ⁻¹ h * ψ (h * y) = χ y * gaussSum χ⁻¹ ψ

/-- Completing the square. -/
theorem sum_quad (ψ : AddChar R ℂ) {b K : R} (hK : 4 * b * K = 1) (c : R) :
    ∑ y, ψ (b * y ^ 2 + c * y) = ψ (-(c ^ 2 * K)) * G ψ b := by
  have key : ∀ z : R, b * (z - 2 * c * K) ^ 2 + c * (z - 2 * c * K) =
      b * z ^ 2 + -(c ^ 2 * K) := by
    intro z
    linear_combination (c ^ 2 * K - c * z) * hK
  calc ∑ y, ψ (b * y ^ 2 + c * y)
      = ∑ z, ψ (b * (z - 2 * c * K) ^ 2 + c * (z - 2 * c * K)) :=
        (Fintype.sum_equiv (Equiv.subRight (2 * c * K)) _ _ (fun z => rfl)).symm
    _ = ∑ z, ψ (b * z ^ 2) * ψ (-(c ^ 2 * K)) := by
        refine Fintype.sum_congr _ _ (fun z => ?_)
        rw [key, AddChar.map_add_eq_mul]
    _ = ψ (-(c ^ 2 * K)) * G ψ b := by
        rw [G, Finset.mul_sum]
        exact Fintype.sum_congr _ _ (fun z => mul_comm _ _)

/-- The complex conjugate of the Weil sum. -/
theorem conj_W (χ : MulChar R ℂ) (ψ : AddChar R ℂ) (b : R) :
    conj (W χ ψ b) = ∑ y, χ⁻¹ y * ψ (-(b * y ^ 2 + y)) := by
  rw [W, map_sum]
  refine Fintype.sum_congr _ _ (fun y => ?_)
  rw [map_mul, AddChar.map_neg_eq_conj, ← MulChar.star_apply']
  rfl

/-- **Phase law.** -/
theorem phase_law [DecidableEq R] (χ : MulChar R ℂ) (ψ : AddChar R ℂ) (hχ : HasExpansion χ ψ)
    {b K : R} (hK : 4 * b * K = 1) :
    gaussSum χ⁻¹ ψ * W χ ψ b = G ψ b * χ⁻¹ (2 * b) * ψ (-K) * conj (W χ ψ b) := by
  have h2b : (2 * b) * (2 * K) = 1 := by linear_combination hK
  have hu : IsUnit (2 * b) := ⟨⟨2 * b, 2 * K, h2b, by rw [mul_comm]; exact h2b⟩, rfl⟩
  -- expand χ y through the Gauss sum
  have step1 : gaussSum χ⁻¹ ψ * W χ ψ b =
      ∑ h, χ⁻¹ h * ∑ y, ψ (b * y ^ 2 + (1 + h) * y) := by
    rw [W, Finset.mul_sum]
    calc ∑ y, gaussSum χ⁻¹ ψ * (χ y * ψ (b * y ^ 2 + y))
        = ∑ y, (∑ h, χ⁻¹ h * ψ (h * y)) * ψ (b * y ^ 2 + y) := by
          refine Fintype.sum_congr _ _ (fun y => ?_)
          rw [hχ y]; ring
      _ = ∑ y, ∑ h, χ⁻¹ h * ψ (b * y ^ 2 + (1 + h) * y) := by
          refine Fintype.sum_congr _ _ (fun y => ?_)
          rw [Finset.sum_mul]
          refine Fintype.sum_congr _ _ (fun h => ?_)
          rw [mul_assoc, ← AddChar.map_add_eq_mul]
          congr 2; ring
      _ = ∑ h, χ⁻¹ h * ∑ y, ψ (b * y ^ 2 + (1 + h) * y) := by
          rw [Finset.sum_comm]
          exact Fintype.sum_congr _ _ (fun h => (Finset.mul_sum _ _ _).symm)
  -- complete the square
  have step2 : ∑ h, χ⁻¹ h * ∑ y, ψ (b * y ^ 2 + (1 + h) * y) =
      G ψ b * ∑ h, χ⁻¹ h * ψ (-((1 + h) ^ 2 * K)) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_congr _ _ (fun h => ?_)
    rw [sum_quad ψ hK]; ring
  -- substitute h = 2 b u
  have step3 : ∑ h, χ⁻¹ h * ψ (-((1 + h) ^ 2 * K)) =
      χ⁻¹ (2 * b) * ψ (-K) * ∑ u, χ⁻¹ u * ψ (-(b * u ^ 2 + u)) := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Units.mulLeft hu.unit) _ _ (fun u => ?_)).symm
    simp only [Units.mulLeft_apply, IsUnit.unit_spec]
    have e : -((1 + 2 * b * u) ^ 2 * K) = -K + -(b * u ^ 2 + u) := by
      linear_combination (-(u) - b * u ^ 2) * hK
    rw [e, AddChar.map_add_eq_mul, map_mul χ⁻¹ (2 * b) u, map_mul χ⁻¹ 2 b]
    ring
  rw [step1, step2, step3, conj_W]
  ring

end WeilSums
