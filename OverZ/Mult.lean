module

public import OverZ.PhaseLaw

/-!
# Multiplicativity and the sign symmetry of the Weil sums

* `W_prod`: if `R ≃ R₁ × R₂` and `χ`, `ψ` factor through the decomposition, then `W` factors. With
  the Chinese remainder theorem this is the twisted multiplicativity (T1). The twist
  `χ₁(q₂) χ₂(q₁)` comes from writing the standard additive character `e(·/q₁q₂)` as
  `e(q₂⁻¹ ·/q₁) e(q₁⁻¹ ·/q₂)`.
* `W_neg`: `W_χ(-b) = χ(-1) conj W_{χ⁻¹}(b)`. This is the sign symmetry (T3), since
  `χ_{c̄} = χ̄_c` on integers.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset ComplexConjugate

namespace OverZ

/-- **Product formula.** -/
theorem W_prod {R R₁ R₂ : Type*} [CommRing R] [Fintype R] [CommRing R₁] [Fintype R₁]
    [CommRing R₂] [Fintype R₂] (e : R ≃+* R₁ × R₂)
    (χ : MulChar R ℂ) (χ₁ : MulChar R₁ ℂ) (χ₂ : MulChar R₂ ℂ)
    (hχ : ∀ y, χ y = χ₁ (e y).1 * χ₂ (e y).2)
    (ψ : AddChar R ℂ) (ψ₁ : AddChar R₁ ℂ) (ψ₂ : AddChar R₂ ℂ)
    (hψ : ∀ y, ψ y = ψ₁ (e y).1 * ψ₂ (e y).2) (b : R) :
    W χ ψ b = W χ₁ ψ₁ (e b).1 * W χ₂ ψ₂ (e b).2 := by
  rw [W, W, W, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Fintype.sum_equiv e.toEquiv _ _ (fun y => ?_)
  simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv]
  rw [hχ, hψ, map_add, map_mul, map_pow]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul, Prod.pow_fst, Prod.pow_snd]
  ring

/-- **Sign symmetry.** -/
theorem W_neg {R : Type*} [CommRing R] [Fintype R] (χ : MulChar R ℂ) (ψ : AddChar R ℂ) (b : R) :
    W χ ψ (-b) = χ (-1) * conj (W χ⁻¹ ψ b) := by
  rw [conj_W, inv_inv, W, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.neg R) _ _ (fun y => ?_)
  simp only [Equiv.neg_apply]
  have h : χ (-1) ^ 2 = 1 := by rw [sq, ← map_mul]; norm_num
  rw [show -(b * (-y) ^ 2 + -y) = -b * y ^ 2 + y by ring, show -y = -1 * y by ring, map_mul]
  ring_nf
  rw [h]; ring

end OverZ
