module

public import Mathlib

/-!
# Lemma Oct: the octic symbol restricted to `Z[i]`

For `c` inert in `Q(ζ₈)/Q(i)` with `N(c) = q ≡ 5 (mod 8)`, the residue field of `c O_K` is `F_{q²}`,
and for `π` in the prime field the octic symbol is `π^((q²-1)/8)` while the quartic symbol is
`π^((q-1)/4)`. Since `(q²-1)/8 = ((q-1)/4)((q+1)/2)` and `(q+1)/2 ≡ 3 (mod 4)`, the octic symbol is
the cube, i.e. the conjugate, of the quartic one. For split `c`, with `ρ² = χ` on each factor, the
symbol is `ρ⁶ = χ³ = χ̄`.
-/

@[expose] public section

namespace OverZ

/-- **Lemma Oct, inert case.** If `x^(q-1) = 1` and `q ≡ 5 (mod 8)`, then
`x^((q²-1)/8) = (x^((q-1)/4))³`. -/
theorem oct_inert {E : Type*} [Monoid E] {q : ℕ} (hq : q % 8 = 5) {x : E}
    (hx : x ^ (q - 1) = 1) : x ^ ((q ^ 2 - 1) / 8) = (x ^ ((q - 1) / 4)) ^ 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 8 * k + 5 := ⟨q / 8, by omega⟩
  have hexp : ((8 * k + 5) ^ 2 - 1) / 8 = (2 * k + 1) * (4 * k + 3) := by
    have : (8 * k + 5) ^ 2 - 1 = 8 * ((2 * k + 1) * (4 * k + 3)) := by
      have : (8 * k + 5) ^ 2 = 8 * ((2 * k + 1) * (4 * k + 3)) + 1 := by ring
      omega
    rw [this]; omega
  have hq1 : 8 * k + 5 - 1 = 4 * (2 * k + 1) := by omega
  have hq4 : (8 * k + 5 - 1) / 4 = 2 * k + 1 := by omega
  rw [hexp, hq4, ← pow_mul]
  -- x^(4(2k+1)) = 1, so exponents may be reduced modulo 4(2k+1)
  rw [hq1] at hx
  have e : (2 * k + 1) * (4 * k + 3) = (2 * k + 1) * 3 + 4 * (2 * k + 1) * k := by ring
  rw [e, pow_add, pow_mul (x) (4 * (2 * k + 1)) k, hx, one_pow, mul_one]

/-- **Lemma Oct, split case.** If `ρ² = χ` and `χ⁴ = 1` pointwise, then `ρ⁶ = χ³`. -/
theorem oct_split {E : Type*} [Monoid E] {ρ χ : E} (h : ρ ^ 2 = χ) : ρ ^ 6 = χ ^ 3 := by
  rw [← h, ← pow_mul]

end OverZ
