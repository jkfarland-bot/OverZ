module

public import Mathlib

/-!
# The rank-3 member of the exponent family

Let `F` be a finite field with `6 k = |F| - 1`, let `s : F → ℂ` be odd on `F^×` with `s(1) = -1`,
and let `w` be a primitive sixth root of unity in `F` with `s(w²) = s(w⁴) = b` (`w²` and `w⁴` are the
primitive cube roots of unity). Let `λ` be a sextic character with `λ(x) = ε^j` whenever
`x^k = w^j`, where `ε² - ε + 1 = 0`. Put `A(ξ) = (1/2) ∑ s(x) ξ(x)`. Then for every character `χ`,

  `(1/2) ∑_x χ(x) s(x) s(x^k) = ((2b - 1)/3) A(χλ³) - ((1 + b)/3) (A(χλ) + A(χλ⁵))`.

With `s` the parity of the least residue mod `p` and `p ≡ 13 (mod 24)`, the left side is the member
`C_{2m}`, `m = (p-1)/12`, of the exponent family. Moreover `λ³ = η`, `χλ³ = χ̄`, and `χλ`, `χλ⁵`
are `χ̄` times the two cubic characters.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace OverZ

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The parity-weighted character sum. -/
noncomputable def Asum (s : F → ℂ) (ξ : F → ℂ) : ℂ := (1 / ((2 : ℕ) : ℂ)) * ∑ x, s x * ξ x

/-- **Rank-3 formula.** -/
theorem rank3 (s : F → ℂ) (hodd : ∀ x : F, x ≠ 0 → s (-x) = -s x) (hs1 : s 1 = -1)
    {k : ℕ} (hk : 6 * k = Fintype.card F - 1)
    {w : F} (hw : IsPrimitiveRoot w 6) {b : ℂ} (hb2 : s (w ^ 2) = b) (hb4 : s (w ^ 4) = b)
    {ε : ℂ} (hε : ε ^ 2 - ε + 1 = 0) (lam : MulChar F ℂ)
    (hlam : ∀ x : F, x ≠ 0 → ∀ j : ℕ, x ^ k = w ^ j → lam x = ε ^ j) (χ : MulChar F ℂ) :
    (1 / 2) * ∑ x, χ x * s x * s (x ^ k) =
      ((2 * b - 1) / 3) * Asum s (fun x => χ x * lam x ^ 3) -
        ((1 + b) / 3) * (Asum s (fun x => χ x * lam x) + Asum s (fun x => χ x * lam x ^ 5)) := by
  have hw3 : w ^ 3 = -1 := by
    have h6 := hw.pow_eq_one
    have hne : w ^ 3 ≠ 1 := hw.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have : (w ^ 3 - 1) * (w ^ 3 + 1) = 0 := by linear_combination h6
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · linear_combination h
  have hε3 : ε ^ 3 = -1 := by linear_combination (ε + 1) * hε
  -- the values of s on the sixth roots of unity
  have hw0 : w ≠ 0 := hw.ne_zero (by norm_num)
  have sv : ∀ j : ℕ, j < 6 → s (w ^ j) =
      ((2 * b - 1) / 3) * (ε ^ j) ^ 3 - ((1 + b) / 3) * (ε ^ j + (ε ^ j) ^ 5) := by
    intro j hj
    have e6 : ε ^ 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hε3]; norm_num
    interval_cases j
    · simp only [pow_zero, hs1]; ring
    · have : w ^ 1 = -(w ^ 4) := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, hw3]; ring
      rw [this, hodd _ (pow_ne_zero _ hw0), hb4]
      linear_combination ((b*ε^3 + b*ε^2 - 2*b*ε - 3*b + ε^3 + ε^2 + ε)/3) * hε
    · rw [hb2]
      linear_combination ((ε^2 + ε + 1)*(b*ε^6 - b*ε^4 - 2*b*ε^2 + 3*b + ε^6 - ε^4 + ε^2)/3) * hε
    · rw [hw3, hodd _ one_ne_zero, hs1]
      linear_combination ((ε + 1)*(b*ε^12 - b*ε^9 - b*ε^6 + b*ε^3 + ε^12 - ε^9 + 2*ε^6 - 2*ε^3 + 3)/3) * hε
    · rw [hb4]
      linear_combination ((ε^2 + ε + 1)*(ε^4 - ε^2 + 1)*(b*ε^12 - b*ε^8 - 2*b*ε^4 + 3*b + ε^12 - ε^8 + ε^4)/3) * hε
    · have : w ^ 5 = -(w ^ 2) := by rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, hw3]; ring
      rw [this, hodd _ (pow_ne_zero _ hw0), hb2]
      linear_combination ((ε^8 + ε^7 - ε^5 - ε^4 - ε^3 + ε + 1)*(b*ε^15 + b*ε^10 - 2*b*ε^5 - 3*b + ε^15 + ε^10 + ε^5)/3) * hε
  -- pointwise
  have pt : ∀ x : F, χ x * s x * s (x ^ k) =
      ((2 * b - 1) / 3) * (s x * (χ x * lam x ^ 3)) -
        ((1 + b) / 3) * (s x * (χ x * lam x) + s x * (χ x * lam x ^ 5)) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [MulChar.map_zero]
    · have h6 : (x ^ k) ^ 6 = 1 := by
        rw [← pow_mul, mul_comm, hk, FiniteField.pow_card_sub_one_eq_one x hx]
      obtain ⟨j, hj, hwj⟩ := hw.eq_pow_of_pow_eq_one h6
      rw [← hwj, sv j hj, hlam x hx j hwj.symm]
      ring
  simp only [Asum, Nat.cast_ofNat, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Fintype.sum_congr _ _ (fun x => ?_)
  rw [pt x]; ring

section parity

variable {p : ℕ} [hp : Fact p.Prime]

/-- The parity of the least nonnegative residue. -/
noncomputable def par (x : ZMod p) : ℂ := (-1) ^ x.val

lemma par_neg (hp2 : p ≠ 2) {x : ZMod p} (hx : x ≠ 0) : par (-x) = -par x := by
  haveI : NeZero x := ⟨hx⟩
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have hv : (-x).val + x.val = p := by
    rw [ZMod.val_neg_of_ne_zero]; have := ZMod.val_lt x; omega
  have h : par (-x) * par x = -1 := by
    rw [par, par, ← pow_add, hv, hodd.neg_one_pow]
  have hsq : par x * par x = 1 := by
    rw [par, ← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination (par x) * h - (par (-x)) * hsq

lemma par_one : par (1 : ZMod p) = -1 := by
  haveI : Fact (1 < p) := ⟨hp.out.one_lt⟩
  rw [par, ZMod.val_one]; norm_num

/-- **The exponent family as a full sum.** For `e ≥ 1` and `χ` odd,
`∑_{0<n<p/2} χ(n) (-1)^⌊n^(2e)/p⌋ = (1/2) ∑_x χ(x) s(x) s(x^(2e))`. -/
theorem expfam_half (hp2 : p ≠ 2) {e : ℕ} (he : 1 ≤ e) (χ : MulChar (ZMod p) ℂ)
    (hχ : χ (-1) = -1) :
    ∑ n ∈ Finset.Icc 1 ((p - 1) / 2), χ (n : ZMod p) * (-1 : ℂ) ^ (n ^ (2 * e) / p) =
      (1 / 2) * ∑ x : ZMod p, χ x * par x * par (x ^ (2 * e)) := by
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have hp1 : 1 < p := hp.out.one_lt
  set h := (p - 1) / 2 with hh
  have hph : p = 2 * h + 1 := by obtain ⟨r, hr⟩ := hodd; omega
  set f : ZMod p → ℂ := fun x => χ x * par x * par (x ^ (2 * e)) with hf
  -- the summand is even
  have feven : ∀ x : ZMod p, f (-x) = f x := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · simp only [hf]
      rw [show -x = -1 * x by ring, map_mul, hχ, show -1 * x = -x by ring, par_neg hp2 hx,
        neg_pow, show (2 * e) = 2 * e by rfl, Even.neg_one_pow ⟨e, by ring⟩, one_mul]
      ring
  -- the left side as a sum over the lower half of ZMod p
  set S : Finset (ZMod p) := {x | x ≠ 0 ∧ x.val ≤ h} with hS
  have L : ∑ n ∈ Finset.Icc 1 h, χ (n : ZMod p) * (-1 : ℂ) ^ (n ^ (2 * e) / p) = ∑ x ∈ S, f x := by
    refine Finset.sum_nbij' (fun n => (n : ZMod p)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [hS, Finset.mem_filter]
      have hlt : n < p := by omega
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro h0
        have := congrArg ZMod.val h0
        rw [ZMod.val_cast_of_lt hlt, ZMod.val_zero] at this; omega
      · rw [ZMod.val_cast_of_lt hlt]; exact hn.2
    · intro x hx
      rw [hS, Finset.mem_filter] at hx
      rw [Finset.mem_Icc]
      refine ⟨?_, hx.2.2⟩
      by_contra hc
      apply hx.2.1
      rw [← ZMod.val_eq_zero]; omega
    · intro n hn
      rw [Finset.mem_Icc] at hn
      exact ZMod.val_cast_of_lt (by omega)
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro n hn
      rw [Finset.mem_Icc] at hn
      have hlt : n < p := by omega
      simp only [hf, par]
      rw [ZMod.val_cast_of_lt hlt, ← Nat.cast_pow, ZMod.val_natCast, mul_assoc]
      congr 1
      -- (-1)^⌊N/p⌋ = (-1)^n (-1)^(N mod p)
      set N := n ^ (2 * e)
      have hN : N = p * (N / p) + N % p := (Nat.div_add_mod N p).symm
      have hpar : (-1 : ℂ) ^ N = (-1) ^ n := by
        rcases Nat.even_or_odd n with hn' | hn'
        · rw [Even.neg_one_pow hn', Even.neg_one_pow]
          exact (Nat.even_pow.mpr ⟨hn', by omega⟩)
        · rw [Odd.neg_one_pow hn', Odd.neg_one_pow (hn'.pow)]
      have key : (-1 : ℂ) ^ N = (-1) ^ (N / p) * (-1) ^ (N % p) := by
        conv_lhs => rw [hN]
        rw [pow_add, pow_mul, hodd.neg_one_pow]
      have hsq : ((-1 : ℂ) ^ (N % p)) * ((-1) ^ (N % p)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [hpar] at key
      linear_combination (-((-1 : ℂ) ^ (N / p))) * hsq - (-1 : ℂ) ^ (N % p) * key
  -- the full sum is twice the half sum
  have F : ∑ x : ZMod p, f x = 2 * ∑ x ∈ S, f x := by
    have h0 : f 0 = 0 := by simp [hf, MulChar.map_zero]
    have hsplit : ∑ x : ZMod p, f x =
        ∑ x ∈ S, f x + ∑ x ∈ (Finset.univ.filter (fun x : ZMod p => ¬ (x ≠ 0 ∧ x.val ≤ h))), f x := by
      rw [hS, Finset.sum_filter_add_sum_filter_not]
    have hneg : ∑ x ∈ (Finset.univ.filter (fun x : ZMod p => ¬ (x ≠ 0 ∧ x.val ≤ h))), f x =
        ∑ x ∈ S, f x := by
      rw [← Finset.sum_filter_of_ne (p := fun x : ZMod p => x ≠ 0) (fun x _ hfx => by
        rintro rfl; exact hfx h0)]
      refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_filter] at hx
        obtain ⟨⟨_, hx1⟩, hx0⟩ := hx
        have : NeZero x := ⟨hx0⟩
        rw [hS, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, neg_ne_zero.mpr hx0, ?_⟩
        rw [ZMod.val_neg_of_ne_zero]
        have : h < x.val := by
          by_contra hc; exact hx1 ⟨hx0, by omega⟩
        have := ZMod.val_lt x; omega
      · intro x hx
        rw [hS, Finset.mem_filter] at hx
        obtain ⟨_, hx0, hx1⟩ := hx
        have : NeZero x := ⟨hx0⟩
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_⟩, neg_ne_zero.mpr hx0⟩
        rintro ⟨_, h2⟩
        rw [ZMod.val_neg_of_ne_zero] at h2
        have := ZMod.val_lt x
        have : 0 < x.val := by
          rcases Nat.eq_zero_or_pos x.val with h3 | h3
          · exact absurd ((ZMod.val_eq_zero x).mp h3) hx0
          · exact h3
        omega
      · intro x _; exact neg_neg x
      · intro x _; exact neg_neg x
      · intro x _; exact (feven x).symm
    rw [hsplit, hneg]; ring
  rw [L, F]; ring

lemma par_neg_one_sub (hp2 : p ≠ 2) {x : ZMod p} (hx0 : x ≠ 0) (hx1 : x ≠ -1) :
    par (-1 - x) = par x := by
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have hp1 : 1 < p := hp.out.one_lt
  have hv1 : (x + 1).val = x.val + 1 := by
    have hlt : x.val + 1 < p := by
      have := ZMod.val_lt x
      by_contra hc
      apply hx1
      have hvx : x.val = p - 1 := by omega
      have : (x.val : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by rw [hvx]
      rw [ZMod.natCast_zmod_val] at this
      rw [this, Nat.cast_sub hp1.le, ZMod.natCast_self]; ring
    rw [ZMod.val_add, ZMod.val_one]
    · exact Nat.mod_eq_of_lt hlt
  have hx10 : x + 1 ≠ 0 := fun h => hx1 (by linear_combination h)
  have : NeZero (x + 1) := ⟨hx10⟩
  have hv : (-1 - x).val = p - (x.val + 1) := by
    rw [show -1 - x = -(x + 1) by ring, ZMod.val_neg_of_ne_zero, hv1]
  have hlt := ZMod.val_lt (x + 1)
  rw [hv1] at hlt
  rw [par, par, hv]
  obtain ⟨r, hr⟩ := hodd
  have : p - (x.val + 1) + x.val = 2 * r := by omega
  have hsq : ((-1 : ℂ) ^ x.val) * ((-1) ^ x.val) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have h2 : (-1 : ℂ) ^ (p - (x.val + 1)) * (-1) ^ x.val = 1 := by
    rw [← pow_add, this, pow_mul]; norm_num
  linear_combination ((-1 : ℂ) ^ x.val) * h2 - ((-1 : ℂ) ^ (p - (x.val + 1))) * hsq

/-- **The rank-3 member of the exponent family**, for `p ≡ 13 (mod 24)`, `m = (p - 1)/12`:
`∑_{0<n<p/2} χ(n) (-1)^⌊n^(2m)/p⌋ = ((2b-1)/3) A(χλ³) - ((1+b)/3) (A(χλ) + A(χλ⁵))`, where `b` is
the parity of the cube roots of unity. -/
theorem expfam_rank3 (hp24 : p % 24 = 13) (χ : MulChar (ZMod p) ℂ) (hχ : χ (-1) = -1)
    {w : ZMod p} (hw : IsPrimitiveRoot w 6) {ε : ℂ} (hε : ε ^ 2 - ε + 1 = 0)
    (lam : MulChar (ZMod p) ℂ)
    (hlam : ∀ x : ZMod p, x ≠ 0 → ∀ j : ℕ, x ^ (2 * ((p - 1) / 12)) = w ^ j → lam x = ε ^ j) :
    ∑ n ∈ Finset.Icc 1 ((p - 1) / 2), χ (n : ZMod p) * (-1 : ℂ) ^ (n ^ (2 * ((p - 1) / 12)) / p) =
      ((2 * par (w ^ 2) - 1) / 3) * Asum par (fun x => χ x * lam x ^ 3) -
        ((1 + par (w ^ 2)) / 3) *
          (Asum par (fun x => χ x * lam x) + Asum par (fun x => χ x * lam x ^ 5)) := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp24
  have he : 1 ≤ (p - 1) / 12 := by
    have := hp.out.two_le; omega
  rw [expfam_half hp2 he χ hχ]
  have hw0 : w ≠ 0 := hw.ne_zero (by norm_num)
  have hw3 : w ^ 3 = -1 := by
    have h6 := hw.pow_eq_one
    have hne : w ^ 3 ≠ 1 := hw.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have : (w ^ 3 - 1) * (w ^ 3 + 1) = 0 := by linear_combination h6
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · linear_combination h
  -- w⁴ = -1 - w², both nonzero and ≠ -1
  have hw2ne : w ^ 2 ≠ -1 := by
    intro h
    have : w ^ 2 = w ^ 3 := by rw [h, hw3]
    have h1 : w ^ 1 = 1 := by
      have := mul_left_cancel₀ (pow_ne_zero 2 hw0) (show w ^ 2 * 1 = w ^ 2 * w ^ 1 by
        rw [mul_one, ← pow_add]; exact this)
      exact this.symm
    exact hw.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num) h1
  have hw4 : w ^ 4 = -1 - w ^ 2 := by
    -- w² is a primitive cube root of unity: w⁴ + w² + 1 = 0
    have h6 : w ^ 6 = 1 := hw.pow_eq_one
    have : (w ^ 2 - 1) * (w ^ 4 + w ^ 2 + 1) = 0 := by linear_combination h6
    have hne : w ^ 2 - 1 ≠ 0 := by
      intro h
      exact hw.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num) (sub_eq_zero.mp h)
    have := (mul_eq_zero.mp this).resolve_left hne
    linear_combination this
  have hb4 : par (w ^ 4) = par (w ^ 2) := by
    rw [hw4]; exact par_neg_one_sub hp2 (pow_ne_zero _ hw0) hw2ne
  have := rank3 (F := ZMod p) par (fun x hx => par_neg hp2 hx) par_one
    (k := 2 * ((p - 1) / 12)) (by rw [ZMod.card]; omega) hw rfl hb4 hε lam hlam χ
  rw [this]

end parity

end OverZ
