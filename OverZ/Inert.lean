module

public import Mathlib

/-!
# The inert case of the uniform octic identity

Let `F` be a finite field of odd characteristic, `d ∈ F` a nonsquare and `A = F[ω]`, `ω² = d`, the
quadratic extension (`QuadraticAlgebra F d 0`). Let `χ` be a character of `F^×` with `χ² = η` (the
quadratic character), `χ(-1) = -1` and `χ(2)² = -1`, and let `κ` be a character of `A^×` with
`κ|_F = χ⁻¹` and `κ(x)² = χ(N x)`. Then for every `b`,

  `∑_{x ∈ A} κ(x) ψ(Tr x + 4 b N x) = χ(2) τ(η) ∑_{y ∈ F} χ(y) ψ(b y² + y)`.

The proof compares the two sides fibre by fibre over the norm. Over a nonsquare the conjugation
`x ↦ x̄` multiplies `κ` by `-1`. Over `c²` the fibre is `c U` with `U` the norm-one torus, and
Hilbert 90 with the explicit `x = 1 + u` gives `κ(u) = η(Tr u + 2)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset QuadraticAlgebra

namespace OverZ

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "q" => quadraticChar F

/-- The quadratic character with complex values. -/
noncomputable abbrev ηc (x : F) : ℂ := (q x : ℂ)

section setup

variable (d : F)

/-- The quadratic extension `F[ω]`, `ω² = d`. -/
abbrev QA := QuadraticAlgebra F d 0

instance instFintypeQA : Fintype (QA d) := Fintype.ofEquiv (F × F) (QuadraticAlgebra.equivProd d 0).symm

/-- The trace to `F`. -/
def tr (x : QA d) : F := 2 * x.re

/-- The norm to `F`. -/
def nm (x : QA d) : F := x.re * x.re - d * x.im * x.im

lemma nm_eq_norm (x : QA d) : nm d x = QuadraticAlgebra.norm x := by
  rw [nm, norm_def]; ring

lemma nm_mul (x y : QA d) : nm d (x * y) = nm d x * nm d y := by
  rw [nm_eq_norm, nm_eq_norm, nm_eq_norm, map_mul]

lemma nm_star (x : QA d) : nm d (star x) = nm d x := by
  simp only [nm, re_star, im_star]; ring

lemma tr_star (x : QA d) : tr d (star x) = tr d x := by
  simp only [tr, re_star]; ring

lemma algebraMap_nm (x : QA d) : algebraMap F (QA d) (nm d x) = x * star x := by
  ext <;> simp [nm] <;> ring

end setup

section main

variable {d : F} [hd : Fact (∀ r : F, r ^ 2 ≠ d + 0 * r)]
variable (χ : MulChar F ℂ) (κ : MulChar (QA d) ℂ)

lemma ηc_sq {n : F} (hn : n ≠ 0) : ηc n ^ 2 = 1 := by
  rw [ηc, ← Int.cast_pow, quadraticChar_sq_one hn]; simp

lemma nm_ne_zero {x : QA d} (hx : x ≠ 0) : nm d x ≠ 0 := by
  rw [nm_eq_norm]; exact (norm_eq_zero_iff_eq_zero).not.mpr hx

lemma mulChar_ne_zero {R : Type*} [Field R] (ρ : MulChar R ℂ) {x : R} (hx : x ≠ 0) : ρ x ≠ 0 := by
  intro h
  have := map_mul ρ x x⁻¹
  rw [mul_inv_cancel₀ hx, map_one, h, zero_mul] at this
  exact one_ne_zero this

variable (hχ : ∀ n : F, χ n ^ 2 = ηc n)
variable (hκ1 : ∀ c : F, κ (algebraMap F (QA d) c) = χ⁻¹ c)
variable (hκ2 : ∀ x : QA d, κ x ^ 2 = χ (nm d x))

include hχ hκ1 hκ2 in
/-- Conjugation multiplies `κ` by `η ∘ N`. -/
lemma κ_star {x : QA d} (hx : x ≠ 0) : κ (star x) = κ x * ηc (nm d x) := by
  have hn := nm_ne_zero hx
  have hκx := mulChar_ne_zero κ hx
  have hχn := mulChar_ne_zero χ hn
  set n := nm d x with hn_def
  have h1 : κ x * κ (star x) = χ n⁻¹ := by
    rw [← map_mul, ← algebraMap_nm, hκ1, MulChar.inv_apply']
  have hinv : χ n⁻¹ * χ n = 1 := by rw [← map_mul, inv_mul_cancel₀ hn, map_one]
  have h2 := hκ2 x
  have h3 := hχ n
  have h4 : χ n ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h3, ηc_sq hn]
  apply mul_left_cancel₀ hκx
  rw [h1]
  linear_combination (-ηc n) * h2 + χ n * h3 + χ n ^ 3 * hinv + (-χ n⁻¹) * h4

include hχ hκ1 hκ2 in
/-- **Hilbert 90 with `x = 1 + u`**: on the norm-one torus, `κ(u) = η(Tr u + 2)` for `u ≠ -1`. -/
lemma κ_torus {u : QA d} (hu : nm d u = 1) (hu1 : u ≠ -1) : κ u = ηc (tr d u + 2) := by
  set x : QA d := 1 + u with hx_def
  have hx : x ≠ 0 := by
    intro h; apply hu1; rw [hx_def] at h; linear_combination h
  have hsu : star u * u = 1 := by
    rw [mul_comm, ← algebraMap_nm, hu, map_one]
  have hstar : star x * u = x := by
    rw [hx_def, star_add, star_one, add_mul, one_mul, hsu, add_comm]
  have hnx : nm d x = tr d u + 2 := by
    rw [hx_def]; simp only [nm, tr, re_add, re_one, im_add, im_one] at hu ⊢
    linear_combination hu
  have hκx := mulChar_ne_zero κ hx
  have key := congrArg κ hstar
  rw [map_mul, κ_star χ κ hχ hκ1 hκ2 hx, hnx] at key
  have hne : tr d u + 2 ≠ 0 := by rw [← hnx]; exact nm_ne_zero hx
  have hsq := ηc_sq hne
  have e1 : ηc (tr d u + 2) * κ u = 1 := by
    apply mul_left_cancel₀ hκx
    linear_combination key
  linear_combination (ηc (tr d u + 2)) * e1 - κ u * hsq

end main

section count

variable {d : F} [hd : Fact (∀ r : F, r ^ 2 ≠ d + 0 * r)]

lemma d_not_square : ¬ IsSquare d := by
  rintro ⟨r, hr⟩; exact hd.out r (by rw [hr]; ring)

lemma d_ne_zero : d ≠ 0 := by
  intro h; exact hd.out 0 (by rw [h]; ring)

lemma qc_inv (z : F) : q z⁻¹ = q z := by
  by_cases hz : z = 0
  · simp [hz]
  · have h1 : q z⁻¹ * q z = 1 := by rw [← map_mul, inv_mul_cancel₀ hz, map_one]
    have h2 : q z * q z = 1 := by rw [← pow_two]; exact quadraticChar_sq_one hz
    linear_combination (q z) * h1 - (q z⁻¹) * h2 + (q z⁻¹ - q z) * 0

variable (hF : ringChar F ≠ 2)
include hF

/-- The number of elements of the norm-one torus with a given trace. -/
lemma card_torus_trace (t : F) :
    ((#{u : QA d | nm d u = 1 ∧ tr d u = t} : ℕ) : ℤ) = 1 - q (t ^ 2 - 4) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hd0 : d ≠ 0 := d_ne_zero
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have ht : t / 2 * (t / 2) * 4 = t ^ 2 := by field_simp; ring
  have hcount : #{u : QA d | nm d u = 1 ∧ tr d u = t} =
      #{s : F | s ^ 2 = (t ^ 2 - 4) / (4 * d)} := by
    refine Finset.card_nbij' (fun u => u.im) (fun s => ⟨t / 2, s⟩) ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_coe, Finset.mem_filter] at hu
      rw [Finset.mem_coe, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, nm, tr] at hu ⊢
      obtain ⟨h1, h2'⟩ := hu
      have hre : u.re = t / 2 := by field_simp; linear_combination h2'
      rw [hre] at h1
      rw [eq_div_iff (mul_ne_zero h4 hd0)]
      linear_combination (-4) * h1 + ht
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_filter] at hs
      rw [Finset.mem_coe, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, nm, tr] at hs ⊢
      refine ⟨?_, by field_simp⟩
      have hs' : s ^ 2 * (4 * d) = t ^ 2 - 4 := by rw [hs]; field_simp
      apply mul_left_cancel₀ h4
      linear_combination ht - hs'
    · intro u hu
      rw [Finset.mem_coe, Finset.mem_filter] at hu
      simp only [Finset.mem_univ, true_and, nm, tr] at hu
      ext
      · show t / 2 = u.re
        field_simp; linear_combination -hu.2
      · rfl
    · intro s _; rfl
  have hq4d : q (4 * d) = -1 := by
    rw [map_mul, show (4 : F) = 2 ^ 2 by norm_num, quadraticChar_sq_one' h2, one_mul,
      quadraticChar_neg_one_iff_not_isSquare.mpr d_not_square]
  rw [hcount, show #{s : F | s ^ 2 = (t ^ 2 - 4) / (4 * d)} =
      #({x : F | x ^ 2 = (t ^ 2 - 4) / (4 * d)}.toFinset) by congr 1; ext; simp,
    quadraticChar_card_sqrts hF, div_eq_mul_inv, map_mul, qc_inv, hq4d]
  ring

end count

section torus

variable {d : F} [hd : Fact (∀ r : F, r ^ 2 ≠ d + 0 * r)]
variable (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ) (χ : MulChar F ℂ) (κ : MulChar (QA d) ℂ)
variable (hχ : ∀ n : F, χ n ^ 2 = ηc n) (hχm : χ (-1) = -1)
variable (hκ1 : ∀ c : F, κ (algebraMap F (QA d) c) = χ⁻¹ c)
variable (hκ2 : ∀ x : QA d, κ x ^ 2 = χ (nm d x))

lemma ηc_mul (a b : F) : ηc (a * b) = ηc a * ηc b := by
  simp [ηc, map_mul]

lemma ηc_zero : ηc (0 : F) = 0 := by simp [ηc]

/-- The twisted quadratic Gauss sum. -/
lemma gauss_scale {c : F} (hc : c ≠ 0) :
    ∑ w, ηc w * ψ (c * w) = ηc c * ∑ w, ηc w * ψ w := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Units.mulLeft (Units.mk0 c hc)) _ _ (fun w => ?_)
  simp only [Units.mulLeft_apply, Units.val_mk0]
  rw [ηc_mul]
  have h := ηc_sq hc
  linear_combination (-(ηc w * ψ (c * w))) * h

include hχ hχm hκ1 hκ2 in
/-- `κ(-1) = -1`. -/
lemma κ_neg_one : κ (-1) = -1 := by
  have := hκ1 (-1)
  rw [map_neg, map_one] at this
  rw [this, MulChar.inv_apply', inv_neg, inv_one, hχm]

include hF hχ hχm hκ1 hκ2 in
/-- **Torus lemma.** -/
lemma torus_sum {c : F} (hc : c ≠ 0) :
    ∑ u ∈ {u : QA d | nm d u = 1}, κ u * ψ (c * tr d u) =
      ηc c * (∑ w, ηc w * ψ w) * (ψ (-2 * c) - ψ (2 * c)) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hd0 : d ≠ 0 := d_ne_zero
  have hηm : ηc (-1 : F) = 1 := by rw [← hχ, hχm]; norm_num
  let k : F → ℂ := fun t => if t = -2 then -1 else ηc (t + 2)
  -- κ is a function of the trace on the torus
  have hk : ∀ u : QA d, nm d u = 1 → κ u = k (tr d u) := by
    intro u hu
    by_cases ht : tr d u = -2
    · have hre : u.re = -1 := by
        simp only [tr] at ht; apply mul_left_cancel₀ h2; linear_combination ht
      have him : u.im = 0 := by
        simp only [nm, hre] at hu
        have : d * (u.im * u.im) = 0 := by linear_combination -hu
        exact mul_self_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd0)
      have hu1 : u = -1 := by ext <;> simp [hre, him]
      simp only [k]
      rw [if_pos ht, hu1]
      exact κ_neg_one χ κ hχ hχm hκ1 hκ2
    · have hu1 : u ≠ -1 := by
        rintro rfl; apply ht; norm_num [tr]
      simp only [k]
      rw [if_neg ht]
      exact κ_torus χ κ hχ hκ1 hκ2 hu hu1
  -- group by the trace
  have S1 : ∑ u ∈ {u : QA d | nm d u = 1}, κ u * ψ (c * tr d u) =
      ∑ t, ((#{u : QA d | nm d u = 1 ∧ tr d u = t} : ℕ) : ℂ) * k t * ψ (c * t) := by
    rw [← Finset.sum_fiberwise _ (tr d)]
    refine Fintype.sum_congr _ _ (fun t => ?_)
    rw [Finset.filter_filter]
    rw [Finset.sum_congr rfl (g := fun _ => k t * ψ (c * t))]
    · rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    · intro u hu
      rw [Finset.mem_filter] at hu
      rw [hk u hu.2.1, hu.2.2]
  -- the count and the pointwise identity
  have S2 : ∀ t : F, ((#{u : QA d | nm d u = 1 ∧ tr d u = t} : ℕ) : ℂ) * k t =
      ηc (t + 2) - ηc (t - 2) := by
    intro t
    have hcard := card_torus_trace hF (d := d) t
    have hcardC : ((#{u : QA d | nm d u = 1 ∧ tr d u = t} : ℕ) : ℂ) = 1 - ηc (t ^ 2 - 4) := by
      have := congrArg (fun z : ℤ => (z : ℂ)) hcard
      simpa [ηc] using this
    rw [hcardC, show t ^ 2 - 4 = (t - 2) * (t + 2) by ring, ηc_mul]
    by_cases ht : t = -2
    · subst ht
      simp only [k, ite_true]
      rw [show (-2 : F) + 2 = 0 by ring, ηc_zero, show (-2 : F) - 2 = -1 * 4 by ring, ηc_mul, hηm,
        show (4 : F) = 2 ^ 2 by norm_num]
      simp [ηc, quadraticChar_sq_one' h2]
    · simp only [k]
      rw [if_neg ht]
      have hne : t + 2 ≠ 0 := fun h => ht (by linear_combination h)
      have := ηc_sq hne
      linear_combination (-(ηc (t - 2))) * this
  rw [S1]
  simp_rw [S2]
  -- shift
  have S3 : ∀ e : F, ∑ t, ηc (t + e) * ψ (c * t) = ψ (-(c * e)) * (ηc c * ∑ w, ηc w * ψ w) := by
    intro e
    rw [← gauss_scale ψ hc, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight e) _ _ (fun t => ?_)
    simp only [Equiv.coe_addRight]
    rw [show c * (t + e) = c * t + c * e by ring, AddChar.map_add_eq_mul,
      show -(c * e) = c * (-e) by ring]
    rw [show ψ (c * (-e)) * (ηc (t + e) * (ψ (c * t) * ψ (c * e))) =
      ηc (t + e) * ψ (c * t) * (ψ (c * e) * ψ (c * (-e))) by ring,
      ← AddChar.map_add_eq_mul, show c * e + c * (-e) = 0 by ring, AddChar.map_zero_eq_one, mul_one]
  have S4 : ∑ t, (ηc (t + 2) - ηc (t - 2)) * ψ (c * t) =
      ∑ t, ηc (t + 2) * ψ (c * t) - ∑ t, ηc (t + -2) * ψ (c * t) := by
    rw [← Finset.sum_sub_distrib]
    refine Fintype.sum_congr _ _ (fun t => ?_)
    rw [show t + -2 = t - 2 by ring]; ring
  rw [S4, S3, S3]
  rw [show -(c * 2) = -2 * c by ring, show -(c * -2) = 2 * c by ring]
  ring

end torus

section identity

variable {d : F} [hd : Fact (∀ r : F, r ^ 2 ≠ d + 0 * r)]
variable (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ) (χ : MulChar F ℂ) (κ : MulChar (QA d) ℂ)
variable (hχ : ∀ n : F, χ n ^ 2 = ηc n) (hχm : χ (-1) = -1) (hχ2 : χ 2 ^ 2 = -1)
variable (hκ1 : ∀ c : F, κ (algebraMap F (QA d) c) = χ⁻¹ c)
variable (hκ2 : ∀ x : QA d, κ x ^ 2 = χ (nm d x))

/-- The Bessel function: the fibre sum over the norm. -/
noncomputable def jsum (m : F) : ℂ := ∑ x ∈ {x : QA d | nm d x = m}, κ x * ψ (tr d x)

/-- The root sum. -/
noncomputable def rsum (n : F) : ℂ := ∑ y ∈ {y : F | y ^ 2 = n}, χ y * ψ y

lemma nm_eq_zero_iff {x : QA d} : nm d x = 0 ↔ x = 0 := by
  rw [nm_eq_norm]; exact norm_eq_zero_iff_eq_zero

include hF hχ hχm hχ2 hκ1 hκ2 in
/-- **The pointwise (Bessel) identity.** -/
theorem jsum_eq (m : F) :
    jsum ψ κ m = χ 2 * (∑ w, ηc w * ψ w) * rsum ψ χ (4 * m) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  set τ := ∑ w, ηc w * ψ w with hτ
  by_cases hm0 : m = 0
  · subst hm0
    have hj : jsum ψ κ (0 : F) = 0 := by
      rw [jsum]
      have : ({x : QA d | nm d x = 0} : Finset (QA d)) = {0} := by
        ext x; simp [nm_eq_zero_iff]
      rw [this, Finset.sum_singleton, MulChar.map_zero, zero_mul]
    have hr : rsum ψ χ (4 * 0 : F) = 0 := by
      rw [rsum, mul_zero]
      have : ({y : F | y ^ 2 = 0} : Finset F) = {0} := by
        ext y; simp
      rw [this, Finset.sum_singleton, MulChar.map_zero, zero_mul]
    rw [hj, hr, mul_zero]
  by_cases hsq : IsSquare m
  · obtain ⟨c, hc⟩ := hsq
    have hc0 : c ≠ 0 := by rintro rfl; exact hm0 (by rw [hc]; ring)
    -- the fibre over c² is c times the torus
    have hj : jsum ψ κ m = χ⁻¹ c * ∑ u ∈ {u : QA d | nm d u = 1}, κ u * ψ (c * tr d u) := by
      rw [jsum, Finset.mul_sum]
      refine (Finset.sum_nbij' (fun u => algebraMap F (QA d) c * u)
        (fun x => algebraMap F (QA d) c⁻¹ * x) ?_ ?_ ?_ ?_ ?_).symm
      · intro u hu
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [nm_mul, hu.2, hc]; simp [nm]
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [nm_mul, hx.2, hc]; simp [nm]; field_simp
      · intro u _
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
      · intro x _
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
      · intro u _
        rw [map_mul κ, hκ1]
        simp only [tr, re_mul, algebraMap_re, algebraMap_im, mul_zero, zero_mul, add_zero]
        rw [show 2 * (c * u.re) = c * (2 * u.re) by ring]; ring
    rw [hj, torus_sum hF ψ χ κ hχ hχm hκ1 hκ2 hc0]
    -- the root side
    have hne : (2 * c) ≠ -(2 * c) := by
      intro h
      have : (2 : F) * (2 * c) = 0 := by linear_combination h
      exact mul_ne_zero h2 (mul_ne_zero h2 hc0) this
    have hroots : ({y : F | y ^ 2 = 4 * m} : Finset F) = {2 * c, -(2 * c)} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [hc, show 4 * (c * c) = (2 * c) ^ 2 by ring, sq_eq_sq_iff_eq_or_eq_neg]
    rw [rsum, hroots, Finset.sum_pair hne]
    have hinv : χ⁻¹ c * χ c = 1 := by
      rw [MulChar.inv_apply', ← map_mul, inv_mul_cancel₀ hc0, map_one]
    have hneg : χ (-(2 * c)) = -χ (2 * c) := by
      rw [show -(2 * c) = -1 * (2 * c) by ring, map_mul, hχm]; ring
    have hψ : ψ (-(2 * c)) = ψ (-2 * c) := by ring_nf
    rw [hneg, hψ, map_mul χ 2 c, ← hχ c]
    linear_combination (χ c * τ * (ψ (-2 * c) - ψ (2 * c))) * hinv +
      (χ c * τ * (ψ (-2 * c) - ψ (2 * c))) * hχ2
  · -- nonsquare: conjugation is a sign-reversing involution of the fibre
    have hηm : ηc m = -1 := by
      simp [ηc, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
    have hj : jsum ψ κ m = 0 := by
      rw [jsum]
      refine Finset.sum_involution (fun x _ => star x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        have hx0 : x ≠ 0 := by rintro rfl; apply hm0; rw [← hx.2]; simp [nm]
        rw [κ_star χ κ hχ hκ1 hκ2 hx0, hx.2, hηm, tr_star]; ring
      · intro x hx _ h
        rw [Finset.mem_filter] at hx
        apply hsq
        refine ⟨x.re, ?_⟩
        have him : x.im = 0 := by
          have := congrArg QuadraticAlgebra.im h
          simp only [im_star] at this
          have h2x : (2 : F) * x.im = 0 := by linear_combination -this
          exact (mul_eq_zero.mp h2x).resolve_left h2
        rw [← hx.2]; simp [nm, him]
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, by rw [nm_star]; exact hx.2⟩
      · intro x _; exact star_star x
    have hr : rsum ψ χ (4 * m) = 0 := by
      rw [rsum]
      have : ({y : F | y ^ 2 = 4 * m} : Finset F) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy; apply hsq
        refine ⟨y / 2, ?_⟩
        field_simp; linear_combination -hy
      rw [this, Finset.sum_empty]
    rw [hj, hr, mul_zero]

include hF hχ hχm hχ2 hκ1 hκ2 in
/-- **The inert case of the uniform octic identity.** For every `b ∈ F`,
`∑_{x ∈ A} κ(x) ψ(Tr x + 4 b N x) = χ(2) τ(η) ∑_{y ∈ F} χ(y) ψ(b y² + y)`. -/
theorem inert_identity (b : F) :
    ∑ x : QA d, κ x * ψ (tr d x + 4 * b * nm d x) =
      χ 2 * (∑ w, ηc w * ψ w) * ∑ y, χ y * ψ (b * y ^ 2 + y) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  -- group the left side by the norm
  have L : ∑ x : QA d, κ x * ψ (tr d x + 4 * b * nm d x) =
      ∑ m, ψ (4 * b * m) * jsum ψ κ m := by
    rw [← Finset.sum_fiberwise Finset.univ (nm d)]
    refine Fintype.sum_congr _ _ (fun m => ?_)
    rw [jsum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Finset.mem_filter] at hx
    rw [hx.2, AddChar.map_add_eq_mul]; ring
  -- group the right side by y²
  have R : ∑ y, χ y * ψ (b * y ^ 2 + y) = ∑ n, ψ (b * n) * rsum ψ χ n := by
    rw [← Finset.sum_fiberwise Finset.univ (fun y : F => y ^ 2)]
    refine Fintype.sum_congr _ _ (fun n => ?_)
    rw [rsum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    rw [Finset.mem_filter] at hy
    rw [← hy.2, AddChar.map_add_eq_mul]; ring
  rw [L, R]
  simp_rw [jsum_eq hF ψ χ κ hχ hχm hχ2 hκ1 hκ2]
  rw [Finset.mul_sum _ (fun n => ψ (b * n) * rsum ψ χ n)]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ (4 : F) h4)
    (fun m => ψ (4 * b * m) * (χ 2 * (∑ w, ηc w * ψ w) * rsum ψ χ (4 * m)))
    (fun n => χ 2 * (∑ w, ηc w * ψ w) * (ψ (b * n) * rsum ψ χ n)) (fun m => ?_)
  show _ = _ * (ψ (b * (4 * m)) * rsum ψ χ (4 * m))
  rw [show b * (4 * m) = 4 * b * m by ring]; ring

end identity

section card

/-- For `|F| ≡ 5 (mod 8)` and `χ² = η`: `χ(-1) = -1` and `χ(2)² = -1`. -/
theorem chi_facts (h5 : Fintype.card F % 8 = 5) (χ : MulChar F ℂ)
    (hχ : ∀ n : F, χ n ^ 2 = ηc n) : χ (-1) = -1 ∧ χ 2 ^ 2 = -1 := by
  have hF : ringChar F ≠ 2 := by
    intro h
    have := FiniteField.even_card_of_char_two h
    omega
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr (by omega)
    have hi0 : i ≠ 0 := by rintro rfl; simp at hi
    have hqi : q i = -1 := by
      have hE := quadraticChar_eq_pow_of_char_ne_two' hF i
      obtain ⟨k, hk⟩ : ∃ k, Fintype.card F = 8 * k + 5 := ⟨Fintype.card F / 8, by omega⟩
      have hexp : Fintype.card F / 2 = 2 * (2 * k + 1) := by omega
      rw [hexp, pow_mul, sq, ← hi, Odd.neg_one_pow ⟨k, rfl⟩] at hE
      rcases quadraticChar_dichotomy hi0 with h | h
      · rw [h] at hE
        exfalso
        have : (2 : F) = 0 := by
          have := hE; push_cast at this; linear_combination this
        exact h2 this
      · exact h
    have : χ (-1) = χ i ^ 2 := by rw [hi, map_mul, sq]
    rw [this, hχ i, ηc, hqi]; push_cast; ring
  · rw [hχ 2, ηc, quadraticChar_neg_one_iff_not_isSquare.mpr]
    · push_cast; ring
    · rw [FiniteField.isSquare_two_iff]; omega

/-- **The inert identity for `|F| ≡ 5 (mod 8)`.** -/
theorem inert_identity_of_card {d : F} [Fact (∀ r : F, r ^ 2 ≠ d + 0 * r)]
    (h5 : Fintype.card F % 8 = 5) (ψ : AddChar F ℂ) (χ : MulChar F ℂ) (κ : MulChar (QA d) ℂ)
    (hχ : ∀ n : F, χ n ^ 2 = ηc n)
    (hκ1 : ∀ c : F, κ (algebraMap F (QA d) c) = χ⁻¹ c)
    (hκ2 : ∀ x : QA d, κ x ^ 2 = χ (nm d x)) (b : F) :
    ∑ x : QA d, κ x * ψ (tr d x + 4 * b * nm d x) =
      χ 2 * (∑ w, ηc w * ψ w) * ∑ y, χ y * ψ (b * y ^ 2 + y) := by
  have hF : ringChar F ≠ 2 := by
    intro h
    have := FiniteField.even_card_of_char_two h
    omega
  obtain ⟨hm, h2⟩ := chi_facts h5 χ hχ
  exact inert_identity hF ψ χ κ hχ hm h2 hκ1 hκ2 b

end card

end OverZ
