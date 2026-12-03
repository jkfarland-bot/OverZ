module

public import Mathlib

@[expose] public section

/-!
# OverZ: statements

This file is the statement surface for the Palomar registry. It restates, with their exact library
definitions, the objects the results are about, and states each result with `sorry`.
`Solution.lean` proves every statement below with the same name and type, using the development in
`OverZ/`. The statements are grouped by the development file that proves them.

## Definitions

* `W χ ψ b = ∑ y, χ y * ψ (b * y ^ 2 + y)`, the Weil sum with quadratic phase, for a finite
  commutative ring `R`, a multiplicative character `χ` and an additive character `ψ` of `R`.
* `G ψ b = ∑ y, ψ (b * y ^ 2)`, the quadratic Gauss sum.
* `HasExpansion χ ψ`: `∑ h, χ⁻¹ h * ψ (h * y) = χ y * τ(χ⁻¹, ψ)` for every `y`.
* `ηc`, the quadratic character of a finite field with complex values.
* `QA d = QuadraticAlgebra F d 0`, the quadratic extension `F[ω]`, `ω² = d`, with `tr` and `nm` its
  trace and norm to `F`; for `d` a nonsquare (the `Fact` hypothesis) it is the field `F_{q²}`.
* `jsum ψ κ m`, the sum of `κ x ψ(tr x)` over the fibre `nm x = m` (a Bessel-type sum), and
  `rsum ψ χ n`, the sum of `χ y ψ(y)` over the square roots `y` of `n`.
* `Asum s ξ = (1/2) ∑ x, s x * ξ x`, the parity-weighted character sum, and `par x = (-1)^(x.val)`,
  the parity of the least nonnegative residue modulo `p`.

The quadratic Gauss sum `τ(η) = ∑ w, ηc w * ψ w` stands in for `√q`; the two are equal for the
standard additive character by Gauss's sign theorem, which is not formalized.
-/

-- From OverZ/PhaseLaw.lean
section PhaseLawStatements

open Finset ComplexConjugate

namespace OverZ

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

/-- **Phase law.** -/
theorem phase_law [DecidableEq R] (χ : MulChar R ℂ) (ψ : AddChar R ℂ) (hχ : HasExpansion χ ψ)
    {b K : R} (hK : 4 * b * K = 1) :
    gaussSum χ⁻¹ ψ * W χ ψ b = G ψ b * χ⁻¹ (2 * b) * ψ (-K) * conj (W χ ψ b) := by
  sorry

end OverZ

end PhaseLawStatements

-- From OverZ/Expansion.lean
section ExpansionStatements

open Finset ComplexConjugate

namespace OverZ

/-- Nontrivial characters of a finite field have the Gauss-sum expansion. -/
theorem hasExpansion_of_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : MulChar F ℂ) (hχ : χ ≠ 1) (ψ : AddChar F ℂ) : HasExpansion χ ψ := by
  sorry

/-- Primitive Dirichlet characters have the Gauss-sum expansion. -/
theorem hasExpansion_of_isPrimitive {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (ψ : AddChar (ZMod N) ℂ) : HasExpansion χ ψ := by
  sorry

end OverZ

end ExpansionStatements

-- From OverZ/Mellin.lean
section MellinStatements

set_option linter.unusedSectionVars false

open Finset

namespace OverZ

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable instance instFintypeMulChar : Fintype (MulChar F ℂ) := .ofFinite _

/-- **Mellin form.** For `b ≠ 0`, `∑_φ φ(b) τ(φ⁻¹, ψ) τ(χ φ², ψ) = (|F| - 1) W(b)`; at `b = 0` the
left side vanishes. -/
theorem mellin (χ : MulChar F ℂ) (ψ : AddChar F ℂ) {b : F} (hb : b ≠ 0) :
    ∑ φ : MulChar F ℂ, φ b * gaussSum φ⁻¹ ψ * gaussSum (χ * φ ^ 2) ψ =
      ((Fintype.card F - 1 : ℕ) : ℂ) * W χ ψ b := by
  sorry

end OverZ

end MellinStatements

-- From OverZ/Mult.lean
section MultStatements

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
  sorry

/-- **Sign symmetry.** -/
theorem W_neg {R : Type*} [CommRing R] [Fintype R] (χ : MulChar R ℂ) (ψ : AddChar R ℂ) (b : R) :
    W χ ψ (-b) = χ (-1) * conj (W χ⁻¹ ψ b) := by
  sorry

end OverZ

end MultStatements

-- From OverZ/Salie.lean
section SalieStatements

open Finset

namespace OverZ

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "q" => quadraticChar F

variable (hF : ringChar F ≠ 2)

include hF

/-- The number of roots of `z² - y z + c` is `q (y² - 4c) + 1`. -/
lemma card_roots (y c : F) :
    ((#{z : F | z ^ 2 - y * z + c = 0} : ℕ) : ℤ) = q (y ^ 2 - 4 * c) + 1 := by
  sorry

/-- Roots of `z² - y z + c` against square roots of `c`. -/
lemma sum_roots (y c : F) (hc : c ≠ 0) :
    ∑ z ∈ {z : F | z ^ 2 - y * z + c = 0}, q z =
      ∑ s ∈ {s : F | s ^ 2 = c}, q (y - 2 * s) := by
  sorry

/-- The fibres of `x ↦ a x + b x⁻¹` against the roots of `z² - y z + ab`. -/
lemma sum_fibre {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (y : F) :
    ∑ x ∈ {x : F | a * x + b * x⁻¹ = y}, q x =
      q a * ∑ z ∈ {z : F | z ^ 2 - y * z + a * b = 0}, q z := by
  sorry

variable (ψ : AddChar F ℂ)

/-- **Salié's evaluation.** For `a ≠ 0` and `b ≠ 0`,
`∑ x, η(x) ψ(a x + b/x) = η(a) τ(η, ψ) ∑_{y² = 4ab} ψ(y)`, with `η` the quadratic character. -/
theorem salie {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ x, (q x : ℂ) * ψ (a * x + b * x⁻¹) =
      (q a : ℂ) * (∑ x, (q x : ℂ) * ψ x) * ∑ y ∈ {y : F | y ^ 2 = 4 * a * b}, ψ y := by
  sorry

end OverZ

end SalieStatements

-- From OverZ/Inert.lean
section InertStatements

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

end setup

section main

variable {d : F} [hd : Fact (∀ r : F, r ^ 2 ≠ d + 0 * r)]

variable (χ : MulChar F ℂ) (κ : MulChar (QA d) ℂ)

variable (hχ : ∀ n : F, χ n ^ 2 = ηc n)

variable (hκ1 : ∀ c : F, κ (algebraMap F (QA d) c) = χ⁻¹ c)

variable (hκ2 : ∀ x : QA d, κ x ^ 2 = χ (nm d x))

include hχ hκ1 hκ2 in
/-- Conjugation multiplies `κ` by `η ∘ N`. -/
lemma κ_star {x : QA d} (hx : x ≠ 0) : κ (star x) = κ x * ηc (nm d x) := by
  sorry

include hχ hκ1 hκ2 in
/-- **Hilbert 90 with `x = 1 + u`**: on the norm-one torus, `κ(u) = η(Tr u + 2)` for `u ≠ -1`. -/
lemma κ_torus {u : QA d} (hu : nm d u = 1) (hu1 : u ≠ -1) : κ u = ηc (tr d u + 2) := by
  sorry

end main

section count

variable {d : F} [hd : Fact (∀ r : F, r ^ 2 ≠ d + 0 * r)]

variable (hF : ringChar F ≠ 2)

include hF

/-- The number of elements of the norm-one torus with a given trace. -/
lemma card_torus_trace (t : F) :
    ((#{u : QA d | nm d u = 1 ∧ tr d u = t} : ℕ) : ℤ) = 1 - q (t ^ 2 - 4) := by
  sorry

end count

section torus

variable {d : F} [hd : Fact (∀ r : F, r ^ 2 ≠ d + 0 * r)]

variable (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ) (χ : MulChar F ℂ) (κ : MulChar (QA d) ℂ)

variable (hχ : ∀ n : F, χ n ^ 2 = ηc n) (hχm : χ (-1) = -1)

variable (hκ1 : ∀ c : F, κ (algebraMap F (QA d) c) = χ⁻¹ c)

variable (hκ2 : ∀ x : QA d, κ x ^ 2 = χ (nm d x))

include hχ hχm hκ1 hκ2 in
/-- `κ(-1) = -1`. -/
lemma κ_neg_one : κ (-1) = -1 := by
  sorry

include hF hχ hχm hκ1 hκ2 in
/-- **Torus lemma.** -/
lemma torus_sum {c : F} (hc : c ≠ 0) :
    ∑ u ∈ {u : QA d | nm d u = 1}, κ u * ψ (c * tr d u) =
      ηc c * (∑ w, ηc w * ψ w) * (ψ (-2 * c) - ψ (2 * c)) := by
  sorry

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

include hF hχ hχm hχ2 hκ1 hκ2 in
/-- **The pointwise (Bessel) identity.** -/
theorem jsum_eq (m : F) :
    jsum ψ κ m = χ 2 * (∑ w, ηc w * ψ w) * rsum ψ χ (4 * m) := by
  sorry

include hF hχ hχm hχ2 hκ1 hκ2 in
/-- **The inert case of the uniform octic identity.** For every `b ∈ F`,
`∑_{x ∈ A} κ(x) ψ(Tr x + 4 b N x) = χ(2) τ(η) ∑_{y ∈ F} χ(y) ψ(b y² + y)`. -/
theorem inert_identity (b : F) :
    ∑ x : QA d, κ x * ψ (tr d x + 4 * b * nm d x) =
      χ 2 * (∑ w, ηc w * ψ w) * ∑ y, χ y * ψ (b * y ^ 2 + y) := by
  sorry

end identity

section card

/-- **The inert identity for `|F| ≡ 5 (mod 8)`.** -/
theorem inert_identity_of_card {d : F} [Fact (∀ r : F, r ^ 2 ≠ d + 0 * r)]
    (h5 : Fintype.card F % 8 = 5) (ψ : AddChar F ℂ) (χ : MulChar F ℂ) (κ : MulChar (QA d) ℂ)
    (hχ : ∀ n : F, χ n ^ 2 = ηc n)
    (hκ1 : ∀ c : F, κ (algebraMap F (QA d) c) = χ⁻¹ c)
    (hκ2 : ∀ x : QA d, κ x ^ 2 = χ (nm d x)) (b : F) :
    ∑ x : QA d, κ x * ψ (tr d x + 4 * b * nm d x) =
      χ 2 * (∑ w, ηc w * ψ w) * ∑ y, χ y * ψ (b * y ^ 2 + y) := by
  sorry

end card

end OverZ

end InertStatements

-- From OverZ/Split.lean
section SplitStatements

set_option linter.unusedSectionVars false

open Finset

namespace OverZ

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "q" => quadraticChar F

variable (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ) (ρ : MulChar F ℂ)

variable (hρ : ∀ n : F, ρ n ^ 4 = ηc n) (h2sq : ηc (2 : F) = 1)

include hF hρ h2sq in
/-- **The split case of the uniform identity.** -/
theorem split_identity (b : F) :
    ∑ x, ∑ y, ρ x * ρ y ^ 5 * ψ (x + y + 4 * b * (x * y)) =
      ρ 2 ^ 2 * (∑ w, ηc w * ψ w) * ∑ y, ρ y ^ 2 * ψ (b * y ^ 2 + y) := by
  sorry

/-- **The split identity for `|F| ≡ 1 (mod 8)`.** -/
theorem split_identity_of_card (h1 : Fintype.card F % 8 = 1) (ψ : AddChar F ℂ) (ρ : MulChar F ℂ)
    (hρ : ∀ n : F, ρ n ^ 4 = ηc n) (b : F) :
    ∑ x, ∑ y, ρ x * ρ y ^ 5 * ψ (x + y + 4 * b * (x * y)) =
      ρ 2 ^ 2 * (∑ w, ηc w * ψ w) * ∑ y, ρ y ^ 2 * ψ (b * y ^ 2 + y) := by
  sorry

end OverZ

end SplitStatements

-- From OverZ/Oct.lean
section OctStatements

namespace OverZ

/-- **Lemma Oct, inert case.** If `x^(q-1) = 1` and `q ≡ 5 (mod 8)`, then
`x^((q²-1)/8) = (x^((q-1)/4))³`. -/
theorem oct_inert {E : Type*} [Monoid E] {q : ℕ} (hq : q % 8 = 5) {x : E}
    (hx : x ^ (q - 1) = 1) : x ^ ((q ^ 2 - 1) / 8) = (x ^ ((q - 1) / 4)) ^ 3 := by
  sorry

/-- **Lemma Oct, split case.** If `ρ² = χ` and `χ⁴ = 1` pointwise, then `ρ⁶ = χ³`. -/
theorem oct_split {E : Type*} [Monoid E] {ρ χ : E} (h : ρ ^ 2 = χ) : ρ ^ 6 = χ ^ 3 := by
  sorry

end OverZ

end OctStatements

-- From OverZ/ExpFam.lean
section ExpFamStatements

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
  sorry

section parity

variable {p : ℕ} [hp : Fact p.Prime]

/-- The parity of the least nonnegative residue. -/
noncomputable def par (x : ZMod p) : ℂ := (-1) ^ x.val

/-- **The exponent family as a full sum.** For `e ≥ 1` and `χ` odd,
`∑_{0<n<p/2} χ(n) (-1)^⌊n^(2e)/p⌋ = (1/2) ∑_x χ(x) s(x) s(x^(2e))`. -/
theorem expfam_half (hp2 : p ≠ 2) {e : ℕ} (he : 1 ≤ e) (χ : MulChar (ZMod p) ℂ)
    (hχ : χ (-1) = -1) :
    ∑ n ∈ Finset.Icc 1 ((p - 1) / 2), χ (n : ZMod p) * (-1 : ℂ) ^ (n ^ (2 * e) / p) =
      (1 / 2) * ∑ x : ZMod p, χ x * par x * par (x ^ (2 * e)) := by
  sorry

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
  sorry

end parity

end OverZ

end ExpFamStatements
