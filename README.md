# OverZ

Lean 4 / Mathlib formalization of the exact identities behind the over-Z paper on the Weil sums
`W(b) = ∑_y χ(y) e((b y² + y)/q)` of the band-parity companion. This is work in progress.

Lean v4.35.0, Mathlib v4.35.0. The theorems depend only on `propext`, `Classical.choice` and
`Quot.sound`.

## Proved so far

| file | content |
|---|---|
| `OverZ/PhaseLaw.lean` | the phase law `τ(χ⁻¹) W(b) = G(b) χ⁻¹(2b) ψ(-1/(4b)) conj W(b)`, for any finite commutative ring and any character with the Gauss-sum expansion |
| `OverZ/Expansion.lean` | the Gauss-sum expansion for nontrivial characters of finite fields and for primitive Dirichlet characters |
| `OverZ/Salie.lean` | Salié's evaluation `∑ η(x) ψ(ax + b/x) = η(a) τ(η) ∑_{y² = 4ab} ψ(y)` |
| `OverZ/Inert.lean` | the inert case of the uniform octic identity, sign included (`inert_identity_of_card`, for `|F| ≡ 5 mod 8`) |
| `OverZ/Split.lean` | the split case (`split_identity_of_card`, for `|F| ≡ 1 mod 8`) |
| `OverZ/Mellin.lean` | the Mellin form `∑_φ φ(b) τ(φ⁻¹) τ(χφ²) = (|F| - 1) W(b)` |
| `OverZ/ExpFam.lean` | the exponent family: `∑_{0<n<p/2} χ(n)(-1)^⌊n^(2m)/p⌋` as a full parity sum, and the exact rank-3 formula (`expfam_rank3`, `p ≡ 13 mod 24`) |
| `OverZ/Mult.lean` | the product formula for `W` over a ring decomposition (the CRT step), and the sign symmetry `W_χ(-b) = χ(-1) conj W_{χ⁻¹}(b)` |
| `OverZ/Oct.lean` | Lemma Oct: the octic symbol restricted to the quartic one (inert and split) |

The inert case follows an elementary proof. Fibre by fibre over the norm:
- over a nonsquare, conjugation reverses the sign;
- over a square `c²`, the fibre is `c` times the norm-one torus, where Hilbert 90 with the explicit element `1 + u` gives `κ(u) = η(Tr u + 2)`.

The identities are stated with the quadratic Gauss sum `τ(η)` in place of `√q`; the two are equal by
Gauss's sign theorem, which is not in Mathlib.

See `PLAN.md` for what is still to do.

## AI assistance

The Lean code is written by Claude (Anthropic) under the author's direction and checked by the Lean
kernel.

## Author

Joseph S. Farland (ORCID [0009-0007-6809-804X](https://orcid.org/0009-0007-6809-804X)). Apache-2.0.
