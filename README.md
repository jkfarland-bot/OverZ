# OverZ

Lean 4 / Mathlib formalization of the exact identities for the quartic Weil sums
`W(b) = ∑_y χ(y) e((b y² + y)/q)` of the band-parity companion, from the paper *The quartic Weil sums
as octic Gauss sums: an exact theory, with applications* (J. S. Farland, 2026).

Lean v4.35.0, Mathlib v4.35.0. The theorems depend only on `propext`, `Classical.choice` and
`Quot.sound`.

## Contents

| file | content |
|---|---|
| `OverZ/PhaseLaw.lean` | the phase law `τ(χ⁻¹) W(b) = G(b) χ⁻¹(2b) ψ(-K) conj W(b)` for every `b` and `K` with `4bK = 1` (so `4b` is a unit), for any finite commutative ring and any character with the Gauss-sum expansion |
| `OverZ/Expansion.lean` | the Gauss-sum expansion for nontrivial characters of finite fields and for primitive Dirichlet characters |
| `OverZ/Salie.lean` | Salié's evaluation `∑ η(x) ψ(ax + b/x) = η(a) τ(η) ∑_{y² = 4ab} ψ(y)` for `a ≠ 0` and `b ≠ 0` (`η` the quadratic character, `τ(η) = ∑ η(x) ψ(x)`) |
| `OverZ/Inert.lean` | the inert case of the uniform octic identity, sign included (`inert_identity_of_card`, for `|F| ≡ 5 mod 8`) |
| `OverZ/Split.lean` | the split case (`split_identity_of_card`, for `|F| ≡ 1 mod 8`) |
| `OverZ/Mellin.lean` | the Mellin form `∑_φ φ(b) τ(φ⁻¹) τ(χφ²) = (|F| - 1) W(b)` for `b ≠ 0` (at `b = 0` the left side vanishes) |
| `OverZ/ExpFam.lean` | the exponent family, for an odd prime `p`, a character `χ` with `χ(-1) = -1` and `m ≥ 1`: `∑_{0<n<p/2} χ(n)(-1)^⌊n^(2m)/p⌋` as a full parity sum, and the exact rank-3 formula (`expfam_rank3`, `p ≡ 13 mod 24`, `m = (p-1)/12`) |
| `OverZ/Mult.lean` | the product formula for `W` over a ring decomposition (the CRT step), and the sign symmetry `W_χ(-b) = χ(-1) conj W_{χ⁻¹}(b)` |
| `OverZ/Oct.lean` | Lemma Oct: the octic symbol restricted to the quartic one (inert and split) |

The inert case follows an elementary proof. Fibre by fibre over the norm:
- over a nonsquare, conjugation reverses the sign;
- over a square `c²`, the fibre is `c` times the norm-one torus, where Hilbert 90 with the explicit element `1 + u` gives `κ(u) = η(Tr u + 2)`.

The identities are stated with the quadratic Gauss sum `τ(η)` in place of `√q`; the two are equal by
Gauss's sign theorem, which is not in Mathlib.

## Palomar

`Challenge.lean` restates the definitions verbatim and states the 25 headline theorems with `sorry`;
`Solution.lean` imports the development. `comparator.json` lists no definition holes, so Comparator
compares every definition with the development's, bodies included; it accepts the solution with Lean's
kernel, nanoda and con-ron (`./scripts/verify-comparator.sh`). `formalization.yaml` records the
scope, the fidelity to the paper and the alignment of each theorem with the paper.

## Not formalized

- Gauss's sign theorem (`τ(η) = √q`), which is not in Mathlib.
- The explicit CRT bookkeeping that produces the twist `χ₁(q₂) χ₂(q₁)` in the product formula.
- The local form at `p ≡ 1 mod 8`, the `W²` relation over `F_{p²}`, and the terminal mode of the exponent family.
- The analytic results of the paper (the Duke-Friedlander-Iwaniec theorem with class weights and the reduction of H3).

## Build

```
lake exe cache get
lake build
```

## AI assistance

The Lean code is written by Claude (Anthropic) under the author's direction and checked by the Lean
kernel.

## Author

Joseph S. Farland (ORCID [0009-0007-6809-804X](https://orcid.org/0009-0007-6809-804X)). Apache-2.0.
