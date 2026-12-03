# Over-Z paper: plan (option 1, decided 2 December 2026)

J.S.: lead with the algebraic structure (the uniform octic identity and the phase law), certified in Lean,
with H3 and DFI(8) as the analytic applications.

## Paper outline (working)

1. **Introduction.**
   - The band-parity companion C and the orthogonality question over p = 5 mod 8.
   - The reduction to the Weil sums W(b) (from J.S.'s Zenodo papers).
   - The results: the structure of W, and two unconditional applications.
2. **Exact identities for W.** All certified in Lean.
   - Mellin form.
   - Twisted multiplicativity (T1) to (T3) over Z[i].
   - The phase law for every primitive character and every squarefree modulus.
3. **The uniform octic identity.** W(b; c) = chibar_c(2) q^(-1/2) G(4b; c), a norm-form octic Gauss sum over Q(zeta_8).
   - Split primes: the duplication formula.
   - Inert primes: the sign through Stickelberger, Wilson and (2/p) = -1.
   - Composite moduli: CRT.
   - Lemma Oct.
   - Local form at p = 1 mod 8.
   - The W^2 relation over F_{p^2}.
4. **The exponent family.** Odd-part decomposition, terminal mode, and the rank-3 formula.
5. **Applications.**
   - H3, via Lemma ML3 and Patterson 1987.
   - Lemma DFI(8), the m = -1 root spin (Prop A1) and the rank-3 density.
   - Theorem R and Proposition N: what orthogonality is equivalent to.
6. **Numerical picture.** Optional and short: main terms, x near 3/8, the prime transfer. Labelled as observations.
7. **Lean section.**

## Lean scope (repo OverZ, Lean/Mathlib v4.35.0)

| item | status |
|---|---|
| phase law (abstract: finite ring, character with Gauss-sum expansion) | done (`PhaseLaw`) |
| expansion property for nontrivial characters of finite fields and primitive Dirichlet characters | done (`Expansion`) |
| Mellin form over finite fields | done (`Mellin`) |
| (T1) product formula over a ring decomposition (`W_prod`); (T3) sign symmetry (`W_neg`) | done (`Mult`); the explicit CRT bookkeeping of the twist chi_1(q_2) chi_2(q_1) is not formalized |
| split case of the uniform identity (via Salié) | done (`Split`: `split_identity_of_card`) |
| exponent family: floor sum = half of the full parity sum; rank-3 formula | done (`ExpFam`: `expfam_half`, `rank3`, `expfam_rank3`) |
| Lemma Oct, finite-field form | done (`Oct`) |
| inert case of the uniform identity, sign included (elementary proof, `RESULTS_inert_elementary.md`) | done (`Inert`: `inert_identity`, `inert_identity_of_card`) |
| Salié evaluation | done (`Salie`; no longer needed for the inert case, kept as a lemma) |
| Prop A1 | needs the supplementary law for (2/pi)_4; later |
| Theorem R (abstract deduction), Prop N | optional |
