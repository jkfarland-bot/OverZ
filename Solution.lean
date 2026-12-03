module

public import OverZ

public section

/-!
# Proved solution

Every statement of `Challenge.lean` is proved, with the same name and type, in the development
`OverZ/` that this module imports: `OverZ/PhaseLaw.lean` (the phase law), `OverZ/Expansion.lean`
(the Gauss-sum expansion for nontrivial characters of finite fields and for primitive Dirichlet
characters), `OverZ/Mellin.lean` (the Mellin form), `OverZ/Mult.lean` (the product formula and the
sign symmetry), `OverZ/Salie.lean` (root sums and Salié's evaluation), `OverZ/Inert.lean` (the
inert case of the uniform octic identity, through the norm-one torus and Hilbert 90),
`OverZ/Split.lean` (the split case), `OverZ/Oct.lean` (the exponent identities of Lemma Oct) and
`OverZ/ExpFam.lean` (the exponent family and the rank-3 formula). The definitions are those of
`OverZ/PhaseLaw.lean` (`W`, `G`, `HasExpansion`), `OverZ/Mellin.lean` (the `Fintype` instance on
characters), `OverZ/Inert.lean` (`ηc`, `QA`, its `Fintype` instance, `tr`, `nm`, `jsum`, `rsum`) and
`OverZ/ExpFam.lean` (`Asum`, `par`), compared by Comparator with the copies in `Challenge.lean`,
bodies included.
-/
