/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Herbrand.Prereqs.Bernoulli

/-!
# Congruences for Bernoulli numbers

Let `p` be an odd prime, `n` an even integer with `2 ≤ n ≤ p - 1` and `c` an integer prime to
`p`. We prove the Voronoi congruence `(c ^ n - 1) * B_n ≡ n * c ^ (n - 1) * S(c, n) [mod p]` in
`ℤ_(p)`, where `S(c, n) = ∑_{b=1}^{p-1} b ^ (n - 1) * ⌊c * b / p⌋`. As a consequence, if `c`
generates `(ZMod p)ˣ`, `n ≤ p - 3` and `p` divides `S(c, n)`, then `p` divides the numerator of
`B_n`.

This is Chapter 2 of the blueprint.
-/

@[expose] public section
