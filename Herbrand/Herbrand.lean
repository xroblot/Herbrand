/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Herbrand.StickelbergerIdeal
public import Herbrand.Voronoi

/-!
# Herbrand's theorem

Let `p` be an odd prime, `K = ℚ(ζ_p)` and `G = Gal(K/ℚ)`. Let `i` be an odd integer with
`3 ≤ i ≤ p - 2`. If there is an ideal class `C ≠ 1` of `K` with `C ^ p = 1` and
`σₐ C = C ^ (a ^ i)` for all `a ∈ (ZMod p)ˣ`, then `p` divides the numerator of the Bernoulli
number `B_(p - i)`.

This is Chapter 3 of the blueprint.
-/

@[expose] public section
