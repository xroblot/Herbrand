/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Herbrand.Prereqs.Stickelberger

/-!
# The `p`-part of the class group

Let `k` be a number field and `p` a natural number. We define two `ℤ[Gal(k/ℚ)]`-submodules of
`Cl(k)`:

* `ClassGroup.pPart k p`, notation `Cl(k)[p^∞]`: the `p`-primary part, the classes killed by
  some power of `p`.
* `ClassGroup.pTorsion k p`, notation `Cl(k)[p]`: the `p`-torsion, the classes killed by `p`.

The ring `ℤ[Gal(k/ℚ)]` is not commutative in general, so `Submodule.torsionBy` and
`Ideal.primaryComponent` do not apply; multiplication by `p` is still `ℤ[Gal(k/ℚ)]`-linear.
-/

@[expose] public section

open NumberField Stickelberger

open scoped MonoidAlgebra

namespace ClassGroup

variable (k : Type*) [Field k] [NumberField k] (p : ℕ)

noncomputable def pPart : Submodule ℤ[Gal(k/ℚ)] Cl(k) :=
  ⨆ n : ℕ, LinearMap.ker ((p ^ n) • LinearMap.id)

noncomputable def pTorsion : Submodule ℤ[Gal(k/ℚ)] Cl(k) :=
  LinearMap.ker (p • LinearMap.id)

end ClassGroup

scoped[Stickelberger] notation3 "Cl(" k ")[" p "^∞]" => ClassGroup.pPart k p

scoped[Stickelberger] notation3 "Cl(" k ")[" p "]" => ClassGroup.pTorsion k p
