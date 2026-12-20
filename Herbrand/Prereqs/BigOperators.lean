/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Products of integer powers

Target in Mathlib: `Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean`, next to
`Finset.prod_pow_eq_pow_sum`.

## Main results

* `Finset.prod_zpow_eq_zpow_sum`
-/

public section

namespace Finset

variable {ι G : Type*} [CommGroup G]

-- Compare with prod_pow_eq_pow_sum with @[to_additive sum_nsmul_assoc]
@[to_additive sum_zsmul_assoc]
theorem prod_zpow_eq_zpow_sum (s : Finset ι) (f : ι → ℤ) (g : G) :
    ∏ i ∈ s, g ^ f i = g ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, ih, sum_insert hi, zpow_add]

end Finset
