/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Herbrand.Prereqs.ZMod
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Data.ZMod.Units

/-!
# Products of integer powers

Target in Mathlib: `Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean`, next to
`Finset.prod_pow_eq_pow_sum`.

## Main results

* `Finset.prod_zpow_eq_zpow_sum`
* `Finset.prod_range_mul_emod`
* `Finset.prod_range_reflect'`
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

@[to_additive sum_range_mul_emod]
theorem prod_range_mul_emod {M : Type*} [CommMonoid M] {c : ℤ} {m : ℕ} (h : IsCoprime c m)
    (f : ℤ → M) :
    ∏ b ∈ range m, f (c * b % m) = ∏ b ∈ range m, f b := by
  obtain rfl | hm := eq_or_ne m 0
  · simp
  have : NeZero m := ⟨hm⟩
  rw [eq_comm, Finset.prod_range_eq_prod_zmod, ← Equiv.prod_comp (ZMod.unitOfIsCoprime c h).mulLeft,
    Finset.prod_range_eq_prod_zmod]
  simp [← ZMod.val_intCast]

@[to_additive]
theorem prod_range_reflect' {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ j ∈ range n, f (n - j) = ∏ j ∈ range n, f (j + 1) := by
  rw [← prod_range_reflect (fun j ↦ f (j + 1))]
  exact prod_congr rfl fun j hj ↦ congr_arg f (by have := mem_range.mp hj; lia)

end Finset
