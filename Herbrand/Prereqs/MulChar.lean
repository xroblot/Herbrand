/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.NumberTheory.MulChar.Basic

/-!
# Complements on multiplicative characters

* `MulChar.zpow_apply_coe'`: for a character with values in a group with zero,
  `(χ ^ n) a = (χ a) ^ n` for `n : ℤ` and `a` a unit.
-/

public section

theorem MulChar.zpow_apply_coe' {R R' : Type*} [CommMonoid R] [CommGroupWithZero R']
    (χ : MulChar R R') (n : ℤ) (a : Rˣ) : (χ ^ n) a = χ a ^ n := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp [pow_apply_coe]
  · simp [inv_apply_eq_inv', pow_apply_coe]
