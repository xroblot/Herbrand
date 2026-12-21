/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Divisibility and `Int.padicValuation`

## Main results

* `Int.padicValuation_le_exp_neg_iff`
-/

public section

lemma Int.padicValuation_le_exp_neg_iff {p : ℕ} [Fact p.Prime] {x : ℤ} {n : ℕ} :
    Int.padicValuation p x ≤ WithZero.exp (-n : ℤ) ↔
      (p : ℤ) ^ n ∣ x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  simp [padicValInt_dvd_iff, Int.padicValuation, Rat.padicValuation, hx]
