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
* `Rat.padicValuation_eq_div`
-/

public section

lemma Int.padicValuation_le_exp_neg_iff {p : ℕ} [Fact p.Prime] {x : ℤ} {n : ℕ} :
    Int.padicValuation p x ≤ WithZero.exp (-n : ℤ) ↔
      (p : ℤ) ^ n ∣ x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  simp [padicValInt_dvd_iff, Int.padicValuation, Rat.padicValuation, hx]

lemma Rat.padicValuation_eq_div (p : ℕ) [Fact p.Prime] (q : ℚ) (a b : ℤ) (hq : q = a / b) :
    Rat.padicValuation p q = Int.padicValuation p a / Int.padicValuation p b := by
  conv_lhs => rw [hq]
  rw [Valuation.map_div, Rat.padicValuation_cast, Rat.padicValuation_cast]

lemma Rat.padicValuation_eq_num_div_den (p : ℕ) [Fact p.Prime] (q : ℚ) :
    Rat.padicValuation p q = Int.padicValuation p q.num / Int.padicValuation p q.den := by
  rw [Rat.padicValuation_eq_div p q _ _ (Rat.num_div_den q).symm]
