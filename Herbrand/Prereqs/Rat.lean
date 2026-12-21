/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Data.Rat.Defs

/-!
# Cancellation in `Rat.divInt`

Target in Mathlib: `Mathlib/Data/Rat/Defs.lean`, next to `Rat.divInt_mul_divInt_cancel`.

## Main results

* `Rat.mul_divInt_cancel_left`, `Rat.mul_divInt_cancel_right`
-/

public section

namespace Rat

theorem mul_divInt_cancel_left {a : ℤ} (ha : a ≠ 0) (n : ℤ) :
    (a * n) /. a = n := by
  simpa using divInt_mul_left (n := n) (d := 1) ha

theorem mul_divInt_cancel_right {a : ℤ} (ha : a ≠ 0) (n : ℤ) :
    (n * a) /. a = n := by
  simpa using divInt_mul_right (n := n) (d := 1) ha

end Rat
