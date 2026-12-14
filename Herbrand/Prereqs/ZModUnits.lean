/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Data.ZMod.Units

/-!
# Complements on `ZMod.unitsMap`

* `ZMod.unitsMap_unitsMap`: the elementwise version of `ZMod.unitsMap_comp`.
-/

public section

namespace ZMod

@[simp]
theorem unitsMap_unitsMap {n m d : ℕ} (hm : n ∣ m) (hd : m ∣ d) (a : (ZMod d)ˣ) :
    unitsMap hm (unitsMap hd a) = unitsMap (hm.trans hd) a :=
  DFunLike.congr_fun (unitsMap_comp hm hd) a

end ZMod
