/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic

/-!
# API for `ZMod.finEquiv`; products over `range n` reindexed by `ZMod n`

## Main results

* `ZMod.finEquiv_apply`
* `ZMod.val_finEquiv`
* `ZMod.val_finEquiv_symm`
* `Finset.prod_range_eq_prod_zmod`
-/

public section

open Finset

namespace ZMod

variable {n : ℕ} [NeZero n]

@[simp]
theorem finEquiv_apply (x : Fin n) :
    finEquiv n x = (x : ℕ) := by
  obtain _ | n := n
  · exact (NeZero.ne 0 rfl).elim
  · exact (Fin.cast_val_eq_self x).symm

@[simp]
theorem val_finEquiv (x : Fin n) :
    (finEquiv n x).val = x := by
  rw [finEquiv_apply, val_natCast_of_lt x.isLt]

@[simp]
theorem val_finEquiv_symm (a : ZMod n) :
    ((finEquiv n).symm a : ℕ) = a.val := by
  rw [← val_finEquiv, RingEquiv.apply_symm_apply]

-- Math proof: `Nat.cast` and `val` are inverse bijections between `range n` and `ZMod n`.
@[to_additive]
theorem _root_.Finset.prod_range_eq_prod_zmod {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ i ∈ range n, f i = ∏ x : ZMod n, f x.val :=
  Finset.prod_nbij' Nat.cast val (fun _ _ ↦ mem_univ _) (fun a _ ↦ mem_range.mpr <| val_lt a)
    (fun _ h ↦ val_natCast_of_lt <| mem_range.mp h) (fun _ _ ↦ natCast_zmod_val _)
    (fun _ h ↦ by rw [val_natCast_of_lt <| mem_range.mp h])

end ZMod
