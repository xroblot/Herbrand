/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Order of an element under an invertible scalar

If a unit `a` of a monoid acts on a monoid `M` by monoid homomorphisms, then `a • x` and `x` have
the same order. Same for the additive order if `a` acts on an additive monoid by additive maps. In
particular, this holds for every element of a group acting. For an arbitrary scalar, the order of
`a • x` divides that of `x`.
-/

public section

theorem addOrderOf_smul_dvd' {α M : Type*} [AddMonoid M] [DistribSMul α M] (a : α) (x : M) :
    addOrderOf (a • x) ∣ addOrderOf x :=
  addOrderOf_map_dvd (DistribSMul.toAddMonoidHom M a) x

theorem orderOf_smul_dvd {α M : Type*} [Monoid α] [Monoid M] [MulDistribMulAction α M] (a : α)
    (x : M) :
    orderOf (a • x) ∣ orderOf x :=
  orderOf_map_dvd (MulDistribMulAction.toMonoidHom M a) x

theorem IsUnit.addOrderOf_smul {α M : Type*} [Monoid α] [AddMonoid M] [DistribMulAction α M]
    {a : α} (ha : IsUnit a) (x : M) :
    addOrderOf (a • x) = addOrderOf x :=
  addOrderOf_injective (DistribSMul.toAddMonoidHom M a) (fun _ _ ↦ ha.smul_left_cancel.mp) x

theorem IsUnit.orderOf_smul {α M : Type*} [Monoid α] [Monoid M] [MulDistribMulAction α M]
    {a : α} (ha : IsUnit a) (x : M) :
    orderOf (a • x) = orderOf x :=
  orderOf_injective (MulDistribMulAction.toMonoidHom M a) (fun _ _ ↦ ha.smul_left_cancel.mp) x

theorem addOrderOf_smul {G M : Type*} [Group G] [AddMonoid M] [DistribMulAction G M] (g : G)
    (x : M) :
    addOrderOf (g • x) = addOrderOf x :=
  (Group.isUnit g).addOrderOf_smul x

theorem orderOf_smul {G M : Type*} [Group G] [Monoid M] [MulDistribMulAction G M] (g : G)
    (x : M) :
    orderOf (g • x) = orderOf x :=
  (Group.isUnit g).orderOf_smul x
