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
particular, this holds for every element of a group acting. For an arbitrary scalar acting by
monoid homomorphisms, the order of `a • x` divides that of `x`.

The order of an element of a submonoid, for any `SubmonoidClass`, is its order in the ambient
monoid (`orderOf_coe`).
-/

public section

@[to_additive (attr := simp)]
theorem orderOf_coe {S G : Type*} [Monoid G] [SetLike S G] [SubmonoidClass S G] {H : S}
    (x : H) :
    orderOf (x : G) = orderOf x :=
  orderOf_injective (SubmonoidClass.subtype H) Subtype.val_injective x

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
