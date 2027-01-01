/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.RingTheory.ClassGroup.Basic

/-!
# The class of an integral ideal

Target in Mathlib: `Mathlib/RingTheory/ClassGroup/Basic.lean`, next to `ClassGroup.mk0_eq_one_iff`.

## Main results

* `ClassGroup.mk0_eq_one_iff'`
-/

public section

open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

theorem ClassGroup.mk0_eq_one_iff' {I : (Ideal R)⁰} :
    ClassGroup.mk0 I = 1 ↔ (I : Ideal R).IsPrincipal :=
  ClassGroup.mk0_eq_one_iff I.prop
