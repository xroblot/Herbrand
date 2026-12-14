/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.FieldTheory.Normal.Defs

/-!
# Complements on `AlgEquiv.restrictNormal`

* `AlgEquiv.restrictNormal_eq_one_iff'`: the version of `AlgEquiv.restrictNormal_eq_one_iff` for
  an abstract field `E` with `[Algebra E K₁]` instead of an intermediate field.
-/

public section

theorem AlgEquiv.restrictNormal_eq_one_iff' {F K₁ : Type*} (E : Type*) [Field F] [Field K₁]
    [Field E] [Algebra F K₁] [Algebra F E] [Algebra E K₁] [IsScalarTower F E K₁] [Normal F E]
    (σ : Gal(K₁/F)) :
    σ.restrictNormal E = 1 ↔ ∀ x : E, σ (algebraMap E K₁ x) = algebraMap E K₁ x := by
  simp [AlgEquiv.ext_iff, ← AlgEquiv.restrictNormal_commutes, (algebraMap E K₁).injective.eq_iff]
