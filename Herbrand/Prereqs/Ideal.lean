/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.RingTheory.Ideal.Pointwise

/-!
# Maximal ideals and the pointwise action

Target in Mathlib: `Mathlib/RingTheory/Ideal/Pointwise.lean`, next to `Ideal.IsPrime.smul`.

## Main results

* `Ideal.IsMaximal.smul`
* `Ideal.IsMaximal.smul_iff`
-/

public section

open scoped Pointwise

namespace Ideal

variable {M R : Type*} [Group M] [Semiring R] [MulSemiringAction M R]

instance IsMaximal.smul {I : Ideal R} [I.IsMaximal] (g : M) : (g • I).IsMaximal :=
  I.pointwise_smul_eq_comap (a := g) ▸ comap_isMaximal_of_equiv _

@[simp]
theorem IsMaximal.smul_iff {I : Ideal R} (g : M) : (g • I).IsMaximal ↔ I.IsMaximal :=
  ⟨fun H ↦ inv_smul_smul g I ▸ H.smul g⁻¹, fun H ↦ H.smul g⟩

end Ideal
