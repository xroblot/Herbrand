/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Herbrand.Prereqs.MulDistribMulAction
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Stickelberger

/-!
# The Stickelberger element

The Stickelberger element `θ ∈ ℤ[Gal(k/ℚ)]` and Stickelberger's theorem stated with the action
of `ℤ[Gal(k/ℚ)]` on the class group.

## Main results

* `Stickelberger.stickelbergerElement`
* `pow_stickelbergerElement_eq_one`
-/

public section

open IsCyclotomicExtension Rat NumberField

namespace Stickelberger

/-- The Stickelberger element `θ = ∑ a • σₐ⁻¹ ∈ ℤ[Gal(k/ℚ)]`, where `σₐ` sends `ζ` to `ζ ^ a` and
`a` runs over the representatives in `[0, m)` of the units of `ZMod m`. -/
noncomputable def stickelbergerElement (k : Type*) [Field k] [NumberField k] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} ℚ k] : MonoidAlgebra ℤ Gal(k/ℚ) :=
  ∑ a : (ZMod m)ˣ, MonoidAlgebra.single ((galEquivZMod m k).symm a)⁻¹ (a.val.val : ℤ)

theorem stickelbergerElement_def (k : Type*) [Field k] [NumberField k] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} ℚ k] :
    stickelbergerElement k m =
      ∑ a : (ZMod m)ˣ, MonoidAlgebra.single ((galEquivZMod m k).symm a⁻¹) (a.val.val : ℤ) := by
  simp [stickelbergerElement]

@[simp]
theorem coeff_stickelbergerElement (k : Type*) [Field k] [NumberField k] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} ℚ k] (g : Gal(k/ℚ)) :
    (stickelbergerElement k m).coeff g = ((galEquivZMod m k g)⁻¹).val.val := by
  classical
  obtain ⟨t, rfl⟩ := (galEquivZMod m k).symm.surjective g
  rw [stickelbergerElement_def, ← Equiv.sum_comp (Equiv.inv _)]
  simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The Stickelberger element annihilates the class group. -/
theorem _root_.pow_stickelbergerElement_eq_one (k : Type*) [Field k] [NumberField k] (m : ℕ)
    [NeZero m] [IsCyclotomicExtension {m} ℚ k] (C : ClassGroup (𝓞 k)) :
    C ^ stickelbergerElement k m = 1 := by
  simp_rw [stickelbergerElement, MonoidAlgebra.pow_sum (Group.isUnit C), MonoidAlgebra.pow_single]
  exact_mod_cast stickelberger_theorem k m C

end Stickelberger
