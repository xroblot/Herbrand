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
  obtain ⟨a, rfl⟩ := (galEquivZMod m k).symm.surjective g
  rw [stickelbergerElement_def, ← Equiv.sum_comp (Equiv.inv _)]
  simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The Stickelberger element annihilates the class group. -/
theorem _root_.pow_stickelbergerElement_eq_one (k : Type*) [Field k] [NumberField k] (m : ℕ)
    [NeZero m] [IsCyclotomicExtension {m} ℚ k] (C : ClassGroup (𝓞 k)) :
    C ^ stickelbergerElement k m = 1 := by
  simp_rw [stickelbergerElement, MonoidAlgebra.pow_sum (Group.isUnit C), MonoidAlgebra.pow_single]
  exact_mod_cast stickelberger_theorem m C

section MemRange

-- TODO: once #46022 is merged, upstream this lemma and use it to golf
-- `Stickelberger.exists_gaussSum_pow_eq_algebraMap`, whose proof contains the same argument
-- (with `K₁ = K`, `h₁` from `smul_gaussSum_pow_eq_self`, and `K₂ = E`, `h₂` from
-- `smul_gaussSum_eq_self_of_apply_eq`).
theorem _root_.IsCyclotomicExtension.Rat.mem_range_algebraMap_of_forall_eq (n₁ n₂ : ℕ)
    [NeZero n₁] [NeZero n₂] {K₁ K₂ k L : Type*} [Field K₁] [CharZero K₁] [Field K₂] [CharZero K₂]
    [Field k] [CharZero k] [Field L] [NumberField L] [Algebra K₁ L] [Algebra K₂ L] [Algebra k L]
    [IsCyclotomicExtension {n₁} ℚ K₁] [IsCyclotomicExtension {n₂} ℚ K₂]
    [IsCyclotomicExtension {n₁.gcd n₂} ℚ k] [IsGalois K₁ L] [IsGalois K₂ L] {x : L}
    (h₁ : ∀ τ : Gal(L/K₁), τ x = x) (h₂ : ∀ τ : Gal(L/K₂), τ x = x) :
    x ∈ (algebraMap k L).range := by
  let K₁' := (IsScalarTower.toAlgHom ℚ K₁ L).fieldRange
  have : IsCyclotomicExtension {n₁} ℚ K₁' := .equiv _ ℚ K₁ (AlgHom.equivFieldRange _)
  let K₂' := (IsScalarTower.toAlgHom ℚ K₂ L).fieldRange
  have : IsCyclotomicExtension {n₂} ℚ K₂' := .equiv _ ℚ K₂ (AlgHom.equivFieldRange _)
  let k' := (IsScalarTower.toAlgHom ℚ k L).fieldRange
  have : IsCyclotomicExtension {n₁.gcd n₂} ℚ k' := .equiv _ ℚ k (AlgHom.equivFieldRange _)
  have : IsCyclotomicExtension {n₁.gcd n₂} ℚ ↑(K₁' ⊓ K₂') := gcd_inf n₁ n₂ K₁' K₂'
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : K₁, algebraMap K₁ L x₁ = x :=
    IsGaloisGroup.isInvariant.isInvariant _ fun τ : Gal(L/K₁) ↦ (τ.smul_def x).trans (h₁ τ)
  obtain ⟨x₂, hx₂⟩ : ∃ x₂ : K₂, algebraMap K₂ L x₂ = x :=
    IsGaloisGroup.isInvariant.isInvariant _ fun τ : Gal(L/K₂) ↦ (τ.smul_def x).trans (h₂ τ)
  obtain ⟨y, hy⟩ : x ∈ k' :=
    IntermediateField.isCyclotomicExtension_eq {n₁.gcd n₂} ℚ L k' ↑(K₁' ⊓ K₂') ▸
      ⟨hx₁ ▸ ⟨x₁, rfl⟩, hx₂ ▸ ⟨x₂, rfl⟩⟩
  exact ⟨y, hy⟩

end MemRange

end Stickelberger
