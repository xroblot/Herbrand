/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Stickelberger
public import Mathlib.RepresentationTheory.Basic

/-!
# The Stickelberger element

The Stickelberger element `θ ∈ ℤ[Gal(k/ℚ)]` and Stickelberger's theorem stated with the action
of `ℤ[Gal(k/ℚ)]` on the class group.

## Main results

* `ClassGroup.rep`
* `Stickelberger.stickelbergerElement`
* `stickelbergerElement_mem_annihilator`
* `mem_torsion_iff_addOrderOf_dvd`

## Notation

* `Cl(k)`: the class group of `k` as a `ℤ[Gal(k/ℚ)]`-module.
* `Cl(k)[p]`: its `p`-torsion, the `ℤ[Gal(k/ℚ)]`-submodule of the classes killed by `p`.
-/

public section

open IsCyclotomicExtension Rat NumberField Representation

open scoped MonoidAlgebra

namespace ClassGroup

variable (G R : Type*) [Group G] [CommRing R] [IsDedekindDomain R] [MulSemiringAction G R]

noncomputable abbrev rep : Representation ℤ G (Additive (ClassGroup R)) :=
  ofMulDistribMulAction G (ClassGroup R)

end ClassGroup

scoped[Stickelberger] notation3 "Cl(" k ")" => (ClassGroup.rep Gal(k/ℚ) (𝓞 k)).asModule

scoped[Stickelberger] notation3 "Cl(" k ")[" p "]" =>
  LinearMap.ker (p • LinearMap.id : (ClassGroup.rep Gal(k/ℚ) (𝓞 k)).asModule →ₗ[ℤ[Gal(k/ℚ)]]
    (ClassGroup.rep Gal(k/ℚ) (𝓞 k)).asModule)

namespace Stickelberger

/-- The Stickelberger element `θ = ∑ a • σₐ⁻¹ ∈ ℤ[Gal(k/ℚ)]`, where `σₐ` sends `ζ` to `ζ ^ a` and
`a` runs over the representatives in `[0, m)` of the units of `ZMod m`. -/
noncomputable def stickelbergerElement (k : Type*) [Field k] [NumberField k] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} ℚ k] : ℤ[Gal(k/ℚ)] :=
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
theorem _root_.stickelbergerElement_mem_annihilator (k : Type*) [Field k] [NumberField k] (m : ℕ)
    [NeZero m] [IsCyclotomicExtension {m} ℚ k] :
    stickelbergerElement k m ∈
      Module.annihilator ℤ[Gal(k/ℚ)] Cl(k) := by
  refine Module.mem_annihilator.mpr fun C ↦ ?_
  rw [← (ClassGroup.rep _ _).asModuleEquiv.map_eq_zero_iff]
  rw [asModuleEquiv_map_smul, stickelbergerElement, map_sum, LinearMap.sum_apply]
  simp_rw [asAlgebraHom_single, LinearMap.smul_apply, ofMulDistribMulAction_apply_apply,
    ← ofMul_zpow, ← ofMul_prod]
  exact congr_arg Additive.ofMul (stickelberger_theorem m _)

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

theorem mem_torsion_iff_addOrderOf_dvd {k : Type*} [Field k] [NumberField k] {p : ℕ}
    {C : Cl(k)} :
    C ∈ Cl(k)[p] ↔ addOrderOf C ∣ p :=
  addOrderOf_dvd_iff_nsmul_eq_zero.symm

end Stickelberger
