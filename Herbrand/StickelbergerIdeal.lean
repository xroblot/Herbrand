/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Herbrand.Prereqs.MonoidAlgebra
public import Herbrand.Prereqs.MulDistribMulAction
public import Herbrand.Prereqs.Stickelberger

/-!
# Stickelberger's theorem for the Stickelberger ideal

Let `k = ℚ(ζ_m)` and `G = Gal(k/ℚ)`. Stickelberger's theorem says that the Stickelberger element
`θ = ∑ a • σₐ⁻¹ ∈ ℤ[G]` annihilates the class group of `k`. We prove that every `ν ∈ ℤ[G]` such
that `m • ν` is a multiple of `θ` in `ℤ[G]` annihilates the class group of `k`.

This is Chapter 1 of the blueprint.
-/

@[expose] public section

open IsCyclotomicExtension Rat NumberField

open scoped IsMulCommutative MonoidAlgebra

namespace Stickelberger

variable (k : Type*) [Field k] [NumberField k] (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} ℚ k]

-- The cyclotomic character `ε : ℤ[G] → ZMod m`, `σₐ ↦ a`. Not a declaration: the names
-- `cyclotomicCharacter` and `modularCyclotomicCharacter` are taken in Mathlib.
local notation3 "ε" => MonoidAlgebra.lift ℤ (ZMod m) Gal(k/ℚ)
  ((Units.coeHom (ZMod m)).comp (galEquivZMod m k).toMonoidHom)

-- The element `a σ_c` of `ℤ[G]`, for `c : (ZMod m)ˣ` and `a : ℤ`.
local notation3 "σ[" c ", " a "]" => MonoidAlgebra.single ((galEquivZMod m k).symm c) (a : ℤ)

/-- The cyclotomic character of `∑ b_c σ_c` is `∑ b_c c`. -/
theorem lift_galEquivZMod_apply (β : ℤ[Gal(k/ℚ)]) :
    ε β = ∑ c : (ZMod m)ˣ, (β.coeff ((galEquivZMod m k).symm c) : ZMod m) * c := by
  rw [MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Equiv.sum_comp (galEquivZMod m k).toEquiv.symm]
  simp

theorem dvd_single_mul_stickelbergerElement_sub (c : (ZMod m)ˣ) :
    (m : ℤ[Gal(k/ℚ)]) ∣ σ[c, 1] * stickelbergerElement k m -
      c.val.val * stickelbergerElement k m := by
  classical
  rw [stickelbergerElement_def]
  nth_rewrite 1 [← Equiv.sum_comp (Equiv.mulLeft c)]
  simp_rw [Equiv.coe_mulLeft, Finset.mul_sum, MonoidAlgebra.single_mul_single, ← map_mul,
    mul_inv, mul_inv_cancel_left, one_mul, ← Finset.sum_sub_distrib,
    MonoidAlgebra.natCast_def, MonoidAlgebra.single_mul_single, one_mul, ← MonoidAlgebra.single_sub]
  refine MonoidAlgebra.single_one_dvd_iff_dvd_coeff.mpr fun b ↦ ?_
  obtain ⟨t, rfl⟩ : ∃ t, b = (galEquivZMod m k).symm t⁻¹ := ⟨(galEquivZMod m k b)⁻¹, by simp⟩
  simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    ← ZMod.intCast_eq_intCast_iff_dvd_sub]

/-- The product of `σ_c` and the Stickelberger element `θ` is `∑ₜ ⟨c t⟩ σₜ⁻¹`. -/
theorem single_mul_stickelbergerElement (c : (ZMod m)ˣ) (a : ℤ) :
    σ[c, a] * stickelbergerElement k m = a • ∑ t : (ZMod m)ˣ, σ[t⁻¹, (c * t).val.val] := by
  have : IsAbelianGalois ℚ k := IsCyclotomicExtension.isAbelianGalois {m} ℚ k
  rw [show σ[c, a] = a • σ[c, 1] by simp]
  rw [← Equiv.sum_comp (Equiv.mulLeft c⁻¹), Algebra.smul_mul_assoc]
  simp [stickelbergerElement_def, Finset.mul_sum, mul_comm]

/-- The image of `θ` in `(ZMod m)[G]` is an eigenvector of `G` for the cyclotomic character:
if `e` represents `ε β`, then `m` divides `β θ - e θ` in `ℤ[G]`. -/
theorem dvd_mul_stickelbergerElement_sub_intCast_mul (β : ℤ[Gal(k/ℚ)]) (e : ℤ)
    (he : e = ε β) :
    (m : ℤ[Gal(k/ℚ)]) ∣
      β * stickelbergerElement k m - e * stickelbergerElement k m := by
  -- Math proof:
  -- Both sides are additive in `β`, and changing `e` by a multiple of `m` changes `e θ` by a
  -- multiple of `m`. So we may assume `β = σ[c, 1]` and `e = ⟨c⟩`, and we conclude by
  -- `dvd_single_mul_stickelbergerElement_sub`.
  sorry

/-- If `m ν = β θ` in `ℤ[G]`, then `ε β = 0`. -/
theorem lift_galEquivZMod_eq_zero_of_natCast_mul_eq (ν β : ℤ[Gal(k/ℚ)])
    (h : (m : ℤ[Gal(k/ℚ)]) * ν = β * stickelbergerElement k m) :
    ε β = 0 := by
  -- Math proof:
  -- If `m = 1`, there is nothing to prove. Otherwise let `e : ℤ` represent `ε β`. By
  -- `dvd_mul_stickelbergerElement_sub_intCast_mul`, `m` divides `β θ - e θ = m ν - e θ`, hence `m`
  -- divides `e θ`. The coefficient of `σ[1, 1] = 1` in `e θ` is `e * ⟨1⟩ = e`, so `m ∣ e`,
  -- that is `ε β = 0`.
  sorry

end Stickelberger
