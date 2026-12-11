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

theorem dvd_single_sub_natCast_mul_stickelbergerElement (c : (ZMod m)ˣ) :
    (m : ℤ[Gal(k/ℚ)]) ∣ (σ[c, 1] - c.val.val) * stickelbergerElement k m := by
  classical
  rw [sub_mul, stickelbergerElement_def]
  nth_rewrite 1 [← Equiv.sum_comp (Equiv.mulLeft c)]
  simp_rw [Equiv.coe_mulLeft, Finset.mul_sum, MonoidAlgebra.single_mul_single, ← map_mul,
    mul_inv, mul_inv_cancel_left, one_mul, ← Finset.sum_sub_distrib,
    MonoidAlgebra.natCast_def, MonoidAlgebra.single_mul_single, one_mul, ← MonoidAlgebra.single_sub]
  refine MonoidAlgebra.single_one_dvd_iff_dvd_coeff.mpr fun b ↦ ?_
  obtain ⟨c, rfl⟩ : ∃ c, b = (galEquivZMod m k).symm c⁻¹ := ⟨(galEquivZMod m k b)⁻¹, by simp⟩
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
if `e` represents `ε β`, then `m` divides `(β - e) θ` in `ℤ[G]`. -/
theorem dvd_sub_intCast_mul_stickelbergerElement (β : ℤ[Gal(k/ℚ)]) (e : ℤ) (he : e = ε β) :
    (m : ℤ[Gal(k/ℚ)]) ∣ (β - e) * stickelbergerElement k m := by
  have : IsAbelianGalois ℚ k := IsCyclotomicExtension.isAbelianGalois {m} ℚ k
  induction β using MonoidAlgebra.induction_linear generalizing e with
  | zero =>
    rw [map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at he
    rw [zero_sub, neg_mul, dvd_neg]
    exact dvd_mul_of_dvd_left (Int.cast_dvd_cast _ _ he) _
  | add x y hx hy =>
    replace hx := hx (ε x).cast (ZMod.intCast_zmod_cast (ε x))
    replace hy := hy (ε y).cast (ZMod.intCast_zmod_cast (ε y))
    rw [← dvd_sub_right (dvd_add hx hy), ← add_mul, ← sub_mul, ← add_sub_add_comm, ← sub_add,
      sub_sub_cancel_left, neg_add_eq_sub, ← Int.cast_add, ← Int.cast_sub]
    refine dvd_mul_of_dvd_left (Int.cast_dvd_cast _ _ ?_) _
    simp [← ZMod.intCast_eq_intCast_iff_dvd_sub, he]
  | single a r =>
    obtain ⟨c, rfl⟩ : ∃ c, a = (galEquivZMod m k).symm c := ⟨(galEquivZMod m k a), by simp⟩
    calc
      _ ∣ r * ((σ[c, 1] - c.val.val) * stickelbergerElement k m)
            + (r * c.val.cast - e.cast : ℤ) * stickelbergerElement k m := ?_
      _ = (σ[c, r] - e) * stickelbergerElement k m := ?_
    · refine dvd_add (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_left (Int.cast_dvd_cast _ _ ?_) _)
      · exact dvd_single_sub_natCast_mul_stickelbergerElement k m c
      · simp [← ZMod.intCast_eq_intCast_iff_dvd_sub, he]
    · simp [← mul_assoc, ← add_mul, mul_sub, MonoidAlgebra.intCast_def]

/-- `m` divides `β θ` in `ℤ[G]` if and only if `ε β = 0`. -/
theorem lift_galEquivZMod_eq_zero_iff_dvd (β : ℤ[Gal(k/ℚ)]) :
    ε β = 0 ↔ (m : ℤ[Gal(k/ℚ)]) ∣ β * stickelbergerElement k m := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using dvd_sub_intCast_mul_stickelbergerElement k m β 0 (by rw [Int.cast_zero, h])
  · obtain rfl | hm : m = 1 ∨ 1 < m := eq_or_lt_of_le' NeZero.one_le
    · exact Subsingleton.eq_zero _
    · have : Fact (1 < m) := ⟨hm⟩
      have h' := dvd_sub h (dvd_sub_intCast_mul_stickelbergerElement k m β (ε β).cast (by simp))
      rw [sub_mul, sub_sub_self, MonoidAlgebra.natCast_def,
        MonoidAlgebra.single_one_dvd_iff_dvd_coeff] at h'
      specialize h' 1
      rwa [← zsmul_eq_mul, MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply,
        coeff_stickelbergerElement, map_one, inv_one, Units.val_one, Int.zsmul_eq_mul,
        ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, ZMod.intCast_zmod_cast, ZMod.val_one,
        Int.cast_natCast, Nat.cast_one, mul_one] at h'

end Stickelberger
