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
`Θ = ∑ ⟨a⟩ σₐ⁻¹ ∈ ℤ[G]` annihilates the class group of `k`. We prove that every `ν ∈ ℤ[G]` such
that `m ν` is a multiple of `Θ` in `ℤ[G]` annihilates the class group of `k`.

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

-- The element `r σ_a` of `ℤ[G]`, for `a : (ZMod m)ˣ` and `r : ℤ`.
local notation3 "σ[" a ", " r "]" => MonoidAlgebra.single ((galEquivZMod m k).symm a) (r : ℤ)

variable {k} in
/-- The cyclotomic character of `∑ r_a σ_a` is `∑ r_a a`. -/
theorem lift_galEquivZMod_apply (β : ℤ[Gal(k/ℚ)]) :
    ε β = ∑ a : (ZMod m)ˣ, (β.coeff ((galEquivZMod m k).symm a) : ZMod m) * a := by
  rw [MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Equiv.sum_comp (galEquivZMod m k).toEquiv.symm]
  simp

variable {m} in
theorem dvd_single_sub_natCast_mul_stickelbergerElement (a : (ZMod m)ˣ) :
    (m : ℤ[Gal(k/ℚ)]) ∣ (σ[a, 1] - a.val.val) * stickelbergerElement k m := by
  classical
  rw [sub_mul, stickelbergerElement_def]
  nth_rewrite 1 [← Equiv.sum_comp (Equiv.mulLeft a)]
  simp_rw [Equiv.coe_mulLeft, Finset.mul_sum, MonoidAlgebra.single_mul_single, ← map_mul,
    mul_inv, mul_inv_cancel_left, one_mul, ← Finset.sum_sub_distrib,
    MonoidAlgebra.natCast_def, MonoidAlgebra.single_mul_single, one_mul, ← MonoidAlgebra.single_sub]
  refine MonoidAlgebra.single_one_dvd_iff_dvd_coeff.mpr fun g ↦ ?_
  obtain ⟨b, rfl⟩ : ∃ b, g = (galEquivZMod m k).symm b⁻¹ := ⟨(galEquivZMod m k g)⁻¹, by simp⟩
  simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    ← ZMod.intCast_eq_intCast_iff_dvd_sub]

variable {m} in
/-- The product of `r σ_a` and the Stickelberger element `Θ` is `r ∑_b ⟨a b⟩ σ_b⁻¹`. -/
theorem single_mul_stickelbergerElement (a : (ZMod m)ˣ) (r : ℤ) :
    σ[a, r] * stickelbergerElement k m = r • ∑ b : (ZMod m)ˣ, σ[b⁻¹, (a * b).val.val] := by
  have : IsAbelianGalois ℚ k := IsCyclotomicExtension.isAbelianGalois {m} ℚ k
  rw [show σ[a, r] = r • σ[a, 1] by simp]
  rw [← Equiv.sum_comp (Equiv.mulLeft a⁻¹), Algebra.smul_mul_assoc]
  simp [stickelbergerElement_def, Finset.mul_sum, mul_comm]

variable {k m} in
/-- The image of `Θ` in `(ZMod m)[G]` is an eigenvector of `G` for the cyclotomic character:
if `r` represents `ε β`, then `m` divides `(β - r) Θ` in `ℤ[G]`. -/
theorem dvd_sub_intCast_mul_stickelbergerElement {β : ℤ[Gal(k/ℚ)]} {r : ℤ} (hr : r = ε β) :
    (m : ℤ[Gal(k/ℚ)]) ∣ (β - r) * stickelbergerElement k m := by
  have : IsAbelianGalois ℚ k := IsCyclotomicExtension.isAbelianGalois {m} ℚ k
  induction β using MonoidAlgebra.induction_linear generalizing r with
  | zero =>
    rw [map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at hr
    rw [zero_sub, neg_mul, dvd_neg]
    exact dvd_mul_of_dvd_left (Int.cast_dvd_cast _ _ hr) _
  | add β₁ β₂ h₁ h₂ =>
    replace h₁ := h₁ (ZMod.intCast_zmod_cast (ε β₁))
    replace h₂ := h₂ (ZMod.intCast_zmod_cast (ε β₂))
    rw [← dvd_sub_right (dvd_add h₁ h₂), ← add_mul, ← sub_mul, ← add_sub_add_comm, ← sub_add,
      sub_sub_cancel_left, neg_add_eq_sub, ← Int.cast_add, ← Int.cast_sub]
    refine dvd_mul_of_dvd_left (Int.cast_dvd_cast _ _ ?_) _
    simp [← ZMod.intCast_eq_intCast_iff_dvd_sub, hr]
  | single g s =>
    obtain ⟨a, rfl⟩ : ∃ a, g = (galEquivZMod m k).symm a := ⟨(galEquivZMod m k g), by simp⟩
    calc
      _ ∣ s * ((σ[a, 1] - a.val.val) * stickelbergerElement k m)
            + (s * a.val.cast - r.cast : ℤ) * stickelbergerElement k m := ?_
      _ = (σ[a, s] - r) * stickelbergerElement k m := ?_
    · refine dvd_add (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_left (Int.cast_dvd_cast _ _ ?_) _)
      · exact dvd_single_sub_natCast_mul_stickelbergerElement k a
      · simp [← ZMod.intCast_eq_intCast_iff_dvd_sub, hr]
    · simp [← mul_assoc, ← add_mul, mul_sub, MonoidAlgebra.intCast_def]

variable {k} in
/-- `m` divides `β Θ` in `ℤ[G]` if and only if `ε β = 0`. -/
theorem lift_galEquivZMod_eq_zero_iff_dvd (β : ℤ[Gal(k/ℚ)]) :
    ε β = 0 ↔ (m : ℤ[Gal(k/ℚ)]) ∣ β * stickelbergerElement k m := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using dvd_sub_intCast_mul_stickelbergerElement (Int.cast_zero.trans h.symm)
  · obtain rfl | hm : m = 1 ∨ 1 < m := eq_or_lt_of_le' NeZero.one_le
    · exact Subsingleton.eq_zero _
    · have : Fact (1 < m) := ⟨hm⟩
      have h' := dvd_sub h (dvd_sub_intCast_mul_stickelbergerElement (ZMod.intCast_zmod_cast (ε β)))
      rw [sub_mul, sub_sub_self, MonoidAlgebra.natCast_def,
        MonoidAlgebra.single_one_dvd_iff_dvd_coeff] at h'
      specialize h' 1
      rwa [← zsmul_eq_mul, MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply,
        coeff_stickelbergerElement, map_one, inv_one, Units.val_one, Int.zsmul_eq_mul,
        ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, ZMod.intCast_zmod_cast, ZMod.val_one,
        Int.cast_natCast, Nat.cast_one, mul_one] at h'

/-- The Stickelberger ideal of `k`: the elements `ν` of `ℤ[G]` such that `m ν` is a multiple of
`Θ`. -/
noncomputable def stickelbergerIdeal : Ideal ℤ[Gal(k/ℚ)] :=
  (Ideal.span {stickelbergerElement k m}).colon {(m : ℤ[Gal(k/ℚ)])}

variable {k} in
theorem mem_stickelbergerIdeal (ν : ℤ[Gal(k/ℚ)]) :
    ν ∈ stickelbergerIdeal k m ↔ ∃ β, m * ν = β * stickelbergerElement k m := by
  have : IsAbelianGalois ℚ k := IsCyclotomicExtension.isAbelianGalois {m} ℚ k
  simp [stickelbergerIdeal, Submodule.mem_colon_singleton, Ideal.mem_span_singleton', eq_comm,
    mul_comm]

/-- The smoothed Stickelberger element `Θ_c = ∑_a ⌊c ⟨a⟩ / m⌋ σ_a⁻¹` of `ℤ[G]`, for `c : ℤ`.

If `c` is a unit `a` mod `m`, then `m Θ_c = (c - σ_a) Θ` : `Θ_c` is the element `(c - σ_a) θ`
of Washington, with `θ = Θ / m`, but it has integral coefficients. So it lies in the Stickelberger
ideal and annihilates the class group of `k`. Its coefficients are explicit, which is what
Herbrand's theorem uses: with `m = p`, they give the Voronoi congruences. -/
noncomputable def stickelbergerElementSmooth (c : ℤ) : ℤ[Gal(k/ℚ)] :=
  ∑ a : (ZMod m)ˣ, σ[a⁻¹, c * a.val.val / m]

theorem stickelbergerElementSmooth_def (c : ℤ) :
    stickelbergerElementSmooth k m c = ∑ a : (ZMod m)ˣ, σ[a⁻¹, c * a.val.val / m] := rfl

variable {m} in
theorem natCast_mul_stickelbergerElementSmooth {c : ℤ} {a : (ZMod m)ˣ} (ha : a = (c : ZMod m)) :
    m * stickelbergerElementSmooth k m c = (c - σ[a, 1]) * stickelbergerElement k m := by
  simp_rw [sub_mul, single_mul_stickelbergerElement, one_smul, stickelbergerElement_def,
    stickelbergerElementSmooth_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← Equiv.sum_comp (Equiv.inv _)]
  simp only [Equiv.inv_apply, inv_inv, MonoidAlgebra.natCast_def, MonoidAlgebra.intCast_def,
    MonoidAlgebra.single_mul_single, one_mul, ← MonoidAlgebra.single_sub, Units.val_mul, ha]
  refine Finset.sum_eq_zero fun b _ ↦ MonoidAlgebra.single_eq_zero.mpr ?_
  rw [show (c : ZMod m) * (b⁻¹ : (ZMod m)ˣ) = ((c * ((b⁻¹ : (ZMod m)ˣ) : ZMod m).val : ℤ) : ZMod m)
    by simp, ZMod.val_intCast, Int.emod_def, Int.cast_id]
  ring

variable {m} in
theorem stickelbergerElementSmooth_mem_stickelbergerIdeal {c : ℤ} (hc : IsCoprime c m) :
    stickelbergerElementSmooth k m c ∈ stickelbergerIdeal k m := by
  obtain ⟨a, ha⟩ := (ZMod.isUnit_intCast_iff_isCoprime c m).mpr hc.symm
  exact (mem_stickelbergerIdeal _ _).mpr ⟨c - σ[a, 1],
    natCast_mul_stickelbergerElementSmooth _ ha⟩

end Stickelberger
