/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Herbrand.Herbrand
public import Herbrand.Prereqs.OrderOfElement

/-!
# The minus part of the class number

Let `p` be an odd prime and `K = ℚ(ζ_p)`. If `p` divides `h⁻`, then `p` divides the numerator of
some Bernoulli number `B_k` with `k` even and `2 ≤ k ≤ p - 3`.

This is Chapter 4 of the blueprint.
-/

@[expose] public section

attribute [-simp] ZMod.inv_coe_unit

open Finset NumberField IsCyclotomicExtension Rat Stickelberger Representation

open MonoidAlgebra

namespace Minus

variable (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime]
  [IsCyclotomicExtension {p} ℚ K]

local notation3 "σ[" a ", " r "]" => MonoidAlgebra.single ((galEquivZMod p K).symm a) (r : ℤ)

noncomputable def idempotent (i : ℕ) : ℤ[Gal(K/ℚ)] :=
  -∑ t : (ZMod p)ˣ, σ[t, (t : ZMod p).val ^ (p - 1 - i)]

variable {K p}

theorem single_smul_idempotent_smul {C : Cl(K)} (hC : C ∈ Cl(K)[p]) {i : ℕ} (hi : i ≤ p - 1)
    (a : (ZMod p)ˣ) :
    σ[a, 1] • idempotent K p i • C = (a.val.val : ℤ) ^ i • idempotent K p i • C := by
  rw [idempotent, neg_smul, smul_neg, smul_neg, smul_smul, Finset.mul_sum, Finset.sum_smul,
    Finset.sum_smul, Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft a⁻¹)]
  simp_rw [single_mul_single, ← map_mul, one_mul, Equiv.coe_mulLeft, mul_inv_cancel_left, neg_inj]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← smul_single_one, ← smul_single_one _ (b.val.val ^ (p - 1 - i) : ℤ), smul_assoc, smul_assoc,
    smul_smul, zsmul_eq_zsmul_iff_modEq]
  rw [mem_torsion_iff_addOrderOf_dvd] at hC
  obtain h | h := hp.out.eq_one_or_self_of_dvd _ <| (addOrderOf_smul_dvd' (σ[b, 1]) C).trans hC
  · rw [h, Nat.cast_one]
    exact Int.modEq_one
  · rw [h, ← ZMod.intCast_eq_intCast_iff]
    simp_rw [Int.cast_mul, Units.val_mul, ZMod.natCast_val, Int.cast_pow, ZMod.intCast_cast,
      ZMod.cast_mul dvd_rfl, ZMod.cast_id', id_eq, mul_pow, ← Units.val_pow_eq_pow_val,
      inv_pow_sub _ hi, ZMod.units_pow_card_sub_one_eq_one, inv_one, one_mul]

theorem sum_idempotent_smul {C : Cl(K)} (hC : C ∈ Cl(K)[p]) :
    ∑ i ∈ range (p - 1), idempotent K p i • C = C := by
  rw [mem_torsion_iff_addOrderOf_dvd] at hC
  have h {b : (ZMod p)ˣ} (hx : b ∈ univ.erase 1) :
      ∑ i ∈ range (p - 1), σ[b, b.val.val ^ (p - 1 - i)] • C  = 0 := by
    simp_rw +singlePass [← smul_single_one, smul_assoc, ← Finset.sum_smul,
      Finset.sum_range_reflect', pow_succ', ← Finset.mul_sum]
    refine addOrderOf_dvd_iff_zsmul_eq_zero.mp ?_
    obtain h | h := hp.out.eq_one_or_self_of_dvd _ <| (addOrderOf_smul_dvd' (σ[b, 1]) C).trans hC
    · simp only [h, Nat.cast_one, ZMod.natCast_val, isUnit_one, IsUnit.dvd]
    · simp only [h, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.natCast_val, Int.cast_mul,
        ZMod.intCast_cast, ZMod.cast_id', id_eq, Int.cast_sum, Int.cast_pow, mul_eq_zero,
        Units.ne_zero, false_or, geom_sum_eq (Units.val_eq_one.not.mpr (mem_erase.mp hx).1)]
      simp [← Units.val_pow_eq_pow_val, ZMod.units_pow_card_sub_one_eq_one]
  simp_rw [idempotent, neg_smul, Finset.sum_neg_distrib, Finset.sum_smul]
  rw [Finset.sum_comm, ← Finset.sum_erase_add _ _ (Finset.mem_univ 1)]
  simp_rw +contextual [h, sum_const_zero, zero_add, Units.val_one, ZMod.val_one, Nat.cast_one,
    one_pow, map_one, ← MonoidAlgebra.one_def, one_smul, sum_const, card_range,
    neg_eq_iff_add_eq_zero, ← succ_nsmul, Nat.sub_add_cancel hp.out.one_le]
  rwa [← addOrderOf_dvd_iff_nsmul_eq_zero]

-- Math proof: complex conjugation is `σ_{-1}` and `⟨-1⟩ = p - 1`, so `-C = (p - 1) ^ i • C`.
-- Since `i` is even, `(p - 1) ^ i ≡ 1 [ZMOD p]`, so `-C = C`. Then `addOrderOf C` divides both
-- `2` and `p` (`mem_torsion_iff_addOrderOf_dvd`), and `p` is odd, so `C = 0`.
theorem eq_zero_of_even (hp₂ : p ≠ 2) {C : Cl(K)} (hC : C ∈ Cl(K)[p]) {i : ℕ} (hi : Even i)
    (hσ : ∀ a : (ZMod p)ˣ, σ[a, 1] • C = (a.val.val : ℤ) ^ i • C)
    (hJ : σ[-1, 1] • C = -C) :
    C = 0 := by
  sorry

-- Math proof: if `C ≠ 0`, then `addOrderOf C = p` (`mem_torsion_iff_addOrderOf_dvd`); apply
-- `Herbrand.dvd_sum_of_orderOf_eq` with `i = 1` and `c = p + 1`. For `0 ≤ b ≤ p - 1`, `⌊(p + 1) b / p⌋ = b`, so `p` divides
-- `∑_{b=1}^{p-1} b ^ (p - 1)`. By Fermat, this sum is `≡ p - 1 ≡ -1 [ZMOD p]`, a contradiction.
theorem eq_zero_of_single_smul_eq_val_smul {C : Cl(K)} (hC : C ∈ Cl(K)[p])
    (hσ : ∀ a : (ZMod p)ˣ, σ[a, 1] • C = (a.val.val : ℤ) • C) :
    C = 0 := by
  sorry

end Minus
