/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Herbrand.Herbrand
public import Herbrand.PPart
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

open scoped MonoidAlgebra

namespace Minus

variable (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime]
  [IsCyclotomicExtension {p} ℚ K]

local notation3 "σ[" a ", " r "]" => MonoidAlgebra.single ((galEquivZMod p K).symm a) (r : ℤ)

noncomputable def idempotent (i : ℕ) : ℤ[Gal(K/ℚ)] :=
  -∑ t : (ZMod p)ˣ, σ[t, (t : ZMod p).val ^ (p - 1 - i)]

/- Commented out: to be restated on `Cl(K)[p]`.

variable {K p}

theorem single_smul_idempotent_smul {C : Cl(K)} (hC : addOrderOf C ∣ p) {i : ℕ} (hi : i ≤ p - 1)
    (a : (ZMod p)ˣ) :
    σ[a, 1] • idempotent K p i • C = ((a : ZMod p).val ^ i : ℤ) • idempotent K p i • C := by
  rw [idempotent, neg_smul, smul_neg, smul_neg, Finset.sum_smul, Finset.smul_sum, Finset.smul_sum,
    ← Equiv.sum_comp (Equiv.mulLeft a⁻¹)]
  simp_rw [smul_smul, MonoidAlgebra.single_mul_single, ← map_mul, one_mul, Equiv.coe_mulLeft,
    mul_inv_cancel_left]
  congr with t
  rw [← MonoidAlgebra.smul_single_one, ← MonoidAlgebra.smul_single_one _
    ((t.val.val : ℤ) ^ (p - 1 - i)), smul_assoc, smul_assoc, smul_smul, zsmul_eq_zsmul_iff_modEq]
  obtain h | h := hp.out.eq_one_or_self_of_dvd _ <| (addOrderOf_smul_dvd' σ[t, 1] C).trans hC
  · rw [h, Nat.cast_one]
    exact Int.modEq_one
  · rw [h, ← ZMod.intCast_eq_intCast_iff]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, ZMod.natCast_val, Int.cast_pow,
      ZMod.intCast_cast, dvd_refl, ZMod.cast_mul, ZMod.cast_id', id_eq, Int.cast_mul]
    rw [ZMod.inv_coe_unit, mul_pow, ← Units.val_pow_eq_pow_val, inv_pow_sub _ hi,
      ZMod.units_pow_card_sub_one_eq_one, inv_one, one_mul, Units.val_pow_eq_pow_val]

theorem sum_idempotent_smul {C : Cl(K)} (hC : addOrderOf C ∣ p) :
    ∑ i ∈ range (p - 1), idempotent K p i • C = C := by
  simp_rw +singlePass [idempotent, neg_smul, Finset.sum_neg_distrib, Finset.sum_smul,
    ← MonoidAlgebra.smul_single_one, smul_assoc]
  rw [Finset.sum_comm]
  have hsum {u : (ZMod p)ˣ} (hu : u ≠ 1) :
      (∑ i ∈ range (p - 1), u.val ^ (p - 1 - i) : ZMod p) = 0 := by
    rw [ne_eq, Units.ext_iff] at hu
    simp_rw [Finset.sum_range_reflect', pow_succ', ← Finset.mul_sum, geom_sum_eq hu (p - 1),
      ← Units.val_pow_eq_pow_val, ZMod.units_pow_card_sub_one_eq_one, Units.val_one, sub_self,
      zero_div, mul_zero]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 1), Finset.sum_eq_zero, zero_add]
  · rw [← Finset.sum_smul, map_one, ← MonoidAlgebra.one_def, one_smul, Units.val_one]
    simp_rw [ZMod.val_one, Nat.cast_one, one_pow]
    rw [sum_const, card_range, Int.nsmul_eq_mul, mul_one, Nat.cast_sub (hp.out.one_le),
      Nat.cast_one, sub_smul, one_smul, neg_sub, natCast_zsmul,
      addOrderOf_dvd_iff_nsmul_eq_zero.mp hC, sub_zero]
  · intro u hu
    rw [← Finset.sum_smul, ← addOrderOf_dvd_iff_zsmul_eq_zero]
    refine dvd_trans (Int.natCast_dvd_natCast.mpr ((addOrderOf_smul_dvd' σ[u, 1] C).trans hC)) ?_
    simp [← ZMod.intCast_zmod_eq_zero_iff_dvd, hsum (ne_of_mem_erase hu)]

-- Math proof: complex conjugation is `σ_{-1}` and `⟨-1⟩ = p - 1`, so `-C = (p - 1) ^ i • C`.
-- Since `i` is even, `(p - 1) ^ i ≡ 1 [ZMOD p]`, so `-C = C`. Then `addOrderOf C` divides both
-- `2` and `p`, and `p` is odd, so `C = 0`.
theorem eq_zero_of_even (hp₂ : p ≠ 2) {C : Cl(K)} (hC : addOrderOf C ∣ p) {i : ℕ} (hi : Even i)
    (hσ : ∀ a : (ZMod p)ˣ, σ[a, 1] • C = ((a : ZMod p).val ^ i : ℤ) • C)
    (hJ : σ[-1, 1] • C = -C) :
    C = 0 := by
  sorry

-- Math proof: if `C ≠ 0`, then `addOrderOf C = p`; apply `Herbrand.dvd_sum_of_orderOf_eq` with
-- `i = 1` and `c = p + 1`. For `0 ≤ b ≤ p - 1`, `⌊(p + 1) b / p⌋ = b`, so `p` divides
-- `∑_{b=1}^{p-1} b ^ (p - 1)`. By Fermat, this sum is `≡ p - 1 ≡ -1 [ZMOD p]`, a contradiction.
theorem eq_zero_of_single_smul_eq_val_smul {C : Cl(K)} (hC : addOrderOf C ∣ p)
    (hσ : ∀ a : (ZMod p)ˣ, σ[a, 1] • C = ((a : ZMod p).val : ℤ) • C) :
    C = 0 := by
  sorry
-/

end Minus
