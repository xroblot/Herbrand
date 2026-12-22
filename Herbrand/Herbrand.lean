/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Herbrand.Prereqs.BigOperators
public import Herbrand.StickelbergerIdeal
public import Herbrand.Voronoi

/-!
# Herbrand's theorem

Let `p` be an odd prime, `K = ℚ(ζ_p)` and `G = Gal(K/ℚ)`. Let `i` be an odd integer with
`3 ≤ i ≤ p - 2`. If there is an ideal class `C ≠ 1` of `K` with `C ^ p = 1` and
`σₐ C = C ^ (a ^ i)` for all `a ∈ (ZMod p)ˣ`, then `p` divides the numerator of the Bernoulli
number `B_(p - i)`.

This is Chapter 3 of the blueprint.
-/

@[expose] public section

open Finset NumberField IsCyclotomicExtension Rat Stickelberger Representation

namespace Herbrand

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K]

theorem inv_smul_eq_pow {C : ClassGroup (𝓞 K)} (hCp : orderOf C ∣ p) {i : ℕ}
    (hC : ∀ a : (ZMod p)ˣ, (galEquivZMod p K).symm a • C = C ^ (a : ZMod p).val ^ i)
    (hi : i ≤ p - 1) (t : (ZMod p)ˣ) :
    ((galEquivZMod p K).symm t⁻¹) • C = C ^ (t : ZMod p).val ^ (p - i - 1) := by
  rw [hC, pow_eq_pow_iff_modEq]
  obtain h | h := (Nat.dvd_prime hp.out).mp hCp
  · exact h ▸ Nat.modEq_one
  · rw [h, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.sub_right_comm,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, pow_sub₀ _ t.ne_zero hi,
      ZMod.pow_card_sub_one_eq_one t.ne_zero, one_mul, Units.val_inv_eq_inv_val, inv_pow]

theorem prod_smul_zpow_eq_zpow {C : ClassGroup (𝓞 K)} (hCp : orderOf C ∣ p) {i : ℕ}
    (hC : ∀ a : (ZMod p)ˣ, (galEquivZMod p K).symm a • C = C ^ (a : ZMod p).val ^ i)
    (hi : i ≤ p - 1) (c : ℤ) :
    ∏ a : (ZMod p)ˣ, ((galEquivZMod p K).symm a⁻¹ • C) ^ (c * (a : ZMod p).val / p) =
      C ^ ∑ b ∈ range p, (b : ℤ) ^ (p - i - 1) * (c * b / p) := by
  rw [← Finset.prod_zpow_eq_zpow_sum, Finset.prod_range_eq_prod_zmod,
    Fintype.prod_eq_prod_compl_mul (0 : ZMod p), ZMod.natCast_val, ZMod.cast_zero,
    mul_zero, Int.zero_ediv, mul_zero, zpow_ofNat, pow_zero, mul_one, Fintype.prod_compl_zero]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [inv_smul_eq_pow hCp hC hi, ← zpow_natCast, ← zpow_mul, Int.natCast_pow]

theorem dvd_sum_of_orderOf_eq {C : ClassGroup (𝓞 K)} (hC₀ : orderOf C = p) {i : ℕ}
    (hC : ∀ a : (ZMod p)ˣ, (galEquivZMod p K).symm a • C = C ^ (a : ZMod p).val ^ i)
    (hi : i ≤ p - 1) {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    (p : ℤ) ∣ ∑ b ∈ range p, (b : ℤ) ^ (p - i - 1) * (c * b / p) := by
  have hcp : IsCoprime c p := by
    rwa [isCoprime_comm, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast,
      hp.out.coprime_iff_not_dvd, ← Int.natCast_dvd]
  have := Module.mem_annihilator.mp (stickelbergerElementSmooth_mem_annihilator (k := K) hcp)
    ((ClassGroup.rep _ _).asModuleEquiv.symm (.ofMul C))
  rw [← (ClassGroup.rep _ _).asModuleEquiv.map_eq_zero_iff, asModuleEquiv_map_smul,
    stickelbergerElementSmooth_def, map_sum, LinearMap.sum_apply] at this
  simp_rw [asAlgebraHom_single, LinearMap.smul_apply, LinearEquiv.apply_symm_apply,
    ofMulDistribMulAction_apply_apply, toMul_ofMul, ← ofMul_zpow, ← ofMul_prod,
    ofMul_eq_zero] at this
  rwa [prod_smul_zpow_eq_zpow (hC₀ ▸ dvd_rfl) hC hi, ← orderOf_dvd_iff_zpow_eq_one, hC₀] at this

theorem dvd_num_bernoulli {i : ℕ} (hi : Odd i) (hi₃ : 3 ≤ i) (hip : i ≤ p - 2)
    {C : ClassGroup (𝓞 K)} (hC₀ : orderOf C = p)
    (hC : ∀ a : (ZMod p)ˣ, (galEquivZMod p K).symm a • C = C ^ (a : ZMod p).val ^ i) :
    (p : ℤ) ∣ (bernoulli (p - i)).num := by
  have hp' : Odd p := hp.out.odd_of_ne_two <| by lia
  obtain ⟨c, hc⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_units, Nat.card_zmod] at hc
  refine Voronoi.dvd_num_bernoulli_of_dvd_sum (c := c.val.val) (by simpa [orderOf_units])
    (hp'.tsub_odd hi) (by lia) (by lia) ?_
  exact dvd_sum_of_orderOf_eq hC₀ hC (by lia) (by simp [← ZMod.intCast_zmod_eq_zero_iff_dvd])

end Herbrand
