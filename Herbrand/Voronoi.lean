/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Herbrand.Prereqs.Bernoulli
public import Herbrand.Prereqs.ZMod

/-!
# Congruences for Bernoulli numbers

Let `p` be an odd prime, `n` an even integer with `2 ≤ n ≤ p - 1` and `c` an integer prime to
`p`. We prove the Voronoi congruence `(c ^ n - 1) * B_n ≡ n * c ^ (n - 1) * S(c, n) [mod p]` in
`ℤ_(p)`, where `S(c, n) = ∑_{b=1}^{p-1} b ^ (n - 1) * ⌊c * b / p⌋`. As a consequence, if `c`
generates `(ZMod p)ˣ`, `n ≤ p - 3` and `p` divides `S(c, n)`, then `p` divides the numerator of
`B_n`.

This is Chapter 2 of the blueprint.
-/

@[expose] public section

open Finset

namespace Voronoi

variable {p : ℕ} [hp : Fact p.Prime]

open Bernoulli

theorem sum_range_pow_sub_mul_bernoulli_div_mem {n : ℕ} (hn : Even n) (hn₂ : 2 ≤ n)
    (hnp : n ≤ p - 1) :
    ((∑ b ∈ range p, (b : ℚ) ^ n) - p * bernoulli n) / p ^ 2 ∈ (Rat.padicValuation p).integer := by
  have hp2 : ¬ p ∣ 2 := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).not.mpr (by lia)
  rw [sum_range_pow, Finset.sum_range_succ, Nat.choose_succ_self_right, add_tsub_cancel_left,
    pow_one, ← mul_rotate, Nat.cast_add_one, mul_div_cancel_right₀ _ (by positivity),
    add_sub_cancel_right, Finset.sum_div, Valuation.mem_integer_iff]
  refine Valuation.map_sum_le (Rat.padicValuation p) fun i hi ↦ ?_
  obtain h | h := i.even_or_odd
  · grw [mul_div_assoc, mul_div_assoc, Valuation.map_mul, Valuation.map_mul,
      Rat.padicValuation_le_one_iff.mpr (not_dvd_den_bernoulli h (by lia [mem_range.mp hi])),
      Rat.padicValuation_le_one_iff.mpr (by simpa using hp.out.ne_one), one_mul, one_mul,
      div_eq_mul_inv, div_mul_eq_mul_div, ← pow_sub₀ _ (by simpa using hp.out.ne_zero)
      (by lia [mem_range.mp hi])]
    replace hn₂ : 2 ≤ n - i := by grind [mem_range.mp hi]
    have hn' : n + 1 < p ^ (n - i - 1 + 1) := by
      refine lt_of_lt_of_le ?_ <| Nat.pow_le_pow_right hp.out.pos (by lia : 2 ≤ n - i - 1 + 1)
      lia [lt_self_pow₀ hp.out.one_lt one_lt_two]
    rw [← Valuation.mem_integer_iff, Nat.succ_sub_sub_succ, ← Nat.cast_add_one]
    exact pow_div_mem_integer (by lia) hn'
  · obtain rfl | hi' := Nat.eq_or_lt_of_le h.pos
    · rw [bernoulli_one, Nat.choose_one_right, add_tsub_cancel_right, mul_assoc, mul_div_assoc,
        Nat.cast_add_one, mul_div_cancel_left₀ _ (by positivity), mul_div_assoc, div_eq_mul_inv,
        ← pow_sub₀ _ (by simpa using hp.out.ne_zero) hn₂, Valuation.map_mul, Valuation.map_neg,
        Valuation.map_inv, ← Int.cast_ofNat, Rat.padicValuation_cast, ← Nat.cast_pow,
        Int.padicValuation_eq_one_iff.mpr (Int.natCast_dvd_ofNat.not.mpr hp2), inv_one, one_mul,
        Rat.padicValuation_natCast]
      exact Int.padicValuation_le_one p _
    · simp [bernoulli_eq_zero_of_odd h hi']

theorem _root_.ZMod.intCast_pow_eq_emod_pow_add (x : ℤ) (n b : ℕ) :
    (x : ZMod (b ^ 2)) ^ n = ↑(x % b) ^ n + n * b * ↑(x / b) * ↑(x % b) ^ (n - 1) := by
  obtain _ | m := n
  · simp
  calc
    _ = ((b : ZMod (b ^ 2)) * ↑(x / ↑b) + ↑(x % ↑b)) ^ (m + 1) := by
      congr 1
      exact_mod_cast congr_arg (Int.castRingHom _) <| (Int.mul_ediv_add_emod x b).symm
    _ = ↑(x % ↑b) ^ (m + 1) + (↑m + 1) * ↑b * ↑(x / ↑b) * ↑(x % ↑b) ^ m := by
      rw [add_pow, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
      · simp; ring
      · intro i hi
        rw [mul_pow, ← Nat.cast_pow,
          (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow b (by lia)), zero_mul, zero_mul,
          zero_mul]
    _ = _ := by rw [Nat.add_sub_cancel_right, Nat.cast_add_one]

theorem sq_dvd_pow_sub_one_mul_sum_range_pow_sub {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) {n : ℕ} :
    (p : ℤ) ^ 2 ∣ (c ^ n - 1) * ∑ b ∈ range p, (b : ℤ) ^ n -
      n * p * c ^ (n - 1) * ∑ b ∈ range p, (b : ℤ) ^ (n - 1) * (c * b / p) := by
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub, eq_comm]
  push_cast
  have h₁ : ∑ b ∈ range p, ((c * b % p : ℤ): ZMod (p ^ 2)) ^ n =
      ∑ b ∈ range p, (b : ZMod (p ^ 2)) ^ n := by
    rw [eq_comm, Finset.sum_range_eq_sum_zmod, ← Equiv.sum_comp
      (Equiv.mulLeft₀ (c : ZMod p) (by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd])),
      Finset.sum_range_eq_sum_zmod]
    simp [Equiv.mulLeft₀_apply, ← ZMod.val_intCast]
  have h₂ {x : ℕ} : (p : ZMod (p ^ 2)) * ↑(c * ↑x % ↑p) ^ (n - 1) = p * (c * x) ^ (n - 1) := by
    norm_cast
    rw [ZMod.intCast_eq_intCast_iff, Nat.cast_pow, pow_two]
    exact Int.ModEq.mul_left' <| Int.ModEq.pow _ <| Int.mod_modEq _ _
  calc
    _ = (∑ b ∈ range p, ↑(c ^ n) * ↑(b ^ n : ℤ) - ∑ b ∈ range p, ↑(b ^ n : ℤ) : ZMod (p ^ 2)) := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      norm_cast
    _ = ∑ b ∈ range p, ↑n * (↑p * ↑(c * ↑b % ↑p) ^ (n - 1)) * ↑(c * ↑b / ↑p) := by
      simp_rw [Int.cast_pow, ← mul_pow, ← Int.cast_mul, Int.cast_natCast,
        fun x ↦ ZMod.intCast_pow_eq_emod_pow_add (c * x), Finset.sum_add_distrib, h₁,
        add_sub_cancel_left]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
      simp_rw [h₂, mul_assoc, ← Finset.mul_sum, mul_pow, mul_assoc, ← Finset.mul_sum]

-- Math proof:
-- By `sum_range_pow_sub_mul_bernoulli_div_mem`, `(∑_b b ^ n - p B_n) / p² ∈ ℤ_(p)`, and by
-- `sq_dvd_pow_sub_one_mul_sum_range_pow_sub`, the quotient
-- `((c ^ n - 1) ∑_b b ^ n - n p c ^ (n-1) S(c, n)) / p²` is an integer. The difference of
-- the second and `c ^ n - 1` times the first is the claim.
theorem pow_sub_one_mul_bernoulli_sub_div_mem {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) {n : ℕ} (hn : Even n)
    (hn₂ : 2 ≤ n) (hnp : n ≤ p - 1) :
    ((c ^ n - 1) * bernoulli n -
      n * c ^ (n - 1) * ∑ b ∈ range p, (b : ℤ) ^ (n - 1) * (c * b / p)) / p ∈
        (Rat.padicValuation p).integer := by
  

  sorry

-- Math proof:
-- Write `S = ∑_b b ^ (n-1) ⌊c b / p⌋ = p k`. By `pow_sub_one_mul_bernoulli_sub_div_mem`,
-- `(c ^ n - 1) B_n / p = ((c ^ n - 1) B_n - n c ^ (n-1) S) / p + n c ^ (n-1) k ∈ ℤ_(p)`.
-- Since `c` has order `p - 1` mod `p` and `0 < n < p - 1`, `p ∤ c ^ n - 1`, so `c ^ n - 1` is a
-- unit of `ℤ_(p)` and `B_n / p ∈ ℤ_(p)`. As `p ∤ (B_n).den` (`Bernoulli.not_dvd_den_bernoulli`),
-- `p ∣ (B_n).num`.
theorem dvd_num_bernoulli_of_dvd_sum {c : ℤ} (hc : orderOf (c : ZMod p) = p - 1) {n : ℕ}
    (hn : Even n) (hn₂ : 2 ≤ n) (hnp : n ≤ p - 3)
    (hS : (p : ℤ) ∣ ∑ b ∈ range p, (b : ℤ) ^ (n - 1) * (c * b / p)) :
    (p : ℤ) ∣ (bernoulli n).num := by
  sorry

end Voronoi
