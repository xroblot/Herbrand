/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Herbrand.Prereqs.Bernoulli
public import Herbrand.Prereqs.BigOperators
public import Herbrand.Prereqs.Padic
public import Herbrand.Prereqs.Rat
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
  have hpq : (p : ℚ) ≠ 0 := by simpa using hp.out.ne_zero
  rw [sum_range_pow, Finset.sum_range_succ, Nat.choose_succ_self_right, add_tsub_cancel_left,
    pow_one, ← mul_rotate, Nat.cast_add_one, mul_div_cancel_right₀ _ (by positivity),
    add_sub_cancel_right, Finset.sum_div]
  refine sum_mem fun b hb ↦ ?_
  rw [mem_range] at hb
  obtain rfl | h := eq_or_ne b (n - 1)
  · obtain rfl | h := hn₂.eq_or_lt
    · norm_num
      field_simp
      rw [one_div, Valuation.mem_integer_iff, Valuation.map_neg, Rat.padicValuation_le_one_iff,
        Rat.inv_ofNat_den]
      exact (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).not.mpr (by lia)
    · simp [bernoulli_eq_zero_of_odd (by grind : Odd (n - 1)) (by lia : 1 < n - 1)]
  · rw [div_right_comm, mul_div_assoc, mul_div_assoc, mul_assoc]
    refine mul_mem ?_ <| mul_mem (natCast_mem _ _) ?_
    · rw [Valuation.mem_integer_iff, Rat.padicValuation_le_one_iff]
      exact not_dvd_den_bernoulli (by lia)
    · rw [div_eq_mul_inv _ ((p : ℚ) ^ 2), ← Nat.cast_add_one, ← pow_sub₀ _ hpq (by lia)]
      refine pow_div_mem_integer (by lia) <|
        lt_of_lt_of_le ?_ <| Nat.pow_le_pow_right hp.out.pos (by lia : 2 ≤ n + 1 - b - 2 + 1)
      lia [lt_self_pow₀ hp.out.one_lt one_lt_two]

theorem _root_.ZMod.intCast_pow_eq_emod_pow_add (x : ℤ) (n b : ℕ) :
    (x : ZMod (b ^ 2)) ^ n = ↑(x % b) ^ n + n * b * ↑(x / b) * ↑(x % b) ^ (n - 1) := by
  obtain _ | m := n
  · simp
  nth_rewrite 1 [← Int.mul_ediv_add_emod x b]
  rw [Int.cast_add, add_pow, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp; ring
  · intro i hi
    rw [Int.cast_mul, mul_pow, Int.cast_natCast, ← Nat.cast_pow, (ZMod.natCast_eq_zero_iff _ _).mpr,
      zero_mul, zero_mul, zero_mul]
    exact Nat.pow_dvd_pow b (Nat.le_add_left 2 i)

theorem sq_dvd_pow_sub_one_mul_sum_range_pow_sub {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) {n : ℕ} :
    (p : ℤ) ^ 2 ∣ (c ^ n - 1) * ((∑ b ∈ range p, b ^ n) : ℤ) -
      p * (n * c ^ (n - 1) * ∑ x ∈ range p, x ^ (n - 1) * (c * x / p)) := by
  have hcp : IsCoprime c p := by
    rwa [isCoprime_comm, (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd]
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub, sub_mul, one_mul, eq_comm,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  push_cast
  simp_rw [← mul_pow, ← Int.cast_natCast (R := ZMod (p ^ 2)), ← Int.cast_mul,
    fun x ↦ ZMod.intCast_pow_eq_emod_pow_add (c * x)]
  rw [Finset.sum_add_distrib, Finset.sum_range_mul_emod hcp (fun x ↦ (x : ZMod (p ^ 2)) ^ n),
    add_sub_cancel_left]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have h {x : ℕ} : (p : ZMod (p ^ 2)) * ↑(c * ↑x % ↑p) ^ (n - 1) = p * (c * x) ^ (n - 1) := by
    rw_mod_cast [ZMod.intCast_eq_intCast_iff, Nat.cast_pow, pow_two]
    exact Int.ModEq.mul_left' <| Int.ModEq.pow _ <| Int.mod_modEq _ _
  grind [mul_right_comm, mul_assoc _ (p : ZMod (p ^ 2)), mul_pow]

theorem pow_sub_one_mul_bernoulli_div_sub_div_mem {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) {n : ℕ} (hn : Even n)
    (hn₂ : 2 ≤ n) (hnp : n ≤ p - 1) :
    (c ^ n - 1) * bernoulli n / p -
      (n * c ^ (n - 1) * ∑ b ∈ range p, (b : ℤ) ^ (n - 1) * (c * b / p)) / p ∈
        (Rat.padicValuation p).integer := by
  have hp₀ : (p : ℚ) ≠ 0 := by simpa using hp.out.ne_zero
  have heq₁ := Subring.mul_mem _ (intCast_mem (Rat.padicValuation p).integer (c ^ n - 1)) <|
      sum_range_pow_sub_mul_bernoulli_div_mem hn hn₂ hnp
  push_cast at heq₁
  rw [← sub_div, ← mul_div_mul_left _ _ hp₀, ← pow_two, ← add_mem_cancel_left heq₁, ← mul_div_assoc,
    ← add_div, mul_sub, mul_sub, mul_left_comm, sub_add_sub_cancel]
  obtain ⟨d, hd⟩ := sq_dvd_pow_sub_one_mul_sum_range_pow_sub (n := n) hc
  rw_mod_cast [hd, Rat.mul_divInt_cancel_left (by simpa using hp₀)]
  exact intCast_mem _ d

theorem dvd_num_bernoulli_of_dvd_sum {c : ℤ} (hc : orderOf (c : ZMod p) = p - 1) {n : ℕ}
    (hn : Even n) (hn₂ : 2 ≤ n) (hnp : n ≤ p - 3)
    (hS : (p : ℤ) ∣ ∑ b ∈ range p, (b : ℤ) ^ (n - 1) * (c * b / p)) :
    (p : ℤ) ∣ (bernoulli n).num := by
  suffices (c ^ n - 1 ) * (bernoulli n) / p ∈ (Rat.padicValuation p).integer by
    have hcn : Rat.padicValuation p (c ^ n - 1) = 1 := by
      contrapose! hc
      rw [← Int.cast_pow, ← Int.cast_one, ← Int.cast_sub, Rat.padicValuation_cast,
        ne_eq, Int.padicValuation_eq_one_iff, not_not, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
        Int.cast_sub, Int.cast_pow, Int.cast_one, sub_eq_zero, ← orderOf_dvd_iff_pow_eq_one] at hc
      grind [Nat.le_of_dvd (by lia : 0 < n) hc]
    have hden := Int.padicValuation_eq_one_iff.mpr <|
       Int.natCast_dvd_natCast.not.mpr <| (not_dvd_den_bernoulli (by lia : n < p - 1))
    refine Int.padicValuation_lt_one_iff.mp <| lt_of_le_of_lt ?_ (by simp : WithZero.exp (-1) < 1)
    rwa [Valuation.mem_integer_iff, Valuation.map_div, Valuation.map_mul, Rat.padicValuation_self,
      div_le_one₀ (by simp), Rat.padicValuation_eq_num_div_den p (bernoulli n), hcn, hden,
      one_mul, div_one] at this
  have hcp : ¬ (p : ℤ) ∣ c := by
    contrapose! hc
    grind [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc, orderOf_zero]
  rw [← add_mem_cancel_left
    (neg_mem <| pow_sub_one_mul_bernoulli_div_sub_div_mem hcp hn hn₂ (by lia)),
    neg_sub, sub_add_cancel, mul_div_assoc]
  refine mul_mem ?_ ?_
  · rw [← Int.cast_pow, ← Int.cast_natCast, ← Int.cast_mul]
    exact intCast_mem _ _
  · obtain ⟨d, hd⟩ := hS
    rw [hd, Rat.intCast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (by simpa using hp.out.ne_zero)]
    exact intCast_mem _ _

end Voronoi
