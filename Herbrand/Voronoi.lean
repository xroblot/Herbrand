/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Herbrand.Prereqs.Bernoulli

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

/-- The Voronoi sum `S(c, n) = ∑_{b=1}^{p-1} b ^ (n - 1) ⌊c b / p⌋`. -/
def voronoiSum (p : ℕ) (c : ℤ) (n : ℕ) : ℤ :=
  ∑ b ∈ range p, (b : ℤ) ^ (n - 1) * (c * b / p)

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
      Rat.padicValuation_le_one_iff.mpr, Rat.padicValuation_le_one_iff.mpr, one_mul, one_mul,
      div_eq_mul_inv, div_mul_eq_mul_div, ← pow_sub₀ _ (by simpa using hp.out.ne_zero)]
    · have : 2 ≤ n - i := by grind [mem_range.mp hi]
      rw [← Valuation.mem_integer_iff, Nat.succ_sub_sub_succ, ← Nat.cast_add_one]
      refine pow_div_mem_pIntegrals' (by lia) ?_
      refine (Nat.factorization_le_of_le_pow (by grind)).trans (by lia : 1 ≤ n - i - 1)
    · lia [mem_range.mp hi]
    · simpa using hp.out.ne_one
    · apply Bernoulli.not_dvd_den_bernoulli h (by lia [mem_range.mp hi])
  · obtain rfl | hi' := Nat.eq_or_lt_of_le h.pos
    · rw [bernoulli_one, Nat.choose_one_right, add_tsub_cancel_right, mul_assoc, mul_div_assoc,
        Nat.cast_add_one, mul_div_cancel_left₀ _ (by positivity), mul_div_assoc, div_eq_mul_inv,
        ← pow_sub₀ _ (by simpa using hp.out.ne_zero) hn₂, Valuation.map_mul, Valuation.map_neg,
        Valuation.map_inv, ← Int.cast_ofNat, Rat.padicValuation_cast, ← Nat.cast_pow,
        Int.padicValuation_eq_one_iff.mpr (Int.natCast_dvd_ofNat.not.mpr hp2), inv_one, one_mul,
        Rat.padicValuation_natCast]
      exact Int.padicValuation_le_one p _
    · simp [bernoulli_eq_zero_of_odd h hi']

-- Math proof:
-- For `b < p`, write `c b = p q_b + r_b` with `q_b = c b / p` and `0 ≤ r_b < p`. Since `p ∤ c b`
-- for `b ≠ 0`, `b ↦ r_b` permutes `{1, …, p - 1}` (multiplication by `c` mod `p`), so
-- `∑_b r_b ^ n = ∑_b b ^ n`. By the binomial theorem,
-- `(c b) ^ n = (r_b + p q_b) ^ n ≡ r_b ^ n + n p q_b r_b ^ (n-1) [ZMOD p²]`, and
-- `p q_b r_b ^ (n-1) ≡ p q_b (c b) ^ (n-1) [ZMOD p²]` since `r_b ≡ c b [ZMOD p]`. Summing over `b`,
-- `c ^ n ∑_b b ^ n ≡ ∑_b b ^ n + n p c ^ (n-1) S(c, n) [ZMOD p²]`, that is, `p²` divides
-- `(c ^ n - 1) ∑_b b ^ n - n p c ^ (n-1) S(c, n)`.
theorem sq_dvd_pow_sub_one_mul_sum_range_pow_sub {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) {n : ℕ}
    (hn : 1 ≤ n) :
    (p : ℤ) ^ 2 ∣
      (c ^ n - 1) * ∑ b ∈ range p, (b : ℤ) ^ n - n * p * c ^ (n - 1) * voronoiSum p c n := by
  sorry

-- Math proof:
-- By `sum_range_pow_sub_mul_bernoulli_div_mem`, `(∑_b b ^ n - p B_n) / p² ∈ ℤ_(p)`, and by
-- `sq_dvd_pow_sub_one_mul_sum_range_pow_sub`, the quotient
-- `((c ^ n - 1) ∑_b b ^ n - n p c ^ (n-1) S(c, n)) / p²` is an integer. The difference of
-- the second and `c ^ n - 1` times the first is the claim.
theorem pow_sub_one_mul_bernoulli_sub_div_mem {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) {n : ℕ} (hn : Even n)
    (hn₂ : 2 ≤ n) (hnp : n ≤ p - 1) :
    ((c ^ n - 1) * bernoulli n - n * c ^ (n - 1) * voronoiSum p c n) / p ∈
      (Rat.padicValuation p).integer := by
  sorry

end Voronoi
