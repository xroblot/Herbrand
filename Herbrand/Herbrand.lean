/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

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

open Finset NumberField IsCyclotomicExtension Rat

namespace Herbrand

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K]

-- Math proof:
-- `σ_t⁻¹ = σ_(t⁻¹)`, so `σ_t⁻¹ C = C ^ ⟨t⁻¹⟩ ^ i`. By Fermat's little theorem,
-- `⟨t⁻¹⟩ ^ i ≡ ⟨t⟩ ^ (p - 1 - i) [MOD p]`, and `C ^ p = 1`.
theorem inv_smul_eq_pow {C : ClassGroup (𝓞 K)} (hCp : C ^ p = 1) {i : ℕ}
    (hC : ∀ a : (ZMod p)ˣ, (galEquivZMod p K).symm a • C = C ^ (a : ZMod p).val ^ i)
    (hi : i ≤ p - 1) (t : (ZMod p)ˣ) :
    ((galEquivZMod p K).symm t)⁻¹ • C = C ^ (t : ZMod p).val ^ (p - 1 - i) := by
  sorry

-- Math proof:
-- By definition, `Θ_c = ∑_t ⌊c ⟨t⟩ / p⌋ σ_t⁻¹`, so by `inv_smul_eq_pow`,
-- `C ^ Θ_c = ∏_t (σ_t⁻¹ C) ^ ⌊c ⟨t⟩ / p⌋ = ∏_t C ^ (⟨t⟩ ^ (p - 1 - i) ⌊c ⟨t⟩ / p⌋)`.
-- Reindex the product over `t ∈ (ZMod p)ˣ` by `b = ⟨t⟩ ∈ {1, …, p - 1}`; the term `b = 0` of the
-- sum over `range p` is zero since `⌊c 0 / p⌋ = 0`.
theorem pow_stickelbergerElementSmooth_eq_zpow {C : ClassGroup (𝓞 K)} (hCp : C ^ p = 1) {i : ℕ}
    (hC : ∀ a : (ZMod p)ˣ, (galEquivZMod p K).symm a • C = C ^ (a : ZMod p).val ^ i)
    (hi : i ≤ p - 1) (c : ℤ) :
    C ^ Stickelberger.stickelbergerElementSmooth K p c =
      C ^ ∑ b ∈ range p, (b : ℤ) ^ (p - i - 1) * (c * b / p) := by
  sorry

-- Math proof:
-- Since `p ∤ c`, `C ^ Θ_c = 1` (`Stickelberger.pow_stickelbergerElementSmooth_eq_one`), so
-- `C ^ S = 1` with `S = ∑_b b ^ (p - i - 1) ⌊c b / p⌋` by `pow_stickelbergerElementSmooth_eq_zpow`.
-- As `C ≠ 1` and `C ^ p = 1`, the order of `C` is `p`, hence `p ∣ S`.
theorem dvd_sum_of_ne_one {C : ClassGroup (𝓞 K)} (hC₁ : C ≠ 1) (hCp : C ^ p = 1) {i : ℕ}
    (hC : ∀ a : (ZMod p)ˣ, (galEquivZMod p K).symm a • C = C ^ (a : ZMod p).val ^ i)
    (hi : i ≤ p - 1) {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    (p : ℤ) ∣ ∑ b ∈ range p, (b : ℤ) ^ (p - i - 1) * (c * b / p) := by
  sorry

-- Math proof:
-- Let `n = p - i`. Since `p` and `i` are odd, `n` is even, and `2 ≤ n ≤ p - 3`. Let `c` be an
-- integer whose class generates the cyclic group `(ZMod p)ˣ`, so `orderOf (c : ZMod p) = p - 1`
-- and `p ∤ c`. By `dvd_sum_of_ne_one`, `p` divides `∑_b b ^ (n - 1) ⌊c b / p⌋`, and by
-- `Voronoi.dvd_num_bernoulli_of_dvd_sum`, `p` divides the numerator of `B_n`.
theorem dvd_num_bernoulli {i : ℕ} (hi : Odd i) (hi₃ : 3 ≤ i) (hip : i ≤ p - 2)
    {C : ClassGroup (𝓞 K)} (hC₁ : C ≠ 1) (hCp : C ^ p = 1)
    (hC : ∀ a : (ZMod p)ˣ, (galEquivZMod p K).symm a • C = C ^ (a : ZMod p).val ^ i) :
    (p : ℤ) ∣ (bernoulli (p - i)).num := by
  
  have : IsCyclic (ZMod p)ˣ := by infer_instance

  sorry

end Herbrand
