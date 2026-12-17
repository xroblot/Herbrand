/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Action of `ℤ[G]` on a commutative division monoid

If a monoid `G` acts on a commutative division monoid `M` by monoid homomorphisms, then `ℤ[G]`
acts on `M` by `m ^ ∑ nᵍ g = ∏ (g • m) ^ nᵍ`. This covers commutative groups, such as the class
group of a number field, and commutative groups with zero, such as a field or the fractional
ideals of a Dedekind domain.

Most of the rules of exponentiation only hold for units: in a group with zero,
`0 ^ (single g 1 + single g (-1)) = 1` but `0 ^ single g 1 * 0 ^ single g (-1) = 0`.
In a commutative group, the hypothesis `IsUnit m` is given by `Group.isUnit m`.
-/

public section

variable {G M : Type*} [Monoid G] [DivisionCommMonoid M] [MulDistribMulAction G M] {m : M}

private theorem isUnit_smul' (g : G) (hm : IsUnit m) : IsUnit (g • m) :=
  hm.map (MulDistribMulAction.toMonoidHom M g)

private theorem smul_inv_of_isUnit (g : G) (hm : IsUnit m) : g • m⁻¹ = (g • m)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by rw [← smul_mul', hm.mul_inv_cancel, smul_one])).symm

private theorem smul_zpow_of_isUnit (g : G) (hm : IsUnit m) (n : ℤ) :
    g • m ^ n = (g • m) ^ n := by
  cases n with
  | ofNat n => simp [smul_pow']
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, smul_inv_of_isUnit g (hm.pow _), smul_pow']

private theorem isUnit_zpow (hm : IsUnit m) (n : ℤ) : IsUnit (m ^ n) := by
  obtain ⟨u, rfl⟩ := hm
  rw [← Units.val_zpow_eq_zpow_val]
  exact (u ^ n).isUnit

private theorem zpow_add_of_isUnit (hm : IsUnit m) (a b : ℤ) : m ^ (a + b) = m ^ a * m ^ b := by
  obtain ⟨u, rfl⟩ := hm
  simp only [← Units.val_zpow_eq_zpow_val, zpow_add, Units.val_mul]

namespace MonoidAlgebra

/-- The action of `ℤ[G]` on a commutative division monoid `M` on which `G` acts by monoid
homomorphisms: `m ^ ∑ nᵍ g = ∏ (g • m) ^ nᵍ`. -/
instance : Pow M (MonoidAlgebra ℤ G) where
  pow m θ := θ.coeff.prod fun g n ↦ (g • m) ^ n

theorem pow_def (m : M) (θ : MonoidAlgebra ℤ G) :
    m ^ θ = θ.coeff.prod fun g n ↦ (g • m) ^ n := rfl

@[simp]
theorem pow_zero (m : M) : m ^ (0 : MonoidAlgebra ℤ G) = 1 := by
  simp [pow_def]

@[simp]
theorem pow_single (m : M) (g : G) (n : ℤ) : m ^ single g n = (g • m) ^ n := by
  simp [pow_def]

@[simp]
theorem pow_one (m : M) : m ^ (1 : MonoidAlgebra ℤ G) = m := by
  simp [one_def]

@[simp]
theorem one_pow (θ : MonoidAlgebra ℤ G) : (1 : M) ^ θ = 1 := by
  simp [pow_def]

theorem mul_pow (m m' : M) (θ : MonoidAlgebra ℤ G) : (m * m') ^ θ = m ^ θ * m' ^ θ := by
  simp [pow_def, mul_zpow, Finsupp.prod_mul]

theorem pow_add (hm : IsUnit m) (θ θ' : MonoidAlgebra ℤ G) : m ^ (θ + θ') = m ^ θ * m ^ θ' := by
  simp_rw [pow_def, coeff_add]
  exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _)
    fun g ↦ zpow_add_of_isUnit (isUnit_smul' g hm)

theorem pow_sum {ι : Type*} (hm : IsUnit m) (s : Finset ι) (θ : ι → MonoidAlgebra ℤ G) :
    m ^ (∑ i ∈ s, θ i) = ∏ i ∈ s, m ^ θ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, pow_add hm, ih]

theorem isUnit_pow (hm : IsUnit m) (θ : MonoidAlgebra ℤ G) : IsUnit (m ^ θ) := by
  induction θ using induction_linear with
  | zero => simp
  | add θ θ' h h' => rw [pow_add hm]; exact h.mul h'
  | single g n => rw [pow_single]; exact isUnit_zpow (isUnit_smul' g hm) n

theorem pow_neg (hm : IsUnit m) (θ : MonoidAlgebra ℤ G) : m ^ (-θ) = (m ^ θ)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by rw [← pow_add hm, add_neg_cancel, pow_zero])).symm

theorem pow_sub (hm : IsUnit m) (θ θ' : MonoidAlgebra ℤ G) : m ^ (θ - θ') = m ^ θ / m ^ θ' := by
  rw [sub_eq_add_neg, pow_add hm, pow_neg hm, div_eq_mul_inv]

theorem pow_nsmul (hm : IsUnit m) (n : ℕ) (θ : MonoidAlgebra ℤ G) :
    m ^ (n • θ) = (m ^ θ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [add_smul, one_smul, pow_add hm, ih, pow_succ]

theorem pow_zsmul (hm : IsUnit m) (n : ℤ) (θ : MonoidAlgebra ℤ G) :
    m ^ (n • θ) = (m ^ θ) ^ n := by
  obtain ⟨s, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [natCast_zsmul, pow_nsmul hm, zpow_natCast]
  · rw [neg_zsmul, natCast_zsmul, pow_neg hm, pow_nsmul hm, zpow_neg, zpow_natCast]

theorem inv_pow (hm : IsUnit m) (θ : MonoidAlgebra ℤ G) : m⁻¹ ^ θ = (m ^ θ)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by rw [← mul_pow, hm.mul_inv_cancel, one_pow])).symm

theorem smul_pow (hm : IsUnit m) (g : G) (θ : MonoidAlgebra ℤ G) :
    g • m ^ θ = m ^ (single g 1 * θ) := by
  induction θ using induction_linear with
  | zero => simp
  | add θ θ' h h' => rw [pow_add hm, smul_mul', h, h', mul_add, pow_add hm]
  | single h n =>
    rw [single_mul_single, one_mul, pow_single, pow_single, mul_smul,
      smul_zpow_of_isUnit g (isUnit_smul' h hm)]

/-- Multiplication in `ℤ[G]` acts in the reversed order, since `G` acts on the left. -/
theorem pow_mul (hm : IsUnit m) (θ θ' : MonoidAlgebra ℤ G) : m ^ (θ * θ') = (m ^ θ') ^ θ := by
  induction θ using induction_linear with
  | zero => simp
  | add θ₁ θ₂ h₁ h₂ => rw [add_mul, pow_add hm, pow_add (isUnit_pow hm θ'), h₁, h₂]
  | single g n =>
    rw [show single g n = n • single g 1 by rw [smul_single, smul_eq_mul, mul_one],
      smul_mul_assoc, pow_zsmul hm, pow_zsmul (isUnit_pow hm θ'), ← smul_pow hm, pow_single,
      zpow_one]

end MonoidAlgebra
