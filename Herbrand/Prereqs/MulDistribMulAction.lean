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

section IsUnit

variable {α β F : Type*} [DivisionMonoid α] [DivisionMonoid β] [FunLike F α β]
  [MonoidHomClass F α β] {a : α}

theorem IsUnit.zpow (ha : IsUnit a) (n : ℤ) :
    IsUnit (a ^ n) := by
  obtain ⟨u, rfl⟩ := ha
  rw [← Units.val_zpow_eq_zpow_val]
  exact (u ^ n).isUnit

theorem IsUnit.zpow_add (ha : IsUnit a) (m n : ℤ) :
    a ^ (m + n) = a ^ m * a ^ n := by
  obtain ⟨u, rfl⟩ := ha
  simp only [← Units.val_zpow_eq_zpow_val, _root_.zpow_add, Units.val_mul]

theorem IsUnit.map_inv (ha : IsUnit a) (φ : F) :
    φ a⁻¹ = (φ a)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by rw [← map_mul, ha.mul_inv_cancel, map_one])).symm

theorem IsUnit.map_zpow (ha : IsUnit a) (φ : F) (n : ℤ) :
    φ (a ^ n) = φ a ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, (ha.pow _).map_inv φ, map_pow]

end IsUnit

variable {G M : Type*} [Monoid G] [DivisionCommMonoid M] [MulDistribMulAction G M] {m : M}

private theorem isUnit_smul' (g : G) (hm : IsUnit m) : IsUnit (g • m) :=
  hm.map (MulDistribMulAction.toMonoidHom M g)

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
    fun g ↦ (isUnit_smul' g hm).zpow_add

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
  | single g n => rw [pow_single]; exact (isUnit_smul' g hm).zpow n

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
    rw [single_mul_single, one_mul, pow_single, pow_single, mul_smul]
    exact (isUnit_smul' h hm).map_zpow (MulDistribMulAction.toMonoidHom M g) n

/-- Multiplication in `ℤ[G]` acts in the reversed order, since `G` acts on the left. -/
theorem pow_mul (hm : IsUnit m) (θ θ' : MonoidAlgebra ℤ G) :
    m ^ (θ * θ') = (m ^ θ') ^ θ := by
  induction θ using induction_linear with
  | zero => simp
  | add θ₁ θ₂ h₁ h₂ => rw [add_mul, pow_add hm, pow_add (isUnit_pow hm θ'), h₁, h₂]
  | single g n =>
    rw [show single g n = n • single g 1 by rw [smul_single, smul_eq_mul, mul_one],
      smul_mul_assoc, pow_zsmul hm, pow_zsmul (isUnit_pow hm θ'), ← smul_pow hm, pow_single,
      zpow_one]

theorem map_pow {N F : Type*} [DivisionCommMonoid N] [MulDistribMulAction G N] [FunLike F M N]
    [MonoidHomClass F M N] (φ : F) (hφ : ∀ (g : G) (x : M), φ (g • x) = g • φ x) (hm : IsUnit m)
    (θ : MonoidAlgebra ℤ G) :
    φ (m ^ θ) = φ m ^ θ := by
  induction θ using induction_linear with
  | zero => simp
  | add α₁ α₂ h₁ h₂ => rw [pow_add hm, pow_add (hm.map φ), map_mul, h₁, h₂]
  | single g r =>
    rw [pow_single, pow_single, (isUnit_smul' g hm).map_zpow, hφ]

end MonoidAlgebra

attribute [local instance] Units.mulDistribMulActionRight in
theorem Units.val_monoidAlgebra_pow (u : Mˣ) (θ : MonoidAlgebra ℤ G) :
    ((u ^ θ : Mˣ) : M) = (u : M) ^ θ :=
  MonoidAlgebra.map_pow (Units.coeHom M) (fun _ _ ↦ rfl) (Group.isUnit u) θ
