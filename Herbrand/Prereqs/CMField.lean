/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

/-!
# Complex conjugation of a CM field as an element of `Gal(k/ℚ)`

Copied from SKW (`SKW/Prereqs/KroneckerWeber.lean`, `SKW/Upstream.lean` and
`Archive/Prereqs/CyclotomicField.lean`).

## Main definitions

* `NumberField.IsCMField.ratComplexConj`: complex conjugation of the CM field `k`, as an element
  of `Gal(k/ℚ)`.

## Main results

* `NumberField.IsCMField.complexConj_eq_inv_of_isPrimitiveRoot`: complex conjugation sends a
  primitive root of unity to its inverse.
* `NumberField.IsCMField.orderOf_ratComplexConj`: `ratComplexConj k` has order `2`.
* `NumberField.IsCMField.ratComplexConj_mem_center`: `ratComplexConj k` is central in `Gal(k/ℚ)`.
* `IsCyclotomicExtension.Rat.galEquivZMod_symm_neg_one`: for `k = ℚ(ζ_n)`, the automorphism
  `σ_{-1}` is `ratComplexConj k`.
-/

@[expose] public section

open NumberField ComplexEmbedding

section RootsOfUnity

/-- A complex-conjugation-type automorphism sends a root of unity to its inverse. -/
theorem NumberField.ComplexEmbedding.IsConj.eq_inv_of_pow_eq_one {k : Type*} [Field k]
    {F : Type*} [Field F] [Algebra F k] {φ : k →+* ℂ} {σ : Gal(k/F)}
    (hσ : IsConj φ σ) {ζ : k} {n : ℕ} [NeZero n] (hζ : ζ ^ n = 1) :
    σ ζ = ζ⁻¹ := by
  apply φ.injective
  rw [IsConj.eq hσ, RCLike.star_def, ← Complex.inv_eq_conj, map_inv₀]
  exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ, map_one]) (NeZero.ne n)

/-- A complex-conjugation-type automorphism sends a primitive root of unity to its inverse. -/
theorem NumberField.ComplexEmbedding.IsConj.eq_inv_of_isPrimitiveRoot {k : Type*} [Field k]
    {F : Type*} [Field F] [Algebra F k] {φ : k →+* ℂ} {σ : Gal(k/F)}
    (hσ : IsConj φ σ) {ζ : k} {n : ℕ} [NeZero n] (hζ : IsPrimitiveRoot ζ n) :
    σ ζ = ζ⁻¹ :=
  hσ.eq_inv_of_pow_eq_one hζ.pow_eq_one

/-- Complex conjugation of a CM field sends a primitive root of unity to its inverse. This is the
version of `NumberField.IsCMField.complexConj_torsion` for an arbitrary primitive root. -/
theorem NumberField.IsCMField.complexConj_eq_inv_of_isPrimitiveRoot {k : Type*} [Field k]
    [NumberField k] [IsCMField k] {ζ : k} {n : ℕ} [NeZero n] (hζ : IsPrimitiveRoot ζ n) :
    complexConj k ζ = ζ⁻¹ :=
  (isConj_complexConj k
    (Classical.choice (inferInstance : Nonempty (k →+* ℂ)))).eq_inv_of_isPrimitiveRoot hζ

end RootsOfUnity

namespace NumberField.IsCMField

variable (k : Type*) [Field k] [CharZero k] [Algebra.IsIntegral ℚ k] [IsCMField k]

/-- Complex conjugation of the CM field `k`, as an element of `Gal(k/ℚ)`. -/
noncomputable def ratComplexConj : Gal(k/ℚ) :=
  (complexConj k).restrictScalars ℚ

variable {k}

@[simp]
theorem ratComplexConj_apply (x : k) : ratComplexConj k x = complexConj k x := rfl

/-- Complex conjugation, as an element of `Gal(k/ℚ)`, is the conjugation of any complex
embedding of `k`. -/
theorem isConj_ratComplexConj (φ : k →+* ℂ) : IsConj φ (ratComplexConj k) :=
  isConj_complexConj k φ

/-- Any conjugation in `Gal(k/ℚ)` is the complex conjugation of the CM field `k`. -/
theorem eq_ratComplexConj {φ : k →+* ℂ} {σ : Gal(k/ℚ)} (hσ : IsConj φ σ) :
    σ = ratComplexConj k :=
  hσ.ext (isConj_ratComplexConj φ)

variable (k)

/-- Complex conjugation has order `2` in `Gal(k/ℚ)`. -/
theorem orderOf_ratComplexConj : orderOf (ratComplexConj k) = 2 :=
  (orderOf_injective (AlgEquiv.restrictScalarsHom ℚ)
    (AlgEquiv.restrictScalars_injective ℚ) (complexConj k)).trans (orderOf_complexConj k)

/-- Complex conjugation is central in `Gal(k/ℚ)`. -/
theorem ratComplexConj_mem_center : ratComplexConj k ∈ Subgroup.center Gal(k/ℚ) := by
  let φ : k →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  refine Subgroup.mem_center_iff.mpr fun σ ↦ ?_
  rw [← _root_.eq_inv_mul_iff_mul_eq, ← mul_assoc,
    eq_ratComplexConj <| (isConj_ratComplexConj φ).comp σ]

end NumberField.IsCMField

namespace IsCyclotomicExtension.Rat

open IsCMField

variable (n : ℕ) [NeZero n] (k : Type*) [Field k] [NumberField k] [IsCyclotomicExtension {n} ℚ k]

/-- The automorphism of `ℚ(ζ_n)` corresponding to `a ∈ (ℤ/nℤ)ˣ` under `galEquivZMod` acts on every
`n`-th root of unity as raising to the `z`-th power, for any integer `z` representing `a`. -/
theorem galEquivZMod_symm_apply_of_pow_eq {a : (ZMod n)ˣ} {z : ℤ} (haz : (z : ZMod n) = a) {x : k}
    (hx : x ^ n = 1) :
    (galEquivZMod n k).symm a x = x ^ z := by
  have hx₀ : x ≠ 0 := fun h ↦ by simp [h, zero_pow (NeZero.ne n)] at hx
  rw [galEquivZMod_apply_of_pow_eq n k _ hx, MulEquiv.apply_symm_apply]
  obtain ⟨m, hm⟩ : (n : ℤ) ∣ z - ((a : ZMod n).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, haz, sub_self]
  rw [show z = ((a : ZMod n).val : ℤ) + n * m by linarith, zpow_add₀ hx₀, zpow_mul,
    zpow_natCast, zpow_natCast, hx, one_zpow, mul_one]

/-- For `k = ℚ(ζ_n)` a CM field, the automorphism of `k` corresponding to `-1 ∈ (ℤ/nℤ)ˣ` under
`galEquivZMod` is complex conjugation. -/
theorem galEquivZMod_symm_neg_one [IsCMField k] :
    (galEquivZMod n k).symm (-1) = ratComplexConj k := by
  have hζ := IsCyclotomicExtension.zeta_spec n ℚ k
  refine AlgEquiv.coe_toAlgHom_injective <| AlgHom.ext_of_adjoin_eq_top
    (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ) (Set.eqOn_singleton.mpr ?_)
  change (galEquivZMod n k).symm (-1) (zeta n ℚ k) = ratComplexConj k (zeta n ℚ k)
  rw [galEquivZMod_symm_apply_of_pow_eq n k (z := -1) (by simp) (zeta_pow n ℚ k), zpow_neg_one,
    ratComplexConj_apply, complexConj_eq_inv_of_isPrimitiveRoot hζ]

end IsCyclotomicExtension.Rat
