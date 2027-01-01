/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Herbrand.Herbrand
public import Herbrand.Prereqs.OrderOfElement
public import Herbrand.Prereqs.ClassGroup
public import Herbrand.Prereqs.CMField
public import Herbrand.Prereqs.RelNorm
public import Herbrand.Prereqs.Representation

public import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# The minus part of the class number

Let `p` be an odd prime and `k = ℚ(ζ_p)`. If `p` divides `h⁻`, then `p` divides the numerator of
some Bernoulli number `B_n` with `n` even and `2 ≤ n ≤ p - 3`.

This is Chapter 4 of the blueprint.

## Notation

* `Cl(k)[p]`: the `p`-torsion of `Cl(k)`, the `ℤ[Gal(k/ℚ)]`-submodule of the classes killed by `p`.
-/

@[expose] public section

attribute [-simp] ZMod.inv_coe_unit

open Finset NumberField IsCyclotomicExtension Rat Stickelberger Representation

open MonoidAlgebra

namespace Minus

local notation3 "Cl(" k ")[" p "]" =>
  LinearMap.ker (p • LinearMap.id : Cl(k) →ₗ[ℤ[Gal(k/ℚ)]] Cl(k))

theorem mem_torsion_iff_addOrderOf_dvd {k : Type*} [Field k] [NumberField k] {p : ℕ} {C : Cl(k)} :
    C ∈ Cl(k)[p] ↔ addOrderOf C ∣ p :=
  addOrderOf_dvd_iff_nsmul_eq_zero.symm

section minusPart

variable (k : Type*) [Field k] [NumberField k] [IsCMField k]

theorem single_ratComplexConj_mem_center :
    (single (IsCMField.ratComplexConj k) 1 : ℤ[Gal(k/ℚ)]) ∈ Subring.center ℤ[Gal(k/ℚ)] :=
  Subring.mem_center_iff.mpr fun r ↦ (single_commute (fun g ↦ (Subgroup.mem_center_iff.mp
    (IsCMField.ratComplexConj_mem_center k) g).symm) (fun _ ↦ Commute.one_left _) r).eq.symm

noncomputable def minusPart : Submodule ℤ[Gal(k/ℚ)] Cl(k) where
  __ := (DistribSMul.toAddMonoidHom Cl(k)
    (single (IsCMField.ratComplexConj k) 1 + 1 : ℤ[Gal(k/ℚ)])).ker
  smul_mem' r C hC := by
    rw [AddSubgroup.mem_carrier, AddMonoidHom.mem_ker, DistribSMul.toAddMonoidHom_apply, add_smul,
      one_smul] at hC
    rw [AddSubgroup.mem_carrier, AddMonoidHom.mem_ker, DistribSMul.toAddMonoidHom_apply, add_smul,
      one_smul, smul_smul, ← Subring.mem_center_iff.mp (single_ratComplexConj_mem_center k),
      ← smul_smul, ← smul_add, hC, smul_zero]

variable {k}

theorem mem_minusPart_iff {C : Cl(k)} :
    C ∈ minusPart k ↔ single (IsCMField.ratComplexConj k) (1 : ℤ) • C = -C := by
  rw [minusPart, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup, AddSubgroup.mem_toAddSubmonoid,
    AddMonoidHom.mem_ker, DistribSMul.toAddMonoidHom_apply, add_smul, one_smul,
    add_eq_zero_iff_eq_neg]

end minusPart

variable (k : Type*) [Field k] [NumberField k] (p : ℕ) [hp : Fact p.Prime]
  [IsCyclotomicExtension {p} ℚ k]

local notation3 "σ[" a ", " r "]" => MonoidAlgebra.single ((galEquivZMod p k).symm a) (r : ℤ)

noncomputable def idempotent (i : ℕ) : ℤ[Gal(k/ℚ)] :=
  -∑ t : (ZMod p)ˣ, σ[t, (t : ZMod p).val ^ (p - 1 - i)]

variable {k p}

omit [IsCyclotomicExtension {p} ℚ k] in
theorem sum_single_smul_eq_zero [IsGalois ℚ k] (C : Cl(k)) :
    (∑ g : Gal(k/ℚ), single g (1 : ℤ)) • C = 0 := by
  rw [sum_smul, ← (ClassGroup.rep _ _).asModuleEquiv.map_eq_zero_iff, map_sum,
    ← Additive.toMul.apply_eq_iff_eq, toMul_sum, toMul_zero]
  simp only [asModuleEquiv_map_smul, asAlgebraHom_single, one_smul,
    ofMulDistribMulAction_apply_apply, toMul_ofMul]
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective
    (Additive.toMul ((ClassGroup.rep Gal(k/ℚ) (𝓞 k)).asModuleEquiv C))
  simp_rw [← hI, ClassGroup.smul_mk0, ← map_prod]
  refine ClassGroup.mk0_eq_one_iff'.mpr ⟨I.val.absNorm, ?_⟩
  simp only [SubmonoidClass.coe_finsetProd, nonZeroDivisors.val_smul]
  rw [← Ideal.span_singleton_absNorm_eq_prod_smul]

theorem idempotent_smul_eq_zero {i : ℕ} (hi : p - 1 ≤ i) (C : Cl(k)) :
    idempotent k p i • C = 0 := by
  have : IsGalois ℚ k := isGalois {p} ℚ k
  rw [idempotent, ← Equiv.sum_comp (galEquivZMod p k).toEquiv]
  simpa [Nat.sub_eq_zero_of_le hi] using sum_single_smul_eq_zero C

theorem single_smul_idempotent_smul {C : Cl(k)} (hC : C ∈ Cl(k)[p]) {i : ℕ} (a : (ZMod p)ˣ) :
    σ[a, 1] • idempotent k p i • C = (a.val.val : ℤ) ^ i • idempotent k p i • C := by
  obtain hi | hi := le_or_gt i (p - 1)
  · rw [idempotent, neg_smul, smul_neg, smul_neg, smul_smul, Finset.mul_sum, Finset.sum_smul,
      Finset.sum_smul, Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft a⁻¹)]
    simp_rw [single_mul_single, ← map_mul, one_mul, Equiv.coe_mulLeft, mul_inv_cancel_left, neg_inj]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← smul_single_one, ← smul_single_one _ (b.val.val ^ (p - 1 - i) : ℤ), smul_assoc, smul_assoc,
      smul_smul, zsmul_eq_zsmul_iff_modEq]
    obtain h | h := hp.out.eq_one_or_self_of_dvd _ <| mem_torsion_iff_addOrderOf_dvd.mp (Cl(k)[p].smul_mem σ[b, 1] hC)
    · rw [h, Nat.cast_one]
      exact Int.modEq_one
    · rw [h, ← ZMod.intCast_eq_intCast_iff]
      simp_rw [Int.cast_mul, Units.val_mul, ZMod.natCast_val, Int.cast_pow, ZMod.intCast_cast,
        ZMod.cast_mul dvd_rfl, ZMod.cast_id', id_eq, mul_pow, ← Units.val_pow_eq_pow_val,
        inv_pow_sub _ hi, ZMod.units_pow_card_sub_one_eq_one, inv_one, one_mul]
  · rw [idempotent_smul_eq_zero hi.le, smul_zero, smul_zero]

theorem sum_idempotent_smul {C : Cl(k)} (hC : C ∈ Cl(k)[p]) :
    ∑ i ∈ range (p - 1), idempotent k p i • C = C := by
  have h {b : (ZMod p)ˣ} (hx : b ∈ univ.erase 1) :
      ∑ i ∈ range (p - 1), σ[b, b.val.val ^ (p - 1 - i)] • C  = 0 := by
    simp_rw +singlePass [← smul_single_one, smul_assoc, ← Finset.sum_smul,
      Finset.sum_range_reflect', pow_succ', ← Finset.mul_sum]
    refine addOrderOf_dvd_iff_zsmul_eq_zero.mp ?_
    obtain h | h := hp.out.eq_one_or_self_of_dvd _ <|
      mem_torsion_iff_addOrderOf_dvd.mp (Submodule.smul_mem _ σ[b, 1] hC)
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
  rwa [← addOrderOf_dvd_iff_nsmul_eq_zero, ← mem_torsion_iff_addOrderOf_dvd]

omit [IsCyclotomicExtension {p} ℚ k] in
/-- If `p` is odd, then the only class in the minus part of `Cl(k)[p]` fixed by complex
conjugation is `0`. -/
theorem eq_zero_of_single_smul_eq_self [IsCMField k] (hp₂ : p ≠ 2) {C : Cl(k)}
    (hC : C ∈ Cl(k)[p] ⊓ minusPart k) (hJ : single (IsCMField.ratComplexConj k) (1 : ℤ) • C = C) :
    C = 0 := by
  rw [← AddMonoid.addOrderOf_eq_one_iff]
  refine (hp.out.eq_one_or_self_of_dvd _
    (mem_torsion_iff_addOrderOf_dvd.mp hC.1)).resolve_right fun h ↦ hp₂ ?_
  rwa [mem_minusPart_iff.mp hC.2, neg_eq_iff_add_eq_zero, ← two_nsmul,
    ← addOrderOf_dvd_iff_nsmul_eq_zero,h, Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two] at hJ

/-- Complex conjugation acts trivially on the even eigenspaces of `Cl(k)[p]`. -/
theorem single_smul_idempotent_smul_of_even [IsCMField k] {C : Cl(k)} (hC : C ∈ Cl(k)[p])
    {i : ℕ} (hi : Even i) :
    single (IsCMField.ratComplexConj k) (1 : ℤ) • idempotent k p i • C = idempotent k p i • C := by
  rw [← galEquivZMod_symm_neg_one p k, single_smul_idempotent_smul hC,
    zsmul_eq_zsmul_iff_modEq.mpr, one_smul]
  obtain h | h := hp.out.eq_one_or_self_of_dvd _ <| mem_torsion_iff_addOrderOf_dvd.mp <|
    Submodule.smul_mem _ (idempotent k p i) hC
  · rw [h, Nat.cast_one]
    exact Int.modEq_one
  · simp [h, ← ZMod.intCast_eq_intCast_iff, hi]

/-- The eigenspace of `Cl(k)[p]` for the Teichmüller character is trivial. -/
theorem eq_zero_of_single_smul_eq_val_smul {C : Cl(k)} (hC : C ∈ Cl(k)[p])
    (hσ : ∀ a : (ZMod p)ˣ, σ[a, 1] • C = (a.val.val : ℤ) • C) :
    C = 0 := by
  rw [mem_torsion_iff_addOrderOf_dvd] at hC
  refine AddMonoid.addOrderOf_eq_one_iff.mp <|
    (hp.out.eq_one_or_self_of_dvd _ hC).resolve_right fun h ↦ ?_
  have h_main := Module.mem_annihilator.mp (stickelbergerElement_mem_annihilator k p) C
  simp_rw +singlePass [stickelbergerElement_def, Finset.sum_smul,
    ← MonoidAlgebra.smul_single_one, smul_assoc, hσ, ← smul_assoc, ← Finset.sum_smul,
    ← addOrderOf_dvd_iff_zsmul_eq_zero, h, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum,
    Int.zsmul_eq_mul, Int.cast_mul, ZMod.natCast_val, ZMod.intCast_cast, ZMod.cast_id', id_eq,
    Units.mul_inv, sum_const, nsmul_eq_mul, mul_one, card_univ, ZMod.card_units_eq_totient,
    Nat.totient_prime hp.out, ZMod.natCast_eq_zero_iff] at h_main
  have := hp.out.two_le
  grind [Nat.le_of_dvd (by grind) h_main]

/-- If `p` divides the order of the minus part of `Cl(k)`, then `p` divides the numerator of some
Bernoulli number `B_n` with `n` even and `2 ≤ n ≤ p - 3`. -/
theorem exists_dvd_num_bernoulli_of_dvd_card [IsCMField k] (hp₂ : p ≠ 2)
    (h : p ∣ Nat.card (minusPart k)) :
    ∃ n, Even n ∧ 2 ≤ n ∧ n ≤ p - 3 ∧ (p : ℤ) ∣ (bernoulli n).num := by
  have : Finite (Cl(k)) := .of_equiv _ (ClassGroup.rep Gal(k/ℚ) (𝓞 k)).asModuleEquiv.toEquiv.symm
  have : Fintype (minusPart k) := Fintype.ofFinite (minusPart k)
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨⟨C, hCm⟩, hCp⟩ := exists_prime_addOrderOf_dvd_card p h
  have hC : C ∈ Cl(k)[p] ⊓ minusPart k :=
    ⟨mem_torsion_iff_addOrderOf_dvd.mpr <| addOrderOf_coe (⟨C, hCm⟩ : minusPart k) ▸ hCp.dvd, hCm⟩
  have hC₀ : C ≠ 0 := by
    rintro rfl
    exact hp.out.ne_one (by rwa [← addOrderOf_coe, addOrderOf_zero, eq_comm] at hCp)
  obtain ⟨i, hi, hiC⟩ : ∃ (i : ℕ) (hi : i ∈ range (p - 1)), idempotent k p i • C ≠ 0 := by
    contrapose! hC₀
    simp_rw +singlePass +contextual [← sum_idempotent_smul hC.1, hC₀, Finset.sum_const_zero]
  have hi₀ : Odd i := by
    contrapose! hiC
    exact eq_zero_of_single_smul_eq_self hp₂ (Submodule.smul_mem _ _ hC) <|
      single_smul_idempotent_smul_of_even hC.1 hiC
  have hi₁ : i ≠ 1 := by
    contrapose hiC
    refine eq_zero_of_single_smul_eq_val_smul (Submodule.smul_mem _ _ hC.1) fun _ ↦ ?_
    rw [single_smul_idempotent_smul hC.1, hiC, pow_one]
  refine ⟨p - i, Nat.Odd.sub_odd (hp.out.eq_two_or_odd'.resolve_left hp₂) hi₀, by grind, by lia, ?_⟩
  let D := ((ClassGroup.rep Gal(k/ℚ) (𝓞 k)).asModuleEquiv (idempotent k p i • C)).toMul
  refine Herbrand.dvd_num_bernoulli (p := p) (k := k) (C := D)
    hi₀ (by lia) (by lia [mem_range.mp hi]) ?_ fun _ ↦ ?_
  · refine (hp.out.eq_one_or_self_of_dvd _ ?_).resolve_left fun h ↦ hiC ?_
    · rw [← addOrderOf_ofMul_eq_orderOf, ofMul_toMul,  ← AddEquiv.coe_toAddEquiv,
        AddEquiv.addOrderOf_eq,  ← mem_torsion_iff_addOrderOf_dvd]
      exact (Cl(k)[p]).smul_mem _ hC.1
    · rwa [orderOf_eq_one_iff, toMul_eq_one, LinearEquiv.map_eq_zero_iff] at h
  · rw [← Representation.toMul_asModuleEquiv_single_smul, ← toMul_nsmul, ← map_nsmul,
      single_smul_idempotent_smul hC.1, ← Int.natCast_pow, natCast_zsmul]

end Minus
