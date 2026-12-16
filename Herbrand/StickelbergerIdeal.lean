/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Herbrand.Prereqs.MonoidAlgebra
public import Herbrand.Prereqs.MulChar
public import Herbrand.Prereqs.MulDistribMulAction
public import Herbrand.Prereqs.Normal
public import Herbrand.Prereqs.Stickelberger

/-!
# Stickelberger's theorem for the Stickelberger ideal

Let `k = ℚ(ζ_m)` and `G = Gal(k/ℚ)`. Stickelberger's theorem says that the Stickelberger element
`Θ = ∑ ⟨a⟩ σₐ⁻¹ ∈ ℤ[G]` annihilates the class group of `k`. We prove that every `ν ∈ ℤ[G]` such
that `m ν` is a multiple of `Θ` in `ℤ[G]` annihilates the class group of `k`.

This is Chapter 1 of the blueprint.
-/

@[expose] public section

open IsCyclotomicExtension Rat NumberField

open scoped IsMulCommutative MonoidAlgebra

namespace Stickelberger

section GroupRing

variable (k : Type*) [Field k] [NumberField k] (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} ℚ k]

-- The cyclotomic character `ε : ℤ[G] → ZMod m`, `σₐ ↦ a`. Not a declaration: the names
-- `cyclotomicCharacter` and `modularCyclotomicCharacter` are taken in Mathlib.
local notation3 "ε" => MonoidAlgebra.lift ℤ (ZMod m) Gal(k/ℚ)
  ((Units.coeHom (ZMod m)).comp (galEquivZMod m k).toMonoidHom)

-- The element `r σ_a` of `ℤ[G]`, for `a : (ZMod m)ˣ` and `r : ℤ`.
local notation3 "σ[" a ", " r "]" => MonoidAlgebra.single ((galEquivZMod m k).symm a) (r : ℤ)

variable {k} in
/-- The cyclotomic character of `∑ r_a σ_a` is `∑ r_a a`. -/
theorem lift_galEquivZMod_apply (β : ℤ[Gal(k/ℚ)]) :
    ε β = ∑ a : (ZMod m)ˣ, (β.coeff ((galEquivZMod m k).symm a) : ZMod m) * a := by
  rw [MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Equiv.sum_comp (galEquivZMod m k).toEquiv.symm]
  simp

variable {m} in
theorem dvd_single_sub_natCast_mul_stickelbergerElement (a : (ZMod m)ˣ) :
    (m : ℤ[Gal(k/ℚ)]) ∣ (σ[a, 1] - a.val.val) * stickelbergerElement k m := by
  classical
  rw [sub_mul, stickelbergerElement_def]
  nth_rewrite 1 [← Equiv.sum_comp (Equiv.mulLeft a)]
  simp_rw [Equiv.coe_mulLeft, Finset.mul_sum, MonoidAlgebra.single_mul_single, ← map_mul,
    mul_inv, mul_inv_cancel_left, one_mul, ← Finset.sum_sub_distrib,
    MonoidAlgebra.natCast_def, MonoidAlgebra.single_mul_single, one_mul, ← MonoidAlgebra.single_sub]
  refine MonoidAlgebra.single_one_dvd_iff_dvd_coeff.mpr fun g ↦ ?_
  obtain ⟨b, rfl⟩ : ∃ b, g = (galEquivZMod m k).symm b⁻¹ := ⟨(galEquivZMod m k g)⁻¹, by simp⟩
  simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    ← ZMod.intCast_eq_intCast_iff_dvd_sub]

variable {m} in
/-- The product of `r σ_a` and the Stickelberger element `Θ` is `r ∑_b ⟨a b⟩ σ_b⁻¹`. -/
theorem single_mul_stickelbergerElement (a : (ZMod m)ˣ) (r : ℤ) :
    σ[a, r] * stickelbergerElement k m = r • ∑ b : (ZMod m)ˣ, σ[b⁻¹, (a * b).val.val] := by
  have : IsAbelianGalois ℚ k := IsCyclotomicExtension.isAbelianGalois {m} ℚ k
  rw [show σ[a, r] = r • σ[a, 1] by simp]
  rw [← Equiv.sum_comp (Equiv.mulLeft a⁻¹), Algebra.smul_mul_assoc]
  simp [stickelbergerElement_def, Finset.mul_sum, mul_comm]

variable {k m} in
/-- The image of `Θ` in `(ZMod m)[G]` is an eigenvector of `G` for the cyclotomic character:
if `r` represents `ε β`, then `m` divides `(β - r) Θ` in `ℤ[G]`. -/
theorem dvd_sub_intCast_mul_stickelbergerElement {β : ℤ[Gal(k/ℚ)]} {r : ℤ} (hr : r = ε β) :
    (m : ℤ[Gal(k/ℚ)]) ∣ (β - r) * stickelbergerElement k m := by
  have : IsAbelianGalois ℚ k := IsCyclotomicExtension.isAbelianGalois {m} ℚ k
  induction β using MonoidAlgebra.induction_linear generalizing r with
  | zero =>
    rw [map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at hr
    rw [zero_sub, neg_mul, dvd_neg]
    exact dvd_mul_of_dvd_left (Int.cast_dvd_cast _ _ hr) _
  | add β₁ β₂ h₁ h₂ =>
    replace h₁ := h₁ (ZMod.intCast_zmod_cast (ε β₁))
    replace h₂ := h₂ (ZMod.intCast_zmod_cast (ε β₂))
    rw [← dvd_sub_right (dvd_add h₁ h₂), ← add_mul, ← sub_mul, ← add_sub_add_comm, ← sub_add,
      sub_sub_cancel_left, neg_add_eq_sub, ← Int.cast_add, ← Int.cast_sub]
    refine dvd_mul_of_dvd_left (Int.cast_dvd_cast _ _ ?_) _
    simp [← ZMod.intCast_eq_intCast_iff_dvd_sub, hr]
  | single g s =>
    obtain ⟨a, rfl⟩ : ∃ a, g = (galEquivZMod m k).symm a := ⟨(galEquivZMod m k g), by simp⟩
    calc
      _ ∣ s * ((σ[a, 1] - a.val.val) * stickelbergerElement k m)
            + (s * a.val.cast - r.cast : ℤ) * stickelbergerElement k m := ?_
      _ = (σ[a, s] - r) * stickelbergerElement k m := ?_
    · refine dvd_add (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_left (Int.cast_dvd_cast _ _ ?_) _)
      · exact dvd_single_sub_natCast_mul_stickelbergerElement k a
      · simp [← ZMod.intCast_eq_intCast_iff_dvd_sub, hr]
    · simp [← mul_assoc, ← add_mul, mul_sub, MonoidAlgebra.intCast_def]

variable {k} in
/-- `m` divides `β Θ` in `ℤ[G]` if and only if `ε β = 0`. -/
theorem lift_galEquivZMod_eq_zero_iff_dvd (β : ℤ[Gal(k/ℚ)]) :
    ε β = 0 ↔ (m : ℤ[Gal(k/ℚ)]) ∣ β * stickelbergerElement k m := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using dvd_sub_intCast_mul_stickelbergerElement (Int.cast_zero.trans h.symm)
  · obtain rfl | hm : m = 1 ∨ 1 < m := eq_or_lt_of_le' NeZero.one_le
    · exact Subsingleton.eq_zero _
    · have : Fact (1 < m) := ⟨hm⟩
      have h' := dvd_sub h (dvd_sub_intCast_mul_stickelbergerElement (ZMod.intCast_zmod_cast (ε β)))
      rw [sub_mul, sub_sub_self, MonoidAlgebra.natCast_def,
        MonoidAlgebra.single_one_dvd_iff_dvd_coeff] at h'
      specialize h' 1
      rwa [← zsmul_eq_mul, MonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply,
        coeff_stickelbergerElement, map_one, inv_one, Units.val_one, Int.zsmul_eq_mul,
        ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, ZMod.intCast_zmod_cast, ZMod.val_one,
        Int.cast_natCast, Nat.cast_one, mul_one] at h'

/-- The Stickelberger ideal of `k`: the elements `ν` of `ℤ[G]` such that `m ν` is a multiple of
`Θ`. -/
noncomputable def stickelbergerIdeal : Ideal ℤ[Gal(k/ℚ)] :=
  (Ideal.span {stickelbergerElement k m}).colon {(m : ℤ[Gal(k/ℚ)])}

variable {k} in
theorem mem_stickelbergerIdeal (ν : ℤ[Gal(k/ℚ)]) :
    ν ∈ stickelbergerIdeal k m ↔ ∃ β, m * ν = β * stickelbergerElement k m := by
  have : IsAbelianGalois ℚ k := IsCyclotomicExtension.isAbelianGalois {m} ℚ k
  simp [stickelbergerIdeal, Submodule.mem_colon_singleton, Ideal.mem_span_singleton', eq_comm,
    mul_comm]

/-- The smoothed Stickelberger element `Θ_c = ∑_a ⌊c ⟨a⟩ / m⌋ σ_a⁻¹` of `ℤ[G]`, for `c : ℤ`.

If `c` is a unit `a` mod `m`, then `m Θ_c = (c - σ_a) Θ` : `Θ_c` is the element `(c - σ_a) θ`
of Washington, with `θ = Θ / m`, but it has integral coefficients. So it lies in the Stickelberger
ideal and annihilates the class group of `k`. Its coefficients are explicit, which is what
Herbrand's theorem uses: with `m = p`, they give the Voronoi congruences. -/
noncomputable def stickelbergerElementSmooth (c : ℤ) : ℤ[Gal(k/ℚ)] :=
  ∑ a : (ZMod m)ˣ, σ[a⁻¹, c * a.val.val / m]

theorem stickelbergerElementSmooth_def (c : ℤ) :
    stickelbergerElementSmooth k m c = ∑ a : (ZMod m)ˣ, σ[a⁻¹, c * a.val.val / m] := rfl

variable {m} in
theorem natCast_mul_stickelbergerElementSmooth {c : ℤ} {a : (ZMod m)ˣ} (ha : a = (c : ZMod m)) :
    m * stickelbergerElementSmooth k m c = (c - σ[a, 1]) * stickelbergerElement k m := by
  simp_rw [sub_mul, single_mul_stickelbergerElement, one_smul, stickelbergerElement_def,
    stickelbergerElementSmooth_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← Equiv.sum_comp (Equiv.inv _)]
  simp only [Equiv.inv_apply, inv_inv, MonoidAlgebra.natCast_def, MonoidAlgebra.intCast_def,
    MonoidAlgebra.single_mul_single, one_mul, ← MonoidAlgebra.single_sub, Units.val_mul, ha]
  refine Finset.sum_eq_zero fun b _ ↦ MonoidAlgebra.single_eq_zero.mpr ?_
  rw [show (c : ZMod m) * (b⁻¹ : (ZMod m)ˣ) = ((c * ((b⁻¹ : (ZMod m)ˣ) : ZMod m).val : ℤ) : ZMod m)
    by simp, ZMod.val_intCast, Int.emod_def, Int.cast_id]
  ring

variable {m} in
theorem stickelbergerElementSmooth_mem_stickelbergerIdeal {c : ℤ} (hc : IsCoprime c m) :
    stickelbergerElementSmooth k m c ∈ stickelbergerIdeal k m := by
  obtain ⟨a, ha⟩ := (ZMod.isUnit_intCast_iff_isCoprime c m).mpr hc.symm
  exact (mem_stickelbergerIdeal _ _).mpr ⟨c - σ[a, 1],
    natCast_mul_stickelbergerElementSmooth _ ha⟩

end GroupRing

section GaussSums

open Ideal

variable {p : ℕ} [Fact p.Prime] (n m d : ℕ) [NeZero n] [NeZero m]

variable {F K L : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Field L]
  [NumberField L] [Algebra F L] [Algebra K L] [IsCyclotomicExtension {n} ℚ K]
  {k : Type*} [Field k] [NumberField k] [IsCyclotomicExtension {m} ℚ k]

variable (P : Ideal (𝓞 K)) [P.HasTeichmullerLift n] [NeZero p] [NeZero P] [CharP (𝓞 K ⧸ P) p]
  [P.IsMaximal] [P.LiesOver (span {(p : ℤ)})]

variable {ζ : 𝓞 F} (hζ : IsPrimitiveRoot ζ p)

local notation3 "ε" => MonoidAlgebra.lift ℤ (ZMod m) Gal(k/ℚ)
  ((Units.coeHom (ZMod m)).comp (galEquivZMod m k).toMonoidHom)

local notation3 "σ[" a ", " r "]" => MonoidAlgebra.single ((galEquivZMod m k).symm a) (r : ℤ)

variable (L) in
/-- The product of Gauss sums `γ(β) = ∏_b g_{d ⟨b⟩} ^ r_b` for `β = ∑ r_b σ_b`. -/
noncomputable def prodGaussSum (β : ℤ[Gal(k/ℚ)]) : L :=
  ∏ b : (ZMod m)ˣ,
    (Stickelberger.gaussSum n L P hζ (d * b.val.val) : L) ^ β.coeff ((galEquivZMod m k).symm b)

omit [Fact (Nat.Prime p)] [NeZero n] [NumberField F] [NumberField L]
  [IsCyclotomicExtension {n} ℚ K] [P.IsMaximal] [P.LiesOver (span {(p : ℤ)})] in
@[simp]
theorem prodGaussSum_zero :
    prodGaussSum n m d L P hζ (0 : ℤ[Gal(k/ℚ)]) = 1 := by
  simp [prodGaussSum]

theorem prodGaussSum_add (β₁ β₂ : ℤ[Gal(k/ℚ)]) :
    prodGaussSum n m d L P hζ (β₁ + β₂) =
      prodGaussSum n m d L P hζ β₁ * prodGaussSum n m d L P hζ β₂ := by
  rw [prodGaussSum, prodGaussSum, prodGaussSum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [MonoidAlgebra.coeff_add, add_apply, zpow_add₀]
  exact RingOfIntegers.coe_ne_zero_iff.mpr (gaussSum_ne_zero _)

omit [Fact (Nat.Prime p)] [NeZero n] [NumberField F] [NumberField L] [IsCyclotomicExtension {n} ℚ K]
  [P.IsMaximal] [P.LiesOver (span {(p : ℤ)})] in
theorem prodGaussSum_single (b : (ZMod m)ˣ) (r : ℤ) :
    prodGaussSum n m d L P hζ σ[b, r] =
      (Stickelberger.gaussSum n L P hζ (d * b.val.val) : L) ^ r := by
  rw [prodGaussSum, MonoidAlgebra.coeff_single, Finset.prod_eq_single b _ (by simp),
    Finsupp.single_eq_same]
  exact fun a _ hab ↦ by rw [Finsupp.single_eq_of_ne (by simp [hab]), zpow_zero]

variable [Fact (n.Coprime p)] [IsCyclotomicExtension {p * n} ℚ L]
  [IsCyclotomicExtension {p} ℚ F] [Algebra k L]

omit [Fact (Nat.Prime p)] [P.IsMaximal] [P.LiesOver (span {(p : ℤ)})] in
variable {n m d} in
theorem prodGaussSum_galF_single [Normal ℚ k] (hmd : n = m * d) (σ : Gal(L/F)) {a : (ZMod m)ˣ}
    (hσ : galEquivZMod m k ((σ.restrictScalars ℚ).restrictNormal k) = a) (b : (ZMod m)ˣ) (r : ℤ) :
    σ (prodGaussSum n m d L P hζ σ[b, r]) = prodGaussSum n m d L P hζ σ[a * b, r] := by
  have : IsGalois ℚ k := isGalois {m} ℚ k
  rw [prodGaussSum_single, map_zpow₀, ← AlgEquiv.smul_def, ← RingOfIntegers.coe_smul',
    smul_gaussSum_eq_mul_galToZModUnits, prodGaussSum_single, mul_assoc]
  congr 2
  refine gaussSum_mul_congr hmd ?_
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_val, mul_comm, ← hσ,
    galEquivZMod_restrictNormal_eq_unitsMap_galToZModUnits p ⟨d, hmd⟩, ZMod.unitsMap_val]

variable {n m d} in
theorem prodGaussSum_galF [Normal ℚ k] (hmd : n = m * d) (σ : Gal(L/F)) {a : (ZMod m)ˣ}
    (hσ : galEquivZMod m k ((σ.restrictScalars ℚ).restrictNormal k) = a) (β : ℤ[Gal(k/ℚ)]) :
    σ (prodGaussSum n m d L P hζ β) = prodGaussSum n m d L P hζ (σ[a, 1] * β) := by
  have : IsGalois ℚ k := isGalois {m} ℚ k
  induction β using MonoidAlgebra.induction_linear with
  | zero => simp
  | add α₁ α₂ h₁ h₂ => rw [prodGaussSum_add, mul_add, prodGaussSum_add, map_mul, h₁, h₂]
  | single g r =>
    obtain ⟨b, rfl⟩ : ∃ b, g = (galEquivZMod m k).symm b := ⟨(galEquivZMod m k g), by simp⟩
    rw [prodGaussSum_galF_single P _ hmd _ hσ, MonoidAlgebra.single_mul_single, map_mul, one_mul]

omit [Fact (n.Coprime p)] [IsCyclotomicExtension {p * n} ℚ L] [IsCyclotomicExtension {p} ℚ F]
  [Algebra k L] [Fact (Nat.Prime p)] [NumberField F] [P.IsMaximal] [P.LiesOver (span {(p : ℤ)})] in
variable {n m d} in
theorem apply_prodGaussSum_eq_self_of_apply_eq (hmd : n = m * d) {η : L}
    (hη : IsPrimitiveRoot η (m * p)) (τ : Gal(L/ℚ)) (hτ : τ η = η) (β : ℤ[Gal(k/ℚ)]) :
    τ (prodGaussSum n m d L P hζ β) = prodGaussSum n m d L P hζ β := by
  have h {i : (ZMod m)ˣ} : τ • Stickelberger.gaussSum n L P hζ ↑(d * i.val.val) =
      Stickelberger.gaussSum n L P hζ ↑(d * i.val.val) :=
    smul_gaussSum_eq_self_of_apply_eq P hζ ⟨d, hmd⟩ (by simp [← mul_assoc, hmd]) hη τ hτ
  rw [prodGaussSum, map_prod]
  simp_rw [map_zpow₀, ← AlgEquiv.smul_def, ← RingOfIntegers.coe_smul', ← Nat.cast_mul, h]

omit [Fact (n.Coprime p)] [IsCyclotomicExtension {p * n} ℚ L] [IsCyclotomicExtension {p} ℚ F]
  [Algebra k L] in
variable {n m d} in
theorem prodGaussSum_galK' (τ : Gal(L/K)) (e : (ZMod p)ˣ)
    (hτ : τ • algebraMap (𝓞 F) (𝓞 L) ζ = algebraMap (𝓞 F) (𝓞 L) ζ ^ e.val.val)
    (β : ℤ[Gal(k/ℚ)]) :
    τ (prodGaussSum n m d L P hζ β) =
      algebraMap (𝓞 K) L (MulChar.teichmuller P n (e.map (ZMod.castHom dvd_rfl (𝓞 K ⧸ P))).val) ^
        ((d : ℤ) * ∑ b : (ZMod m)ˣ, β.coeff ((galEquivZMod m k).symm b) * b.val.val) *
          prodGaussSum n m d L P hζ β := by
  classical
  induction β using MonoidAlgebra.induction_linear with
  | zero => simp
  | add α₁ α₂ hα₁ hα₂ =>
    have he : (algebraMap (𝓞 K) L) ((MulChar.teichmuller P n) e.val.cast) ≠ 0 :=
      (FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr <|
        MulChar.apply_ne_zero_iff.mpr <| e.isUnit.map (ZMod.castHom dvd_rfl _)
    rw [prodGaussSum_add, map_mul, hα₁, hα₂, mul_mul_mul_comm]
    simp_rw [Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply, ZMod.natCast_val,
      MonoidAlgebra.coeff_add, add_apply, add_mul, Finset.sum_add_distrib, mul_add, zpow_add₀ he]
  | single g r =>
    obtain ⟨b, rfl⟩ : ∃ b, g = (galEquivZMod m k).symm b := ⟨(galEquivZMod m k g), by simp⟩
    rw [prodGaussSum_single, map_zpow₀, ← AlgEquiv.smul_def, ← RingOfIntegers.coe_smul',
      smul_gaussSum_eq_mul_gaussSum hτ, zpow_neg, MulChar.ringHomComp_inv, inv_inv,
      MulChar.ringHomComp_apply, RingOfIntegers.coe_eq_algebraMap, map_mul,
      ← IsScalarTower.algebraMap_apply, ← MulChar.ringHomComp_apply, ← MulChar.ringHomComp_zpow,
      MulChar.zpow_apply_coe', MulChar.ringHomComp_apply, mul_zpow, ← zpow_mul, mul_assoc,
      mul_comm _ r]
    simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_mul, zero_mul,
      EmbeddingLike.apply_eq_iff_eq, Fintype.sum_ite_eq']

omit [Fact (n.Coprime p)] [IsCyclotomicExtension {p * n} ℚ L] [IsCyclotomicExtension {p} ℚ F]
  [Algebra k L] in
variable {n m d} in
theorem prodGaussSum_galK (hmd : n = m * d) (τ : Gal(L/K)) (e : (ZMod p)ˣ)
    (hτ : τ • algebraMap (𝓞 F) (𝓞 L) ζ = algebraMap (𝓞 F) (𝓞 L) ζ ^ e.val.val)
    (β : ℤ[Gal(k/ℚ)]) :
    τ (prodGaussSum n m d L P hζ β) =
      algebraMap (𝓞 K) L (MulChar.teichmuller P n (e.map (ZMod.castHom dvd_rfl (𝓞 K ⧸ P))).val) ^
        (d * (ε β).val) * prodGaussSum n m d L P hζ β := by
  rw [prodGaussSum_galK' P _ _ e hτ, ← zpow_natCast, lift_galEquivZMod_apply,
    ← MulChar.ringHomComp_apply, ← MulChar.zpow_apply_coe', ← MulChar.zpow_apply_coe']
  congr 2
  rw [zpow_eq_zpow_iff_modEq, Nat.cast_mul, ← MulChar.ringHomCompHom_apply,
    orderOf_injective _ (MulChar.injective_ringHomComp (FaithfulSMul.algebraMap_injective _ _)),
    MulChar.orderOf_teichmuller, hmd, Nat.cast_mul, mul_comm _ (d : ℤ)]
  exact Int.ModEq.mul_left' <| by simp [← ZMod.intCast_eq_intCast_iff]

omit [Fact (n.Coprime p)] [IsCyclotomicExtension {p * n} ℚ L] [IsCyclotomicExtension {p} ℚ F]
  [Algebra k L] in
variable {n m d} in
theorem prodGaussSum_galK_of_eq_zero (hmd : n = m * d) (τ : Gal(L/K)) {β : ℤ[Gal(k/ℚ)]}
    (hβ : ε β = 0) :
    τ (prodGaussSum n m d L P hζ β) = prodGaussSum n m d L P hζ β := by
  obtain ⟨e, hτ⟩ : ∃ e : (ZMod p)ˣ,
      τ • algebraMap (𝓞 F) (𝓞 L) ζ = algebraMap (𝓞 F) (𝓞 L) ζ ^ e.val.val := by
    have hζ' : IsPrimitiveRoot (algebraMap (𝓞 F) L ζ) p :=
      hζ.map_of_injective (FaithfulSMul.algebraMap_injective _ _)
    exact ⟨hζ'.autToPow K τ, RingOfIntegers.coe_injective (hζ'.autToPow_spec K τ).symm⟩
  rw [prodGaussSum_galK P hζ hmd τ e hτ, hβ]
  simp

variable {n m d} in
theorem prodGaussSum_mem (hmd : n = m * d) {β : ℤ[Gal(k/ℚ)]} (hβ : ε β = 0) :
    prodGaussSum n m d L P hζ β ∈ (algebraMap k L).range := by
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {p * n} ℚ L
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L

  have : IsCyclotomicExtension {(m * p).gcd n} ℚ k := sorry
  let E : IntermediateField ℚ L := sorry
  have : IsCyclotomicExtension {m * p} ℚ E := sorry
  let : Algebra k E := sorry
  let : Algebra F E := sorry
  have : IsScalarTower k E L := sorry
  have : IsScalarTower F E L := sorry
  apply IsCyclotomicExtension.Rat.mem_range_algebraMap_of_forall_eq (m * p) n
    (K₁ := E) (K₂ := K) ?_ ?_
  · intro τ
    sorry -- to be redone with `apply_prodGaussSum_eq_self_of_apply_eq`
  · intro τ
    exact prodGaussSum_galK_of_eq_zero P hζ hmd τ hβ

#exit

  -- `E = F' ⊔ k'`, cyclotomic of level `m * p`, where `F'` and `k'` are the images of `F`, `k`
  let F' := (IsScalarTower.toAlgHom ℚ F L).fieldRange
  have : IsCyclotomicExtension {p} ℚ F' := .equiv _ ℚ F (AlgHom.equivFieldRange _)
  let k' := (IsScalarTower.toAlgHom ℚ k L).fieldRange
  have : IsCyclotomicExtension {m} ℚ k' := .equiv _ ℚ k (AlgHom.equivFieldRange _)
  let E := F' ⊔ k'
  have : IsCyclotomicExtension {m * p} ℚ E := by
    rw [mul_comm, ← hpm.lcm_eq_mul]
    exact IntermediateField.isCyclotomicExtension_lcm_sup ℚ L p m F' k'
  let : Algebra F E :=
    ((algebraMap F L).codRestrict E fun y ↦ le_sup_left (b := k') ⟨y, rfl⟩).toAlgebra
  have : IsScalarTower F E L := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra k E :=
    ((algebraMap k L).codRestrict E fun y ↦ le_sup_right (a := F') ⟨y, rfl⟩).toAlgebra
  have : IsScalarTower k E L := .of_algebraMap_eq fun _ ↦ rfl
  have : IsCyclotomicExtension {n.gcd (m * p)} ℚ k := by
    rwa [Nat.Coprime.gcd_mul _ hpm.symm, Nat.gcd_eq_right (Dvd.intro d hmd.symm),
      (Fact.out : n.Coprime p), mul_one]
  refine IsCyclotomicExtension.Rat.mem_range_algebraMap_of_forall_eq n (m * p) (K₁ := K) (K₂ := E)
    (fun τ ↦ ?_) fun τ ↦ prodGaussSum_galE P hζ hmd τ β
  obtain ⟨e, he⟩ : ∃ e : (ZMod p)ˣ,
      τ • algebraMap (𝓞 F) (𝓞 L) ζ = algebraMap (𝓞 F) (𝓞 L) ζ ^ e.val.val := by
    have hζ' : IsPrimitiveRoot (algebraMap (𝓞 F) L ζ) p :=
      hζ.map_of_injective (FaithfulSMul.algebraMap_injective _ _)
    exact ⟨hζ'.autToPow K τ, RingOfIntegers.coe_injective (hζ'.autToPow_spec K τ).symm⟩
  rw [prodGaussSum_galK P hζ hmd τ e he, hβ, ZMod.val_zero, mul_zero, pow_zero, one_mul]

end GaussSums

end Stickelberger
