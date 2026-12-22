/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Herbrand.Prereqs.Ideal
public import Herbrand.Prereqs.MonoidAlgebra
public import Herbrand.Prereqs.MulChar
public import Herbrand.Prereqs.MulDistribMulAction
public import Herbrand.Prereqs.Normal
public import Herbrand.Prereqs.Stickelberger
public import Mathlib.Algebra.GroupWithZero.Torsion
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Stickelberger's theorem for the Stickelberger ideal

Let `k = ℚ(ζ_m)` and `G = Gal(k/ℚ)`. Stickelberger's theorem says that the Stickelberger element
`Θ = ∑ ⟨a⟩ σₐ⁻¹ ∈ ℤ[G]` annihilates the class group of `k`. We prove that every `ν ∈ ℤ[G]` such
that `m ν` is a multiple of `Θ` in `ℤ[G]` annihilates the class group of `k`.

This is Chapter 1 of the blueprint.

## Main results

* `Stickelberger.stickelbergerIdeal`: the Stickelberger ideal, the elements `ν` of `ℤ[G]` such
  that `m ν` is a multiple of `Θ`.
* `Stickelberger.stickelbergerElementSmooth_mem_stickelbergerIdeal`: the smoothed Stickelberger
  element `Θ_c` lies in the Stickelberger ideal.
* `Stickelberger.isPrincipal_pow_of_mem_stickelbergerIdeal`: if `ν` lies in the Stickelberger
  ideal and `𝔭` is a maximal ideal of `𝓞 k` above an odd prime not dividing `m`, then the ideal
  `𝔭 ^ ν` is principal.
* `Stickelberger.pow_eq_one_of_mem_stickelbergerIdeal`: the Stickelberger ideal annihilates the
  class group of `k`.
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

variable {k m} in
/-- `m` divides `β Θ` in `ℤ[G]` if and only if `ε β = 0`. -/
theorem lift_galEquivZMod_eq_zero_iff_dvd {β : ℤ[Gal(k/ℚ)]} :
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

variable {k m} in
theorem mem_stickelbergerIdeal {ν : ℤ[Gal(k/ℚ)]} :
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
  exact mem_stickelbergerIdeal.mpr ⟨c - σ[a, 1],
    natCast_mul_stickelbergerElementSmooth _ ha⟩

end GroupRing

section GaussSums

open Ideal

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n m d : ℕ} [NeZero n] [NeZero m]

variable {F K L : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Field L]
  [NumberField L] [Algebra F L] [Algebra K L] [IsCyclotomicExtension {n} ℚ K]
  {k : Type*} [Field k] [NumberField k] [IsCyclotomicExtension {m} ℚ k]

variable {P : Ideal (𝓞 K)} [NeZero P] [P.IsMaximal] [P.LiesOver (span {(p : ℤ)})]
  [CharP (𝓞 K ⧸ P) p] [P.HasTeichmullerLift n]

variable {ζ : 𝓞 F} {hζ : IsPrimitiveRoot ζ p}

local notation3 "ε" => MonoidAlgebra.lift ℤ (ZMod m) Gal(k/ℚ)
  ((Units.coeHom (ZMod m)).comp (galEquivZMod m k).toMonoidHom)

local notation3 "σ[" a ", " r "]" => MonoidAlgebra.single ((galEquivZMod m k).symm a) (r : ℤ)

variable (n m d L P hζ) in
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

theorem prodGaussSum_nsmul (r : ℕ) (β : ℤ[Gal(k/ℚ)]) :
    prodGaussSum n m d L P hζ (r • β) = prodGaussSum n m d L P hζ β ^ r := by
  induction r with
  | zero => simp
  | succ r hr =>
    rw [add_nsmul, one_smul, prodGaussSum_add, hr, pow_succ]

omit [Fact (Nat.Prime p)] [NeZero n] [NumberField F] [NumberField L] [IsCyclotomicExtension {n} ℚ K]
  [P.IsMaximal] [P.LiesOver (span {(p : ℤ)})] in
theorem prodGaussSum_single (b : (ZMod m)ˣ) (r : ℤ) :
    prodGaussSum n m d L P hζ σ[b, r] =
      (Stickelberger.gaussSum n L P hζ (d * b.val.val) : L) ^ r := by
  rw [prodGaussSum, MonoidAlgebra.coeff_single, Finset.prod_eq_single b _ (by simp),
    Finsupp.single_eq_same]
  exact fun a _ hab ↦ by rw [Finsupp.single_eq_of_ne (by simp [hab]), zpow_zero]

omit [Fact (Nat.Prime p)] [NumberField F] [P.IsMaximal] [P.LiesOver (span {(p : ℤ)})] in
theorem apply_prodGaussSum_eq_self_of_apply_eq (hmd : n = m * d) {η : L}
    (hη : IsPrimitiveRoot η (p * m)) {τ : Gal(L/ℚ)} (hτ : τ η = η) (β : ℤ[Gal(k/ℚ)]) :
    τ (prodGaussSum n m d L P hζ β) = prodGaussSum n m d L P hζ β := by
  have h {i : (ZMod m)ˣ} : τ • Stickelberger.gaussSum n L P hζ ↑(d * i.val.val) =
      Stickelberger.gaussSum n L P hζ ↑(d * i.val.val) :=
    smul_gaussSum_eq_self_of_apply_eq P hζ ⟨d, hmd⟩ (by simp [← mul_assoc, hmd]) hη τ hτ
  rw [prodGaussSum, map_prod]
  simp_rw [map_zpow₀, ← AlgEquiv.smul_def, ← RingOfIntegers.coe_smul', ← Nat.cast_mul, h]

theorem prodGaussSum_galK' {τ : Gal(L/K)} {e : (ZMod p)ˣ}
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

theorem prodGaussSum_galK (hmd : n = m * d) {τ : Gal(L/K)} {e : (ZMod p)ˣ}
    (hτ : τ • algebraMap (𝓞 F) (𝓞 L) ζ = algebraMap (𝓞 F) (𝓞 L) ζ ^ e.val.val)
    (β : ℤ[Gal(k/ℚ)]) :
    τ (prodGaussSum n m d L P hζ β) =
      algebraMap (𝓞 K) L (MulChar.teichmuller P n (e.map (ZMod.castHom dvd_rfl (𝓞 K ⧸ P))).val) ^
        (d * (ε β).val) * prodGaussSum n m d L P hζ β := by
  rw [prodGaussSum_galK' hτ, ← zpow_natCast, lift_galEquivZMod_apply,
    ← MulChar.ringHomComp_apply, ← MulChar.zpow_apply_coe', ← MulChar.zpow_apply_coe']
  congr 2
  rw [zpow_eq_zpow_iff_modEq, Nat.cast_mul, ← MulChar.ringHomCompHom_apply,
    orderOf_injective _ (MulChar.injective_ringHomComp (FaithfulSMul.algebraMap_injective _ _)),
    MulChar.orderOf_teichmuller, hmd, Nat.cast_mul, mul_comm _ (d : ℤ)]
  exact Int.ModEq.mul_left' <| by simp [← ZMod.intCast_eq_intCast_iff]

theorem prodGaussSum_galK_of_eq_zero (hmd : n = m * d) (τ : Gal(L/K)) {β : ℤ[Gal(k/ℚ)]}
    (hβ : ε β = 0) :
    τ (prodGaussSum n m d L P hζ β) = prodGaussSum n m d L P hζ β := by
  obtain ⟨e, hτ⟩ : ∃ e : (ZMod p)ˣ,
      τ • algebraMap (𝓞 F) (𝓞 L) ζ = algebraMap (𝓞 F) (𝓞 L) ζ ^ e.val.val := by
    have hζ' : IsPrimitiveRoot (algebraMap (𝓞 F) L ζ) p :=
      hζ.map_of_injective (FaithfulSMul.algebraMap_injective _ _)
    exact ⟨hζ'.autToPow K τ, RingOfIntegers.coe_injective (hζ'.autToPow_spec K τ).symm⟩
  rw [prodGaussSum_galK hmd hτ, hβ]
  simp

section

variable [hp' : Fact (n.Coprime p)] [IsCyclotomicExtension {p * n} ℚ L] [Algebra k L]

section

variable [IsCyclotomicExtension {p} ℚ F]

omit [Fact (Nat.Prime p)] [P.IsMaximal] [P.LiesOver (span {(p : ℤ)})] in
theorem prodGaussSum_galF_single [Normal ℚ k] (hmd : n = m * d) {σ : Gal(L/F)} {a : (ZMod m)ˣ}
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

theorem prodGaussSum_galF [Normal ℚ k] (hmd : n = m * d) {σ : Gal(L/F)} {a : (ZMod m)ˣ}
    (hσ : galEquivZMod m k ((σ.restrictScalars ℚ).restrictNormal k) = a) (β : ℤ[Gal(k/ℚ)]) :
    σ (prodGaussSum n m d L P hζ β) = prodGaussSum n m d L P hζ (σ[a, 1] * β) := by
  have : IsGalois ℚ k := isGalois {m} ℚ k
  induction β using MonoidAlgebra.induction_linear with
  | zero => simp
  | add α₁ α₂ h₁ h₂ => rw [prodGaussSum_add, mul_add, prodGaussSum_add, map_mul, h₁, h₂]
  | single g r =>
    obtain ⟨b, rfl⟩ : ∃ b, g = (galEquivZMod m k).symm b := ⟨(galEquivZMod m k g), by simp⟩
    rw [prodGaussSum_galF_single hmd hσ, MonoidAlgebra.single_mul_single, map_mul, one_mul]

omit [Fact (Nat.Prime p)] in
include p in
variable (p F L k) in
theorem exists_galEquivZMod_restrictNormal_eq [Normal ℚ k] (hmn : m ∣ n) (a : (ZMod m)ˣ) :
    ∃ σ : Gal(L/F), galEquivZMod m k ((σ.restrictScalars ℚ).restrictNormal k) = a := by
  have : IsGalois ℚ k := isGalois {m} ℚ k
  obtain ⟨b, rfl⟩ := ZMod.unitsMap_surjective hmn a
  refine ⟨(galToZModUnits p n F L).symm b, ?_⟩
  simp [galEquivZMod_restrictNormal_eq_unitsMap_galToZModUnits p hmn]

end

variable (L P hζ)

open IntermediateField in
theorem prodGaussSum_mem (hmd : n = m * d) {β : ℤ[Gal(k/ℚ)]} (hβ : ε β = 0) :
    prodGaussSum n m d L P hζ β ∈ (algebraMap k L).range := by
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {p * n} ℚ L
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  have : IsCyclotomicExtension {(p * m).gcd n} ℚ k := by
    rwa [hp'.out.symm.gcd_mul_left_cancel, hmd, Nat.gcd_mul_right_right]
  let η := (zeta (p * n) ℚ L) ^ d
  have hη : IsPrimitiveRoot η (p * m) :=
    (zeta_spec (p * n) ℚ L).pow (NeZero.pos _) (by rw [hmd, ← mul_rotate'])
  let E : IntermediateField ℚ L := ℚ⟮η⟯
  have : IsCyclotomicExtension {p * m} ℚ E := hη.intermediateField_adjoin_isCyclotomicExtension ℚ
  refine IsCyclotomicExtension.Rat.mem_range_algebraMap_of_forall_eq (p * m) n
    (K₁ := E) (fun τ ↦ ?_) (fun τ ↦ prodGaussSum_galK_of_eq_zero hmd τ hβ)
  rw [← AlgEquiv.restrictScalars_apply ℚ]
  apply apply_prodGaussSum_eq_self_of_apply_eq hmd hη
  simpa using τ.commutes ⟨_, mem_adjoin_simple_self ℚ _⟩

theorem exists_algebraMap_eq_prodGaussSum_pow (hmd : n = m * d) (β : ℤ[Gal(k/ℚ)]) :
    ∃ y : k, algebraMap k L y = prodGaussSum n m d L P hζ β ^ m := by
  rw [← prodGaussSum_nsmul]
  exact prodGaussSum_mem _ _ _ hmd (by simp)

end

end GaussSums

section PrimePow

open Ideal FractionalIdeal

open scoped nonZeroDivisors Pointwise

variable {p : ℕ} [Fact p.Prime] [Fact (Odd p)] [NeZero p] {f : ℕ} [NeZero f] {m d : ℕ} [NeZero m]
  [NeZero (p ^ f - 1)] [Fact ((p ^ f - 1).Coprime p)]

variable {F K L : Type*} [Field F] [NumberField F] [IsCyclotomicExtension {p} ℚ F] [Field K]
  [NumberField K] [IsCyclotomicExtension {p ^ f - 1} ℚ K] [Field L] [NumberField L]
  [IsCyclotomicExtension {p * (p ^ f - 1)} ℚ L] [Algebra F L] [Algebra K L]
  {k : Type*} [Field k] [NumberField k] [IsCyclotomicExtension {m} ℚ k] [Algebra k L]

variable {P : Ideal (𝓞 K)} [NeZero P] [P.IsMaximal] [P.LiesOver (span {(p : ℤ)})]
  [CharP (𝓞 K ⧸ P) p] [P.HasTeichmullerLift (p ^ f - 1)] (𝔭 : Ideal (𝓞 k)) [𝔭.IsMaximal]
  [𝔭.LiesOver (span {(p : ℤ)})] (𝓟 : Ideal (𝓞 L)) [𝓟.IsMaximal] [𝓟.LiesOver P] [𝓟.LiesOver 𝔭]

variable {ζ : 𝓞 F} {hζ : IsPrimitiveRoot ζ p}

local notation3 "ε" => MonoidAlgebra.lift ℤ (ZMod m) Gal(k/ℚ)
  ((Units.coeHom (ZMod m)).comp (galEquivZMod m k).toMonoidHom)

local notation3 "σ[" a ", " r "]" => MonoidAlgebra.single ((galEquivZMod m k).symm a) (r : ℤ)

omit [Fact (Nat.Prime p)] [Fact (Odd p)] [NeZero f] [P.IsMaximal] [P.LiesOver (span {(p : ℤ)})] in
theorem algebraMap_galEquivZMod_symm_apply (hmd : p ^ f - 1 = m * d) {Γ : 𝓞 k}
    (hΓ : Stickelberger.gaussSum (p ^ f - 1) L P hζ d ^ m = algebraMap (𝓞 k) (𝓞 L) Γ)
    (b : (ZMod m)ˣ) :
    algebraMap k L ((galEquivZMod m k).symm b Γ) =
      (Stickelberger.gaussSum (p ^ f - 1) L P hζ (d * b.val.val) : L) ^ m := by
  have : IsGalois ℚ k := isGalois {m} ℚ k
  obtain ⟨σ, rfl⟩ := exists_galEquivZMod_restrictNormal_eq p F L k ⟨d, hmd⟩ b
  rw [MulEquiv.symm_apply_apply, AlgEquiv.restrictNormal_commutes, AlgEquiv.coe_restrictScalars,
    ZMod.natCast_val, RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 L), ← hΓ, map_pow, map_pow, ← AlgEquiv.smul_def,
    ← RingOfIntegers.coe_smul', smul_gaussSum_eq_mul_galToZModUnits]
  refine congr_arg (fun (x : 𝓞 L) ↦ (x : L) ^ m) <| gaussSum_mul_congr hmd ?_
  rw [galEquivZMod_restrictNormal_eq_unitsMap_galToZModUnits p ⟨d, hmd⟩, ZMod.unitsMap_val,
    ZMod.intCast_zmod_cast, ZMod.cast_eq_val, Int.cast_natCast]

include 𝓟 in
omit [NeZero (p ^ f - 1)] [Fact ((p ^ f - 1).Coprime p)] in
theorem spanSingleton_apply_eq_prod (hmf : orderOf (p : ZMod m) = f)
    (hmd : p ^ f - 1 = m * d) {Γ : 𝓞 k}
    (hΓ : Stickelberger.gaussSum (p ^ f - 1) L P hζ d ^ m = algebraMap (𝓞 k) (𝓞 L) Γ)
    (g : Gal(k/ℚ)) :
    spanSingleton (𝓞 k)⁰ (g Γ : k) =
      ∏ a : (ZMod m)ˣ, ((g * ((galEquivZMod m k).symm a)⁻¹) •
        (𝔭 : FractionalIdeal (𝓞 k)⁰ k)) ^ a.val.val := by
  rw [← AlgEquiv.smul_def, ← spanSingleton_smul, ← coeIdeal_span_singleton Γ,
    span_singleton_eq_prod_of_gaussSum_pow_eq 𝓟 𝔭 hmf hmd hΓ, ← coeIdealHom_apply, map_prod,
    Finset.smul_prod']
  simp_rw [map_pow, smul_pow', coeIdealHom_apply, coeIdeal_smul, mul_smul]

variable (L P hζ)

include 𝓟 in
theorem spanSingleton_eq_pow_mul_stickelbergerElement (hmf : orderOf (p : ZMod m) = f)
    (hmd : p ^ f - 1 = m * d) (β : ℤ[Gal(k/ℚ)]) :
    ∃ y, algebraMap k L y = prodGaussSum (p ^ f - 1) m d L P hζ β ^ m ∧
      spanSingleton (𝓞 k)⁰ y =
        ∏ g, (g • (𝔭 : FractionalIdeal (𝓞 k)⁰ k)) ^ (β * stickelbergerElement k m).coeff g := by
  have h𝔭 (g : Gal(k/ℚ)) : g • (𝔭 : FractionalIdeal (𝓞 k)⁰ k) ≠ 0 := by
    simp [← coeIdeal_smul, IsMaximal.ne_bot_of_isIntegral_int]
  induction β using MonoidAlgebra.induction_linear with
  | zero => exact ⟨1, by simp⟩
  | add α₁ α₂ h₁ h₂ =>
    obtain ⟨y₁, hy₁, hy₁'⟩ := h₁
    obtain ⟨y₂, hy₂, hy₂'⟩ := h₂
    refine ⟨y₁ * y₂, ?_, ?_⟩
    · rw [map_mul, hy₁, hy₂, prodGaussSum_add, mul_pow]
    · rw [add_mul, MonoidAlgebra.coeff_add, map_mul, hy₁', hy₂', ← Finset.prod_mul_distrib]
      simp_rw [add_apply, zpow_add₀ (h𝔭 _)]
  | single g r =>
    obtain ⟨b, rfl⟩ : ∃ b, g = (galEquivZMod m k).symm b := ⟨(galEquivZMod m k g), by simp⟩
    obtain ⟨y, hy⟩ := exists_gaussSum_pow_eq_algebraMap L P hζ k hmd
    refine ⟨(galEquivZMod m k).symm b (y : k) ^ r, ?_, ?_⟩
    · rw [map_zpow₀, algebraMap_galEquivZMod_symm_apply hmd hy, prodGaussSum_single,
        RingOfIntegers.coe_eq_algebraMap, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
        mul_comm r]
    · rw [map_zpow₀, spanSingleton_apply_eq_prod 𝔭 𝓟 hmf hmd hy, ← Finset.prod_zpow]
      refine Fintype.prod_equiv (((galEquivZMod m k).symm.toEquiv.trans (Equiv.inv _)).trans
        (Equiv.mulLeft ((galEquivZMod m k).symm b))) _ _ fun a ↦ ?_
      simp [MonoidAlgebra.coeff_single_mul_apply, ← zpow_natCast, ← zpow_mul, mul_comm]

include 𝓟 in
theorem spanSingleton_eq_pow_of_mul_eq (hmf : orderOf (p : ZMod m) = f)
    (hmd : p ^ f - 1 = m * d) {ν β : ℤ[Gal(k/ℚ)]} (hν : β * stickelbergerElement k m = m * ν) :
    ∃ x : k, algebraMap k L x = prodGaussSum (p ^ f - 1) m d L P hζ β ∧
      spanSingleton (𝓞 k)⁰ x = ∏ g, (g • (𝔭 : FractionalIdeal (𝓞 k)⁰ k)) ^ ν.coeff g := by
  obtain ⟨y, hy, hy'⟩ := spanSingleton_eq_pow_mul_stickelbergerElement L P 𝔭 𝓟 hζ hmf hmd β
  obtain ⟨x, hx⟩ := prodGaussSum_mem L P hζ hmd (lift_galEquivZMod_eq_zero_iff_dvd.mpr ⟨_, hν⟩)
  refine ⟨x, hx, ?_⟩
  have : x ^ m = y := by
    apply FaithfulSMul.algebraMap_injective k L
    rw [map_pow, hx, hy]
  rw [← pow_left_inj (NeZero.ne m), ← map_pow, this, hy', hν, ← nsmul_eq_mul, ← Finset.prod_pow]
  simp_rw [MonoidAlgebra.coeff_smul_apply, nsmul_eq_mul, zpow_mul', zpow_natCast]

end PrimePow

section Principal

open Ideal FractionalIdeal IntermediateField

open scoped nonZeroDivisors

variable {p : ℕ} [hp : Fact p.Prime] [Fact (Odd p)]

local notation3 "𝒑" => span {(p : ℤ)}

variable {m : ℕ} [NeZero m] {k : Type*} [Field k] [NumberField k] [IsCyclotomicExtension {m} ℚ k]
  (𝔭 : Ideal (𝓞 k)) [𝔭.IsMaximal] [𝔭.LiesOver (span {(p : ℤ)})]

theorem isPrincipal_pow_of_mem_stickelbergerIdeal_of_orderOf_eq {f d : ℕ} [NeZero f] (L : Type*)
    [Field L] [NumberField L] [IsCyclotomicExtension {p * (p ^ f - 1)} ℚ L] [Algebra k L]
    (hmf : orderOf (p : ZMod m) = f) (hmd : p ^ f - 1 = m * d) {ν : ℤ[Gal(k/ℚ)]}
    (hν : ν ∈ stickelbergerIdeal k m) :
    (↑(∏ g, (g • (𝔭 : FractionalIdeal (𝓞 k)⁰ k)) ^ ν.coeff g) : Submodule (𝓞 k) k).IsPrincipal := by
  have : NeZero (p ^ f - 1) :=
    ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (NeZero.ne f) hp.out.one_lt)⟩
  have : Fact ((p ^ f - 1).Coprime p) := ⟨by
    rw [← Nat.coprime_pow_right_iff (NeZero.pos f), Nat.coprime_self_sub_left NeZero.one_le]
    exact Nat.gcd_one_left _⟩
  have := isAbelianGalois {p * (p ^ f - 1)} ℚ L
  let ξ := IsCyclotomicExtension.zeta (p * (p ^ f - 1)) ℚ L
  have hξ := IsCyclotomicExtension.zeta_spec (p * (p ^ f - 1)) ℚ L
  let ζ := ξ ^ (p ^ f - 1)
  have hζ : IsPrimitiveRoot ζ p := hξ.pow (NeZero.pos _) (by rw [mul_comm])
  let F := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {p} ℚ F := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let η := ξ ^ p
  have hη : IsPrimitiveRoot η (p ^ f - 1) := hξ.pow (NeZero.pos _) rfl
  let K := ℚ⟮η⟯
  have : IsCyclotomicExtension {p ^ f - 1} ℚ K :=
    hη.intermediateField_adjoin_isCyclotomicExtension ℚ
  obtain ⟨𝓟, h𝓟, _⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) 𝔭
  have : 𝓟.LiesOver 𝒑 := LiesOver.trans 𝓟 𝔭 𝒑
  let P := under (𝓞 K) 𝓟
  have : P.HasTeichmullerLift (p ^ f - 1) := hasTeichmullerLift P
  have hP : P.LiesOver 𝒑 := under_liesOver_of_liesOver (𝓞 K) 𝓟 𝒑
  have : CharP (𝓞 K ⧸ P) p := by
    refine ringChar.of_eq ?_
    rw [Ideal.ringChar_quot P, ← (liesOver_iff _ _).mp hP, absNorm_eq_natCard, Int.card_ideal_quot]
  obtain ⟨β, hβ⟩ := mem_stickelbergerIdeal.mp hν
  obtain ⟨y, hy, hy'⟩ := spanSingleton_eq_pow_of_mul_eq L P 𝔭 𝓟
    (zeta_spec p ℚ F).toInteger_isPrimitiveRoot hmf hmd hβ.symm
  exact (isPrincipal_iff _).mpr ⟨y, hy'.symm⟩

theorem isPrincipal_pow_of_mem_stickelbergerIdeal (hmp : p.Coprime m) {ν : ℤ[Gal(k/ℚ)]}
    (hν : ν ∈ stickelbergerIdeal k m) :
    (↑(∏ g, (g • (𝔭 : FractionalIdeal (𝓞 k)⁰ k)) ^ ν.coeff g) : Submodule (𝓞 k) k).IsPrincipal := by
  set f := orderOf (p : ZMod m) with f_def
  let d := (p ^ f - 1) / m
  have hmd : p ^ f - 1 = m * d := by
    refine Nat.eq_mul_of_div_eq_right ?_ rfl
    refine (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.out.pos)).mp ?_
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, pow_orderOf_eq_one, Nat.cast_one]
  have : NeZero f := ⟨by
    rw [f_def, ← ZMod.coe_unitOfCoprime p hmp, orderOf_units]
    exact orderOf_ne_zero_iff.mpr <| isOfFinOrder_of_finite _⟩
  have : NeZero (p ^ f - 1) :=
    ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (NeZero.ne f) hp.out.one_lt)⟩
  obtain ⟨ξ, hξ⟩ :=
    HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure k) (p * (p ^ f - 1))
  let L := ℚ⟮ξ⟯
  have : NumberField L :=
    { to_finiteDimensional := adjoin.finiteDimensional <| hξ.isIntegral (NeZero.pos _) }
  have : IsCyclotomicExtension {p * (p ^ f - 1)} ℚ L :=
    hξ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let η := (zeta (p * (p ^ f - 1)) ℚ L) ^ (p * d)
  have hη : IsPrimitiveRoot η m :=
    (zeta_spec (p * (p ^ f - 1)) ℚ L).pow (NeZero.pos _) <| by rw [hmd, mul_comm m, mul_assoc]
  let k₀ := ℚ⟮η⟯
  have : IsCyclotomicExtension {m} ℚ k₀ := hη.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : Algebra k L := ((algebraMap k₀ L).comp (algEquiv {m} ℚ k k₀ : k →+* k₀)).toAlgebra
  exact isPrincipal_pow_of_mem_stickelbergerIdeal_of_orderOf_eq 𝔭 L f_def.symm hmd hν

end Principal

section ClassGroup

open Representation

variable {m : ℕ} [NeZero m] {k : Type*} [Field k] [NumberField k] [IsCyclotomicExtension {m} ℚ k]

theorem stickelbergerIdeal_le_annihilator :
    stickelbergerIdeal k m ≤ Module.annihilator ℤ[Gal(k/ℚ)] Cl(k) := by
  intro ν hν
  refine Module.mem_annihilator.mpr fun x ↦ ?_
  rw [← (ClassGroup.rep _ _).asModuleEquiv.map_eq_zero_iff, asModuleEquiv_map_smul,
    ← MonoidAlgebra.sum_single_coeff ν, map_sum, LinearMap.sum_apply]
  simp_rw [asAlgebraHom_single, LinearMap.smul_apply, ofMulDistribMulAction_apply_apply,
    ← ofMul_zpow, ← ofMul_prod, ofMul_eq_zero]
  generalize Additive.toMul ((ClassGroup.rep _ _).asModuleEquiv x) = C
  induction C using ClassGroup.induction_on_not_dvd
    (hJ := (by simpa using NeZero.ne m : Ideal.span {(2 * m : 𝓞 k)} ≠ ⊥)) with
  | one => simp
  | mul 𝔭 C h𝔭 h𝔭J hC =>
    have : NeZero 𝔭.val := ⟨nonZeroDivisors.coe_ne_zero 𝔭⟩
    have : 𝔭.val.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot 𝔭.val (NeZero.ne _)
    let p := (Ideal.under ℤ 𝔭.val).absNorm
    have hp : Fact p.Prime := ⟨Nat.absNorm_under_prime _⟩
    have hp' : ¬ p ∣ 2 * m := by
      rw [← Int.natCast_dvd_natCast, ← Int.cast_mem_ideal_iff, ← Ideal.dvd_span_singleton]
      exact_mod_cast h𝔭J
    have : Fact (Odd p) := ⟨by
      contrapose hp'
      exact hp.out.eq_two_or_odd'.resolve_right hp' ▸ Nat.dvd_mul_right 2 m⟩
    have hpm : p.Coprime m := by grind [hp.out.coprime_iff_not_dvd]
    simp_rw [smul_mul', mul_zpow, Finset.prod_mul_distrib, hC, mul_one, ← ClassGroup.mk_mk0 k,
      ClassGroup.smul_mk', ← map_zpow, ← map_prod, ClassGroup.mk_eq_one_iff, Units.coe_prod,
      Units.val_zpow_eq_zpow_val, Units.coe_smul, FractionalIdeal.coe_mk0]
    exact isPrincipal_pow_of_mem_stickelbergerIdeal 𝔭.val hpm hν

variable (k m) in
theorem stickelbergerElement_mem_annihilator' :
    stickelbergerElement k m ∈ Module.annihilator ℤ[Gal(k/ℚ)] Cl(k) :=
  stickelbergerIdeal_le_annihilator (mem_stickelbergerIdeal.mpr ⟨m, rfl⟩)

theorem stickelbergerElementSmooth_mem_annihilator {c : ℤ} (hc : IsCoprime c m) :
    stickelbergerElementSmooth k m c ∈ Module.annihilator ℤ[Gal(k/ℚ)] Cl(k) :=
  stickelbergerIdeal_le_annihilator (stickelbergerElementSmooth_mem_stickelbergerIdeal k hc)

end ClassGroup

end Stickelberger
