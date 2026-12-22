/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs

/-!
# Complements on monoid algebras

* For `r` in `R`, `single m r = r • single m 1`.
* If `M` is finite, every element of `R[M]` is the sum over all of `M` of its terms.
* An element `r` of `R` divides `f` in `R[M]` if and only if it divides every coefficient of `f`.
-/

public section

open scoped MonoidAlgebra

namespace MonoidAlgebra

variable {R M : Type*} [Semiring R]

theorem smul_single_one (m : M) (r : R) : r • single m (1 : R) = single m r := by
  rw [smul_single', mul_one]

theorem sum_single_coeff [Fintype M] (f : R[M]) : ∑ m, single m (f.coeff m) = f := by
  conv_rhs => rw [← f.sum_coeff_single, Finsupp.sum_fintype _ _ (by simp)]

/-- An element `r` of `R` divides `f` in `R[M]` if and only if it divides every coefficient
of `f`. -/
theorem single_one_dvd_iff_dvd_coeff [Monoid M] {r : R} {f : R[M]} :
    single 1 r ∣ f ↔ ∀ m, r ∣ f.coeff m := by
  classical
  refine ⟨fun ⟨g, hg⟩ m ↦ ⟨g.coeff m, by rw [hg, coeff_single_one_mul]⟩, fun h ↦ ?_⟩
  choose c hc using h
  refine ⟨∑ m ∈ f.coeff.support, single m (c m), ?_⟩
  ext m
  rw [coeff_single_one_mul]
  by_cases hm : m ∈ f.coeff.support
  · simp [coeff_sum, coeff_single, Finsupp.single_apply, hm, ← hc]
  · simp_all [coeff_sum, coeff_single, Finsupp.single_apply]

end MonoidAlgebra
