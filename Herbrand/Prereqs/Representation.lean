/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.RepresentationTheory.Basic

/-!
# The module of a representation coming from a multiplicative action

Target in Mathlib: `Mathlib/RepresentationTheory/Basic.lean`, next to
`Representation.ofMulDistribMulAction_apply_apply`.

## Main results

* `Representation.toMul_asModuleEquiv_single_smul`: on the `ℤ[M]`-module attached to
  `ofMulDistribMulAction M G`, the action of `single g 1` is the action of `g` on `G`.
-/

public section

open scoped MonoidAlgebra

namespace Representation

variable {M G : Type*} [Monoid M] [CommGroup G] [MulDistribMulAction M G]

theorem toMul_asModuleEquiv_single_smul (g : M) (x : (ofMulDistribMulAction M G).asModule) :
    ((ofMulDistribMulAction M G).asModuleEquiv (MonoidAlgebra.single g (1 : ℤ) • x)).toMul =
      g • ((ofMulDistribMulAction M G).asModuleEquiv x).toMul := by
  rw [asModuleEquiv_map_smul, asAlgebraHom_single, one_smul, ofMulDistribMulAction_apply_apply,
    toMul_ofMul]

end Representation
