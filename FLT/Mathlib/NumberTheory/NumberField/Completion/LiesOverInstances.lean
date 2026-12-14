/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

/-!
# `LiesOver` instances for completions of number fields

If `L` and `K` are number fields such that `Algebra K L` then this algebra extends
naturally to the completions of `K` and `L` at infinite places, whenever the place of `L` lies
over the place of `K`. This file contains the relevant instances as `scoped` instances.
These are scoped because they create non-defeq instance diamonds when `K = L`.

Mathlib's version of this file is deprecated in favour of
`AbsoluteValue.Completion.algebraOfLiesOver`, whose body is not exposed. Here the algebra
structure is `(AbsoluteValue.Completion.map v.1 w.1).toAlgebra`, so that it unfolds to the
same ring homomorphism as the maps between completions built in FLT.
By `AbsoluteValue.Completion.algebra_eq_of_liesOver` it agrees with `algebraOfLiesOver`.
-/

@[expose] public section

namespace NumberField.LiesOver

open InfinitePlace AbsoluteValue.Completion

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (v : InfinitePlace K) (w : InfinitePlace L)
variable [w.LiesOver v]

/-- If `w` lies over `v`, then `w.Completion` is a `v.Completion`-algebra. -/
noncomputable scoped instance instAlgebraCompletionOfLiesOver :
    Algebra v.Completion w.Completion :=
  (map v.val w.val).toAlgebra

scoped instance : IsScalarTower K v.Completion w.Completion :=
  .of_algebraMap_eq fun x ↦ by
    rw [RingHom.algebraMap_toAlgebra, algebraMap_def, algebraMap_def, map_coe]
    simp [WithAbs.algebraMap_right_apply]

scoped instance : ContinuousSMul v.Completion w.Completion :=
  continuousSMul_of_algebraMap v.Completion w.Completion (continuous_map v.val w.val)

end NumberField.LiesOver
