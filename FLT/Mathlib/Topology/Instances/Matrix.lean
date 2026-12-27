/-
Copyright (c) 2025 Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Buzzard
-/
module

public import Mathlib.Topology.Instances.Matrix
-- needs additional import so maybe Mathlib.Topology.Instances.Matrix not
-- the right place for it?
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Matrix

Material destined for Mathlib.
-/

@[expose] public section

instance (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (m n : Type*) [Finite m] [Finite n] :
  IsModuleTopology R (Matrix m n R) := IsModuleTopology.instPi

open MulOpposite in
@[fun_prop]
lemma RingEquiv.continuous_mopMatrix {m α : Type*} [Fintype m] [Mul α] [AddCommMonoid α]
    [TopologicalSpace α] :
    Continuous (RingEquiv.mopMatrix : Matrix m m αᵐᵒᵖ ≃+* (Matrix m m α)ᵐᵒᵖ) :=
  show Continuous fun M : Matrix m m αᵐᵒᵖ ↦ op (M.transpose.map unop) by fun_prop

open MulOpposite in
@[fun_prop]
lemma RingEquiv.continuous_mopMatrix_symm {m α : Type*} [Fintype m] [Mul α] [AddCommMonoid α]
    [TopologicalSpace α] :
    Continuous (RingEquiv.mopMatrix : Matrix m m αᵐᵒᵖ ≃+* (Matrix m m α)ᵐᵒᵖ).symm :=
  show Continuous fun M : (Matrix m m α)ᵐᵒᵖ ↦ M.unop.transpose.map op by fun_prop
