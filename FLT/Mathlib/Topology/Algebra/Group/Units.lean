/-
Copyright (c) 2025 Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Buzzard, Ruben Van de Velde
-/
module

public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Topology.Algebra.Constructions
import Mathlib.Tactic.Bound.Init

/-!
# Units

Material destined for Mathlib.
-/

@[expose] public section

lemma Submonoid.units_isOpen {M : Type*} [TopologicalSpace M] [Monoid M]
  {U : Submonoid M} (hU : IsOpen (U : Set M)) : IsOpen (U.units : Set Mˣ) :=
  (hU.preimage Units.continuous_val).inter (hU.preimage Units.continuous_coe_inv)

attribute [fun_prop] Units.continuous_coe_inv

@[fun_prop]
lemma Units.continuous_coe_opEquiv_symm {M : Type*} [Monoid M] [TopologicalSpace M] :
    Continuous fun u : Mˣᵐᵒᵖ ↦ (Units.opEquiv.symm u : Mᵐᵒᵖ) := by
  simp only [Units.coe_opEquiv_symm]
  fun_prop

@[fun_prop]
lemma Units.continuous_coe_inv_opEquiv_symm {M : Type*} [Monoid M] [TopologicalSpace M] :
    Continuous fun u : Mˣᵐᵒᵖ ↦ ((Units.opEquiv.symm u)⁻¹ : Mᵐᵒᵖˣ).val := by
  simp only [← map_inv, Units.coe_opEquiv_symm, MulOpposite.unop_inv]
  exact MulOpposite.continuous_op.comp (Units.continuous_coe_inv.comp MulOpposite.continuous_unop)
