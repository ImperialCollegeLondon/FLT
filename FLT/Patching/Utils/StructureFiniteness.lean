/-
Copyright (c) 2025 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang, Kevin Buzzard
-/
module

public import FLT.Patching.Utils.TopologicallyFG
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Algebra.TransferInstance
public import FLT.Mathlib.Algebra.Module.TransferInstance
import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Ring.Ext

/-!
# Finiteness of algebraic structures on finite types

Instances asserting that the type of monoid / group / ring / … structures
on a fixed finite type is itself finite.
-/

@[expose] public section


@[to_additive]
instance {α : Type*} [Finite α] : Finite (Monoid α) :=
  .of_injective (fun g ↦ g.mul)
    fun g₁ g₂ e ↦ by ext a b; exact congr_fun (congr_fun e a) b

@[to_additive]
instance {α : Type*} [Finite α] : Finite (Group α) :=
  .of_injective (fun g ↦ g.mul)
    fun g₁ g₂ e ↦ by ext a b; exact congr_fun (congr_fun e a) b

@[to_additive]
instance {α : Type*} [Finite α] : Finite (CommGroup α) :=
  .of_injective _ CommGroup.toGroup_injective

instance {α : Type*} [Finite α] : Finite (Ring α) :=
  .of_injective (fun g ↦ (g.toMonoid, g.toAddMonoid))
    fun g₁ g₂ e ↦ by ext a b; exacts [congr(($e).2.add a b), congr(($e).1.mul a b)]

section Module

variable {R : Type*} [Ring R] [Algebra.FiniteType ℤ R]

instance {α : Type*} [Finite α] [AddCommGroup α] : Finite (Module R α) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (self := ‹_›)
  refine .of_injective (fun g ↦ g.smul ∘ ((↑) : s → R)) fun g₁ g₂ e ↦ ?_
  ext r a
  replace hs := mem_of_le_of_mem hs.ge (x := r) trivial
  induction hs using Algebra.adjoin_induction generalizing a with
  | mem x hx => exact congr_fun (congr_fun e ⟨x, hx⟩) a
  | algebraMap r =>
    exact (@Int.cast_smul_eq_zsmul R _ _ _ g₁ r a).trans
      (Int.cast_smul_eq_zsmul R r a).symm
  | add x y hx hy hx' hy' =>
      exact (g₁.add_smul _ _ _).trans (congr($(hx' a) + $(hy' a)).trans (g₂.add_smul _ _ _).symm)
  | mul x y hx hy hx' hy' =>
      exact (g₁.mul_smul _ _ _).trans
        (((hx' _).trans congr(x • $(hy' a))).trans (g₂.mul_smul _ _ _).symm)

variable (R) in
/-- The type of all finite `R`-modules of cardinality less than `N`, presented as a sigma
type over `Fin N`. -/
def ModuleTypeCardLT (N : ℕ) : Type _ :=
  Σ (n : Fin N) (_ : AddCommGroup (Fin n)), Module R (Fin n)

instance (N : ℕ) : Finite (ModuleTypeCardLT R N) := inferInstanceAs <|
  Finite (Σ (n : Fin N) (_ : AddCommGroup (Fin n)), Module R (Fin n))

instance (N : ℕ) (α : ModuleTypeCardLT R N) : AddCommGroup (Fin α.1) := α.2.1

instance (N : ℕ) (α : ModuleTypeCardLT R N) : Module R (Fin α.1) := α.2.2

variable (R) in
/-- Pick a representative in `ModuleTypeCardLT R N` for a given finite `R`-module `M`. -/
noncomputable
def ModuleTypeCardLT.ofModule (N : ℕ) (M : Type*) [AddCommGroup M] [Module R M]
    [Finite M] (hM : Nat.card M < N) : ModuleTypeCardLT R N :=
  ⟨⟨Nat.card M, hM⟩, (Finite.equivFin M).symm.addCommGroup, (Finite.equivFin M).symm.module' R⟩

/-- The canonical linear equivalence between a finite `R`-module `M` and its representative
in `ModuleTypeCardLT R N`. -/
noncomputable
def ModuleTypeCardLT.equivOfModule (N : ℕ) {M : Type*} [AddCommGroup M] [Module R M]
    [Finite M] (hM : Nat.card M < N) : M ≃ₗ[R] Fin ((ModuleTypeCardLT.ofModule R N M hM).1) :=
  ((show M ≃ Fin ((ModuleTypeCardLT.ofModule R N M hM).1)
    from Finite.equivFin M).symm.linearEquiv' R).symm

end Module

section Algebra

variable {R : Type*} [CommRing R] [Algebra.FiniteType ℤ R]

instance {α : Type*} [Finite α] [Ring α] : Finite (Algebra R α) := by
  refine .of_injective (fun g ↦ g.toModule) fun g₁ g₂ e ↦ ?_
  ext r a
  exact congr($(e).smul r a)

variable (R) in
/-- The type of all finite `R`-algebras of cardinality less than `N`, presented as a sigma
type over `Fin N`. -/
def AlgebraTypeCardLT (N : ℕ) : Type _ :=
  Σ (n : Fin N) (_ : Ring (Fin n)), Algebra R (Fin n)

instance (N : ℕ) : Finite (AlgebraTypeCardLT R N) := inferInstanceAs <|
  Finite (Σ (n : Fin N) (_ : Ring (Fin n)), Algebra R (Fin n))

/-- The type `Fin α.1` underlying `α : AlgebraTypeCardLT R N`. This is a type synonym because the
ring structure coming from `α` is unrelated to the addition and multiplication mod `n` which
typeclass inference finds on `Fin n`. -/
def AlgebraTypeCardLT.Carrier {N : ℕ} (α : AlgebraTypeCardLT R N) : Type := Fin α.1

namespace AlgebraTypeCardLT.Carrier

instance (N : ℕ) (α : AlgebraTypeCardLT R N) : Ring α.Carrier := α.2.1

instance (N : ℕ) (α : AlgebraTypeCardLT R N) : Algebra R α.Carrier := α.2.2

end AlgebraTypeCardLT.Carrier

variable (R) in
/-- Pick a representative in `AlgebraTypeCardLT R N` for a given finite `R`-algebra `M`. -/
noncomputable
def AlgebraTypeCardLT.ofAlgebra (N : ℕ) (M : Type*) [Ring M] [Algebra R M]
    [Finite M] (hM : Nat.card M < N) : AlgebraTypeCardLT R N :=
  ⟨⟨Nat.card M, hM⟩, (Finite.equivFin M).symm.ring, (Finite.equivFin M).symm.algebra R⟩

set_option backward.isDefEq.respectTransparency false in
/-- The canonical algebra equivalence between a finite `R`-algebra `M` and its
representative in `AlgebraTypeCardLT R N`. -/
noncomputable
def AlgebraTypeCardLT.equivOfAlgebra (N : ℕ) {M : Type*} [Ring M] [Algebra R M]
    [Finite M] (hM : Nat.card M < N) : M ≃ₐ[R] (AlgebraTypeCardLT.ofAlgebra R N M hM).Carrier :=
  ((show M ≃ (AlgebraTypeCardLT.ofAlgebra R N M hM).Carrier
    from Finite.equivFin M).symm.algEquiv R).symm

end Algebra

section Topology

instance {α} [Finite α] : Finite (TopologicalSpace α) :=
  .of_injective (fun t ↦ t.IsOpen) fun _ _ ↦ TopologicalSpace.ext

end Topology

section TopologicalModule

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [Algebra.TopologicallyFG ℤ R]

instance {α : Type*} [Finite α] [AddCommGroup α] [TopologicalSpace α] [T2Space α] :
    Finite (Σ' (_ : Module R α), ContinuousSMul R α) := by
  obtain ⟨s, hs⟩ := Algebra.TopologicallyFG.out (self := ‹_›)
  refine .of_injective (fun g ↦ g.1.smul ∘ ((↑) : s → R)) fun g₁ g₂ e ↦ ?_
  obtain ⟨g₁, hg₁⟩ := g₁
  obtain ⟨g₂, hg₂⟩ := g₂
  congr
  exact Algebra.TopologicallyFG.module_ext ℤ R (↑s) hs inferInstance inferInstance hg₁ hg₂
    fun x hx ↦ congr_fun (congr_fun e ⟨x, hx⟩)

variable (R) in
/-- The type of all finite Hausdorff topological `R`-modules of cardinality less than `N`,
with continuous scalar multiplication. -/
def TopologicalModuleTypeCardLT (N : ℕ) : Type _ :=
  Σ' (n : Fin N) (_ : AddCommGroup (Fin n)) (_ : TopologicalSpace (Fin n)) (_ : T2Space (Fin n))
    (_ : Module R (Fin n)), ContinuousSMul R (Fin n)

instance (N : ℕ) : Finite (Σ' (n : Fin N) (_ : AddCommGroup (Fin n)) (_ : TopologicalSpace (Fin n))
    (_ : T2Space (Fin n)) (_ : Module R (Fin n)), ContinuousSMul R (Fin n)) := by
  apply (config := { allowSynthFailures := true }) Finite.instPSigma; intro
  apply (config := { allowSynthFailures := true }) Finite.instPSigma; intro
  apply (config := { allowSynthFailures := true }) Finite.instPSigma; intro
  apply (config := { allowSynthFailures := true }) Finite.instPSigma; intro
  infer_instance

instance (N : ℕ) : Finite (TopologicalModuleTypeCardLT R N) := inferInstanceAs <|
  Finite (Σ' (n : Fin N) (_ : AddCommGroup (Fin n)) (_ : TopologicalSpace (Fin n))
    (_ : T2Space (Fin n)) (_ : Module R (Fin n)), ContinuousSMul R (Fin n))

instance (N : ℕ) (α : TopologicalModuleTypeCardLT R N) : AddCommGroup (Fin α.1) := α.2.1
instance (N : ℕ) (α : TopologicalModuleTypeCardLT R N) : TopologicalSpace (Fin α.1) := α.2.2.1
instance (N : ℕ) (α : TopologicalModuleTypeCardLT R N) : T2Space (Fin α.1) := α.2.2.2.1
instance (N : ℕ) (α : TopologicalModuleTypeCardLT R N) : Module R (Fin α.1) := α.2.2.2.2.1
instance (N : ℕ) (α : TopologicalModuleTypeCardLT R N) : ContinuousSMul R (Fin α.1) := α.2.2.2.2.2

set_option backward.isDefEq.respectTransparency.types false in
open scoped Topology in
variable (R) in
/-- Pick a representative in `TopologicalModuleTypeCardLT R N` for a given finite
topological `R`-module `M`. -/
noncomputable
def TopologicalModuleTypeCardLT.ofModule (N : ℕ) (M : Type*) [AddCommGroup M]
    [Module R M] [TopologicalSpace M] [T2Space M] [ContinuousSMul R M]
    [Finite M] (hM : Nat.card M < N) : TopologicalModuleTypeCardLT R N :=
  ⟨⟨Nat.card M, hM⟩, (Finite.equivFin M).symm.addCommGroup, .coinduced (Finite.equivFin M)
    inferInstance,
    letI := TopologicalSpace.coinduced (Finite.equivFin M) inferInstance
    Topology.IsEmbedding.t2Space (f := (Finite.equivFin M).symm)
    ⟨⟨by rw [(Finite.equivFin M).induced_symm.symm]⟩, (Finite.equivFin M).symm.injective⟩,
    (Finite.equivFin M).symm.module' _, by
  let := (Finite.equivFin M).symm.addCommGroup
  let := (Finite.equivFin M).symm.module' R
  let := TopologicalSpace.coinduced (Finite.equivFin M) inferInstance
  constructor
  let e := Homeomorph.prodCongr (.refl R) ((Finite.equivFin M).toHomeomorph (fun _ ↦ Iff.rfl))
  refine continuous_coinduced_rng.comp (e.comp_continuous_iff'.mp ?_)
  convert continuous_smul (M := R) (X := M)
  simp [e]⟩

/-- The canonical continuous linear equivalence between a finite topological `R`-module `M`
and its representative in `TopologicalModuleTypeCardLT R N`. -/
noncomputable
def TopologicalModuleTypeCardLT.equivOfModule (N : ℕ) (M : Type*) [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [T2Space M] [ContinuousSMul R M]
    [Finite M] (hM : Nat.card M < N) :
    M ≃L[R] Fin (TopologicalModuleTypeCardLT.ofModule R N M hM).1 where
  __ := ((show M ≃ Fin ((ModuleTypeCardLT.ofModule R N M hM).1) from
    Finite.equivFin M).symm.linearEquiv' R).symm
  __ := (Finite.equivFin M).toHomeomorph (Y := Fin (ofModule R N M hM).1) (fun _ ↦ Iff.rfl)

end TopologicalModule

section TopologicalAlgebra

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [Algebra.TopologicallyFG ℤ R]

instance {α : Type*} [Finite α] [Ring α] [TopologicalSpace α] [T2Space α] :
    Finite (Σ' (_ : Algebra R α), ContinuousSMul R α) := by
  refine .of_injective (β := Σ' (_ : Module R α), ContinuousSMul R α)
    (fun g ↦ PSigma.mk g.1.toModule g.2)
    fun g₁ g₂ e ↦ ?_
  obtain ⟨g₁, hg₁⟩ := g₁
  obtain ⟨g₂, hg₂⟩ := g₂
  congr
  ext
  exact congr(($e).1.smul _ _)

variable (R) in
/-- The type of all finite Hausdorff topological `R`-algebras of cardinality less than `N`,
with continuous scalar multiplication. -/
def TopologicalAlgebraTypeCardLT (N : ℕ) :
    Type _ :=
  Σ' (n : Fin N) (_ : Ring (Fin n)) (_ : TopologicalSpace (Fin n)) (_ : T2Space (Fin n))
    (_ : Algebra R (Fin n)), ContinuousSMul R (Fin n)

instance (N : ℕ) : Finite (Σ' (n : Fin N) (_ : Ring (Fin n)) (_ : TopologicalSpace (Fin n))
    (_ : T2Space (Fin n)) (_ : Algebra R (Fin n)), ContinuousSMul R (Fin n)) := by
  apply (config := { allowSynthFailures := true }) Finite.instPSigma; intro
  apply (config := { allowSynthFailures := true }) Finite.instPSigma; intro
  apply (config := { allowSynthFailures := true }) Finite.instPSigma; intro
  apply (config := { allowSynthFailures := true }) Finite.instPSigma; intro
  infer_instance

instance (N : ℕ) : Finite (TopologicalAlgebraTypeCardLT R N) := inferInstanceAs <|
  Finite (Σ' (n : Fin N) (_ : Ring (Fin n)) (_ : TopologicalSpace (Fin n))
    (_ : T2Space (Fin n)) (_ : Algebra R (Fin n)), ContinuousSMul R (Fin n))

/-- The type `Fin α.1` underlying `α : TopologicalAlgebraTypeCardLT R N`. This is a type synonym for
the same reason as `AlgebraTypeCardLT.Carrier`. -/
def TopologicalAlgebraTypeCardLT.Carrier {N : ℕ} (α : TopologicalAlgebraTypeCardLT R N) : Type :=
  Fin α.1

namespace TopologicalAlgebraTypeCardLT.Carrier

instance (N : ℕ) (α : TopologicalAlgebraTypeCardLT R N) : Finite α.Carrier :=
  inferInstanceAs <| Finite (Fin α.1)
instance (N : ℕ) (α : TopologicalAlgebraTypeCardLT R N) : Ring α.Carrier := α.2.1
instance (N : ℕ) (α : TopologicalAlgebraTypeCardLT R N) : TopologicalSpace α.Carrier := α.2.2.1
instance (N : ℕ) (α : TopologicalAlgebraTypeCardLT R N) : T2Space α.Carrier := α.2.2.2.1
instance (N : ℕ) (α : TopologicalAlgebraTypeCardLT R N) : Algebra R α.Carrier := α.2.2.2.2.1
instance (N : ℕ) (α : TopologicalAlgebraTypeCardLT R N) : ContinuousSMul R α.Carrier := α.2.2.2.2.2

end TopologicalAlgebraTypeCardLT.Carrier

open scoped Topology in
variable (R) in
/-- Pick a representative in `TopologicalAlgebraTypeCardLT R N` for a given finite
topological `R`-algebra `M`. -/
noncomputable
def TopologicalAlgebraTypeCardLT.ofAlgebra (N : ℕ) (M : Type*) [Ring M]
    [Algebra R M] [TopologicalSpace M] [T2Space M] [ContinuousSMul R M]
    [Finite M] (hM : Nat.card M < N) : TopologicalAlgebraTypeCardLT R N :=
  ⟨⟨Nat.card M, hM⟩, (Finite.equivFin M).symm.ring, .coinduced (Finite.equivFin M) inferInstance,
    letI := TopologicalSpace.coinduced (Finite.equivFin M) inferInstance
    Topology.IsEmbedding.t2Space (f := (Finite.equivFin M).symm)
    ⟨⟨congr_fun (Finite.equivFin M).induced_symm.symm inferInstance⟩,
    (Finite.equivFin M).symm.injective⟩,
    (Finite.equivFin M).symm.algebra _, (TopologicalModuleTypeCardLT.ofModule R N M hM).2.2.2.2.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- The canonical algebra equivalence between a finite topological `R`-algebra `M` and its
representative in `TopologicalAlgebraTypeCardLT R N`. -/
noncomputable
def TopologicalAlgebraTypeCardLT.equivOfAlgebra (N : ℕ) (M : Type*) [Ring M]
    [Algebra R M] [TopologicalSpace M] [T2Space M] [ContinuousSMul R M]
    [Finite M] (hM : Nat.card M < N) :
    M ≃ₐ[R] (TopologicalAlgebraTypeCardLT.ofAlgebra R N M hM).Carrier :=
  ((show M ≃ (AlgebraTypeCardLT.ofAlgebra R N M hM).Carrier
    from Finite.equivFin M).symm.algEquiv R).symm

omit [IsTopologicalRing R] [Algebra.TopologicallyFG ℤ R] in
lemma TopologicalAlgebraTypeCardLT.isHomeomorph_equivOfAlgebra (N : ℕ) (M : Type*) [Ring M]
    [Algebra R M] [TopologicalSpace M] [T2Space M] [ContinuousSMul R M]
    [Finite M] (hM : Nat.card M < N) : IsHomeomorph (equivOfAlgebra (R := R) N M hM) :=
  ((Finite.equivFin M).toHomeomorph (Y := (ofAlgebra R N M hM).Carrier)
    (fun _ ↦ Iff.rfl)).isHomeomorph

end TopologicalAlgebra
