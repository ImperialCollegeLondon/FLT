/-
Copyright (c) 2025 Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Buzzard, Salvatore Mercuri
-/
module

public import FLT.Mathlib.Algebra.Algebra.Bilinear
public import FLT.Mathlib.LinearAlgebra.Dimension.Constructions
public import FLT.Mathlib.Topology.Algebra.Module.ModuleTopology
public import FLT.Mathlib.Topology.Algebra.UniformRing
public import FLT.Mathlib.Topology.Algebra.ContinuousAlgEquiv
public import FLT.NumberField.InfinitePlace.Extension
public import FLT.Mathlib.Algebra.Algebra.Pi
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.RingTheory.Henselian
import FLT.Mathlib.Topology.Algebra.Module.FiniteDimension
import FLT.Mathlib.Topology.MetricSpace.Pseudo.Matrix
import Mathlib.NumberTheory.NumberField.Completion.Ramification
import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The completion of a number field at an infinite place
-/

@[expose] public section

open scoped TensorProduct

noncomputable section

namespace NumberField.InfinitePlace.Completion

open AbsoluteValue.Completion UniformSpace.Completion SemialgHom


variable {K L : Type*} [Field K] [Field L] [Algebra K L] {v : InfinitePlace K} {w : InfinitePlace L}
  {wv : v.Extension L}

instance : wv.val.val.LiesOver v.val where
  under_eq := by simp [AbsoluteValue.under_def, ← wv.property, InfinitePlace.comap]

instance {v : InfinitePlace K} : NontriviallyNormedField v.Completion where
  non_trivial :=
    let ⟨x, hx⟩ := v.isNontrivial.exists_abv_gt_one
    ⟨x, by rw [AbsoluteValue.Completion.norm_coe]; exact hx⟩

instance [Algebra v.Completion wv.val.Completion] [ContinuousSMul v.Completion wv.val.Completion] :
    FiniteDimensional v.Completion wv.val.Completion :=
  FiniteDimensional.of_locallyCompactSpace v.Completion

variable (K) in
theorem denseRange_algebraMap_subtype_pi (p : InfinitePlace K → Prop) [NumberField K] :
    DenseRange <| algebraMap K ((v : Subtype p) → v.val.Completion) := by
  apply DenseRange.comp (g := Subtype.restrict p)
    (f := algebraMap K ((v : InfinitePlace K) → v.Completion))
  · exact Subtype.surjective_restrict (β := fun v => v.Completion) p |>.denseRange
  · exact InfiniteAdeleRing.denseRange_algebraMap K
  · exact continuous_pi (fun _ => continuous_apply _)

/-- The map from `v.Completion` to `w.Completion` whenever the infinite place `w` of `L` lies
above the infinite place `v` of `K`. -/
abbrev comapHom (h : w.comap (algebraMap K L) = v) :
    v.Completion →ₛₐ[algebraMap K L] w.Completion :=
  have : w.val.LiesOver v.val := ⟨by simp [AbsoluteValue.under_def, ← h, InfinitePlace.comap]⟩
  RingHom.toSemialgHom (AbsoluteValue.Completion.map v.val w.val) fun r x ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    simp [AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply]

theorem comapHom_cont (h : w.comap (algebraMap K L) = v) : Continuous (comapHom h) :=
  have : w.val.LiesOver v.val := ⟨by simp [AbsoluteValue.under_def, ← h, InfinitePlace.comap]⟩
  AbsoluteValue.Completion.continuous_map v.val w.val

variable (L v)

/-- The map from `v.Completion` to the product of all completions of `L` lying above `v`. -/
def piExtension :
    v.Completion →ₛₐ[algebraMap K L] (wv : v.Extension L) → wv.val.Completion :=
  Pi.semialgHom _ _ fun wv ↦ comapHom wv.property

@[simp]
theorem piExtension_apply (x : v.Completion) :
    piExtension L v x = fun wv ↦ comapHom wv.property x := rfl

open scoped TensorProduct.RightActions

instance : TopologicalSpace (L ⊗[K] v.Completion) := moduleTopology v.Completion _

instance : IsModuleTopology v.Completion (L ⊗[K] v.Completion) := ⟨rfl⟩

/-- The `L`-algebra map `L ⊗[K] v.Completion` to the product of all completions of `L` lying
above `v`, induced by `piExtension`. -/
abbrev baseChange :
    L ⊗[K] v.Completion →ₐ[L] (wv : v.Extension L) → wv.val.Completion :=
  baseChangeOfAlgebraMap (piExtension L v)

/-! From here on we assume `v.Completion`-algebra structures on the completions `wv.1.Completion`
for `wv : v.Extension L`, compatible with the `K`-algebra structures and continuous. By
`AbsoluteValue.Completion.algebra_eq_of_liesOver` such a structure is unique, and one is provided
by `AbsoluteValue.Completion.algebraOfLiesOver`. -/

variable [∀ wv : v.Extension L, Algebra v.Completion wv.val.Completion]
  [∀ wv : v.Extension L, IsScalarTower K v.Completion wv.val.Completion]
  [∀ wv : v.Extension L, ContinuousSMul v.Completion wv.val.Completion]

theorem algebraMap_pi_apply (x : v.Completion) :
    algebraMap v.Completion ((wv : v.Extension L) → wv.val.Completion) x = piExtension L v x :=
  funext fun wv ↦ algebraMap_apply_of_liesOver v.val wv.val.val x

instance : IsBiscalar L v.Completion (baseChange L v) :=
  (piExtension L v).isBiscalar_of_algebraMap_eq (algebraMap_pi_apply L v)

/- The motivation for changing the scalars of `baseChange L v` to `v.Completion` is that
both sides are _finite-dimensional_ `v.Completion`-modules, which have the same dimension.
This fact is used to show that `baseChangeRight` (and therefore `baseChange`) is surjective. -/
/-- The `v.Completion`-algebra map `L ⊗[K] v.Completion` to the product of all completions of `L`
lying above `v`, induced by `piExtension`. -/
abbrev baseChangeRight :
    L ⊗[K] v.Completion →ₐ[v.Completion] ((wv : v.Extension L) → wv.val.Completion) :=
  (baseChange L v).changeScalars v.Completion

theorem mem_placesOver_iff_comap (v : InfinitePlace K) (w : InfinitePlace L) :
    w ∈ placesOver L v ↔ w.comap (algebraMap K L) = v := by
  simp only [placesOver, Set.mem_ofPred_eq]
  exact ⟨fun _ ↦ LiesOver.comap_eq _ _,
    fun h ↦ ⟨by simp [AbsoluteValue.under_def, ← h, InfinitePlace.comap]⟩⟩

variable [NumberField L]

variable {L v}

omit [∀ wv : v.Extension L, Algebra v.Completion wv.val.Completion]
  [∀ wv : v.Extension L, IsScalarTower K v.Completion wv.val.Completion]
  [∀ wv : v.Extension L, ContinuousSMul v.Completion wv.val.Completion] in
-- A shortcut as this instance takes a while to synth
instance [Algebra v.Completion wv.val.Completion] [ContinuousSMul v.Completion wv.val.Completion] :
    Module.Free v.Completion wv.val.Completion :=
  Module.free_of_finite_type_torsion_free'

variable (L v)

open scoped Classical in
theorem finrank_prod_eq_finrank [NumberField K] :
    Module.finrank v.Completion ((wv : Extension L v) → wv.val.Completion) =
      Module.finrank K L := by
  classical
  rw [Module.finrank_pi_fintype v.Completion, ← sum_inertiaDeg_eq_finrank K L v,
    ← Finset.sum_congr rfl fun (w : v.Extension L) _ ↦ inertiaDeg_eq_finrank (K := K) (L := L) v w,
    ← Finset.sum_subtype (placesOver L v).toFinset (by simpa using mem_placesOver_iff_comap L v)]

theorem finrank_pi_eq_finrank_tensorProduct [NumberField K] :
    Module.finrank v.Completion ((w : v.Extension L) → w.val.Completion) =
      Module.finrank v.Completion (L ⊗[K] v.Completion) := by
  rw [(TensorProduct.RightActions.Algebra.TensorProduct.comm
       K v.Completion L).symm.toLinearEquiv.finrank_eq,
      Module.finrank_tensorProduct, Module.finrank_self, one_mul,
    finrank_prod_eq_finrank]

set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
theorem baseChange_surjective : Function.Surjective (baseChange L v) := by
  -- Let `Bw` be a `K_v` basis of `Π v | w, L_w`
  let Bw := Module.finBasis v.Completion ((w : v.Extension L) → w.val.Completion)
  -- `L` is dense inside Π v | w, L_w
  have := denseRange_algebraMap_subtype_pi _ fun w : InfinitePlace L => w.comap (algebraMap K L) = v
  -- So there exists a vector `α ∈ L^d` whose matrix wrt `Bw` gets close to `1` (has non-zero det)
  classical
  let ⟨α, h⟩ := (DenseRange.piMap fun _ => this).exists_matrix_det_ne_zero
    (Basis.toMatrix_continuous Bw) Bw.toMatrix_self
  -- Therefore `α` is a basis under the image of `piExtension L v`, hence it's surjective
  rw [← isUnit_iff_ne_zero, ← Bw.det_apply, ← Module.Basis.is_basis_iff_det Bw] at h
  rw [show ⇑(baseChange L v) = baseChangeRight L v from rfl, ← AlgHom.coe_toLinearMap,
    ← LinearMap.range_eq_top, ← top_le_iff, ← h.2, Submodule.span_le]
  rintro x ⟨i, rfl⟩
  exact ⟨α i ⊗ₜ 1, by simp [AlgHom.changeScalars_apply]⟩

variable [NumberField K]

set_option backward.isDefEq.respectTransparency false in
theorem baseChange_injective :
    Function.Injective (baseChange L v) := by
  rw [show ⇑(baseChange L v) = baseChangeRight L v from rfl, ← AlgHom.coe_toLinearMap,
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_pi_eq_finrank_tensorProduct L v).symm]
  exact baseChange_surjective L v

omit [∀ wv : v.Extension L, Algebra v.Completion wv.val.Completion]
  [∀ wv : v.Extension L, IsScalarTower K v.Completion wv.val.Completion]
  [∀ wv : v.Extension L, ContinuousSMul v.Completion wv.val.Completion] in
instance instIsModuleTopologyCompletionExtension {wv : v.Extension L}
    [Algebra v.Completion wv.val.Completion] [ContinuousSMul v.Completion wv.val.Completion] :
    IsModuleTopology v.Completion wv.val.Completion :=
  IsModuleTopology.iso (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (Module.finrank_fin_fun v.Completion)).some

set_option backward.isDefEq.respectTransparency false in
/-- The `L`-algebra homeomorphism between `L ⊗[K] v.Completion` and the product of all completions
of `L` lying above `v`. -/
def baseChangeEquiv :
    L ⊗[K] v.Completion ≃A[L] (wv : v.Extension L) → wv.val.Completion :=
  let e := AlgEquiv.ofBijective _ ⟨baseChange_injective L v, baseChange_surjective L v⟩
  have : IsBiscalar L v.Completion e.toAlgHom :=
    inferInstanceAs (IsBiscalar L v.Completion (baseChange L v))
  IsModuleTopology.continuousAlgEquivOfIsBiscalar v.Completion e

set_option backward.isDefEq.respectTransparency false in
instance : IsBiscalar L v.Completion (baseChangeEquiv L v).toAlgHom :=
  inferInstanceAs (IsBiscalar L v.Completion (baseChange L v))

@[simp]
theorem baseChangeEquiv_tmul (l : L) (x : v.Completion) :
    baseChangeEquiv L v (l ⊗ₜ[K] x) = fun wv : v.Extension L => l * comapHom wv.property x := by
  change baseChange L v (l ⊗ₜ[K] x) = _
  ext wv
  simp [SemialgHom.baseChange_of_algebraMap_tmul, AbsoluteValue.Completion.algebraMap_def,
    WithAbs.algebraMap_right_apply]

open TensorProduct.AlgebraTensorModule in
/-- The `Kᵥ`-linear homeomorphism between `Kᵥ^d` and the product of all completions
of `L` lying above `v`, where `d = [K : L]`. -/
def piEquiv :
    (Fin (Module.finrank K L) → v.Completion) ≃L[v.Completion]
      (wv : v.Extension L) → wv.val.Completion := by
  -- `L ⊗ Kᵥ ≃ₗ[Kᵥ] Kᵥ ⊗ L`
  let e₁ := (TensorProduct.RightActions.Algebra.TensorProduct.comm K v.Completion L).symm
     |>.toLinearEquiv
  -- `Kᵥ ⊗ L ≃ₗ[Kᵥ] Kᵥ^d`
  let e₂ := finiteEquivPi K L v.Completion
  -- Compose and apply module topologies to get the `Kᵥ`-linear homeomorphism
  -- `Kᵥ^d ≃L[Kᵥ] L ⊗ Kᵥ`
  let e₃ := IsModuleTopology.continuousLinearEquiv (e₁.trans <| e₂) |>.symm
  -- Compose with `Kᵥ`-scalar base change to finish
  -- `Kᵥ^d ≃L[Kᵥ] ∏ w | v, L_w`
  exact e₃.trans ((baseChangeEquiv L v).changeScalars v.Completion)

theorem piEquiv_smul (x : v.Completion) (y : Fin (Module.finrank K L) → v.Completion)
    (wv : v.Extension L) :
    piEquiv L v (x • y) wv = comapHom wv.property x * piEquiv L v y wv := by
  rw [(piEquiv L v).map_smul x y, Pi.smul_apply, Algebra.smul_def,
    algebraMap_apply_of_liesOver v.val wv.val.val]
  rfl

end NumberField.InfinitePlace.Completion
