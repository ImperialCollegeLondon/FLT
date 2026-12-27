/-
Copyright (c) 2024 Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Buzzard, Salvatore Mercuri
-/
module

public import FLT.NumberField.Completion.Infinite
public import FLT.Mathlib.Topology.Algebra.Module.Equiv
public import FLT.Mathlib.Topology.Constructions
public import FLT.Mathlib.Topology.Algebra.Algebra.Hom
public import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
public import Mathlib.RingTheory.TensorProduct.Pi
import FLT.Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
import Mathlib.RingTheory.SimpleRing.Principal

/-! # Base change for the infinite adele ring

If `v` is an infinite place of a number field `K`, we have established in
`FLT.NumberField.Completion.Infinite` a continuous `L`-algebra homomorphism
`NumberField.InfinitePlace.Completion.baseChangeEquiv : L ⊗[K] K_v ≃A[L] ∏ w ∣ v, L_w` where the
product is over all infinite places `w` of `L` lying above `v`.

In this file we analogously establish the base change for the infinite adele ring
`NumberField.InfiniteAdeleRing.baseChangeEquiv : L ⊗[K] K_∞ ≃A[L] L_∞` where `K_∞` is the
infinite adele ring of `K` and `L_∞` that of `L`. There are two approaches:

(1) Piece together the local results on completions at infinite places to get a global result on
infinite adele rings.
(2) Follow the same path as that of the local result by establishing `K∞ → L∞` and lifting it to a
base change.

In this file we favour approach (1) because it bundles bijectivity and avoids having to
reprove it. Regardless, we show that they are actually the same map in
`NumberField.InfiniteAdeleRing.baseChangeAlgEquiv_apply`.

## Diamonds
Global instances of the form `Algebra K L → Algebra (f K) (f L)` are avoided in this file. For
example we do not define
```
instance [Algebra K L] : Algebra K∞ L∞ := ...
```
This is to prevent diamonds when `K = K` which was observed to cause timeouts in other files in
a previous version of the repository. Instead, we add the `Algebra K∞ L∞` assumption explicitly
where needed.

Similarly, following mathlib, the local algebras `Algebra v.Completion wv.1.Completion` (for
`wv : v.Extension L`) are taken as assumptions together with `IsScalarTower K v.Completion _` and
`ContinuousSMul v.Completion _`, which determine them uniquely
(`AbsoluteValue.Completion.algebra_eq_of_liesOver`). Concrete instances, built from
`AbsoluteValue.Completion.algebraOfLiesOver`, are provided as `scoped` instances in
`FLT.NumberField.AdeleRing`.

However, we still need to make sure that the abstract `K∞`-algebra structure on `L∞` agrees with
the local structures which are already defined. This is provided by the compatibility typeclass
`Pi.FiberwiseSMul (fun a => a.comap (algebraMap K L)) Completion Completion` which guarantees
exactly this. Hence this also appears as an assumption where needed.

The desired instances are constructed later as `scoped` instances in `FLT.NumberField.AdeleRing`.

## Main definitions:
- `NumberField.InfiniteAdeleRing.baseChange` : the canonical map from `K∞` to `L∞`.
- `NumberField.InfiniteAdeleRing.piEquiv` : the `K∞`-linear homeomorphism
  `K∞^[L:K] ≃[K∞] L∞`.
- `NumberField.InfiniteAdeleRing.baseChangeAlgEquiv` : the `L`-algebra isomorphism
  `L ⊗[K] K∞ ≃ₐ[L] L∞`. Note that this does not require `Algebra K∞ L∞` or
  `Pi.FiberwiseSMul ...` assumptions.
- `NumberField.InfiniteAdeleRing.baseChangeEquiv` : the   `L`-algebra homeomorphism
  `L ⊗[K] K∞ ≃A[L] L∞` induced by `baseChange`. This requires the
  `Algebra K∞ L∞` and `Pi.FiberwiseSMul ...` assumptions to ensure the correct `K∞`-module
  topology on `L∞`.
-/

@[expose] public section

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

open NumberField InfinitePlace SemialgHom

open scoped TensorProduct

namespace NumberField.InfiniteAdeleRing

open scoped NumberField.AdeleRing

/-- The canonical map from the infinite adeles of K to the infinite adeles of L -/
noncomputable def baseChange :
    K∞ →SA[algebraMap K L] L∞ where
  __ := Pi.semialgHomPi _ _ fun _ => Completion.comapHom rfl
  continuous_toFun := .piSemialgHomPi Completion Completion _ fun _ => Completion.comapHom_cont rfl

@[simp]
theorem baseChange_apply (x : K∞) (w : InfinitePlace L) :
    baseChange K L x w = Completion.comapHom (w := w) rfl (x (w.comap (algebraMap K L))) := rfl

open scoped TensorProduct.RightActions

noncomputable instance [Algebra K∞ L∞] :
    Algebra ((v : InfinitePlace K) → v.Completion) ((w : InfinitePlace L) → w.Completion) :=
  inferInstanceAs (Algebra K∞ L∞)

/-! Show that `L_∞` has the `K_∞`-module topology. -/



variable [NumberField K] [NumberField L]

/-! We assume `v.Completion`-algebra structures on the completions of `L` at the places `wv`
lying over each `v`, compatible with the `K`-algebra structures and continuous. Such structures
are unique (`AbsoluteValue.Completion.algebra_eq_of_liesOver`) and exist
(`AbsoluteValue.Completion.algebraOfLiesOver`). -/

variable [∀ (v : InfinitePlace K) (wv : v.Extension L), Algebra v.Completion wv.val.Completion]
  [∀ (v : InfinitePlace K) (wv : v.Extension L), IsScalarTower K v.Completion wv.val.Completion]
  [∀ (v : InfinitePlace K) (wv : v.Extension L), ContinuousSMul v.Completion wv.val.Completion]

/-- The $K_{\infty}$-linear homeomorphism $K_{\infty}^{[L:K]} \cong L_{\infty}$. -/
noncomputable def piEquiv [Algebra K∞ L∞]
    [Pi.FiberwiseSMul (fun a : InfinitePlace L => a.comap (algebraMap K L)) Completion Completion] :
    (Fin (Module.finrank K L) → K∞) ≃L[K∞] L∞ :=
  have := (ContinuousLinearEquiv.piScalarPiComm Completion fun v _ ↦ v.Completion).symm.trans
    -- lift the equivalence K_v^d ≃[v.Completion] ∏ w ∣ v, L_w on fibers of comap
    (ContinuousLinearEquiv.piScalarPiCongrFiberwise
      fun v : InfinitePlace K ↦ (Completion.piEquiv L v).symm).symm
  this

instance instIsModuleTopology_fLT [Algebra K∞ L∞]
    [Pi.FiberwiseSMul (fun a => a.comap (algebraMap K L)) Completion Completion] :
    IsModuleTopology K∞ L∞ := .iso (piEquiv K L)

/-! Prove base change as a `L`-algebra homeomorphism. -/

-- First establish the map as an `L`-algebra isomorphism by lifting the established
-- equivalences for infinite completions of `K` and the product over all `w` lying above `v`
omit [∀ (v : InfinitePlace K) (wv : v.Extension L), Algebra v.Completion wv.val.Completion]
  [∀ (v : InfinitePlace K) (wv : v.Extension L), IsScalarTower K v.Completion wv.val.Completion]
  [∀ (v : InfinitePlace K) (wv : v.Extension L), ContinuousSMul v.Completion wv.val.Completion] in
open scoped Classical in
/-- The $L$-algebra isomorphism $L\otimes_K K_{\infty} \cong L_{\infty}$. -/
noncomputable def baseChangeAlgEquiv :
    L ⊗[K] K∞ ≃ₐ[L] L∞ :=
  letI (v : InfinitePlace K) (wv : v.Extension L) : Algebra v.Completion wv.val.Completion :=
    AbsoluteValue.Completion.algebraOfLiesOver v.val wv.val.val
  -- L ⊗ K_∞ ≃[K_∞] ∏ v, L ⊗ K_v
  Algebra.TensorProduct.piRight K L L Completion |>.trans
    -- lift the established equivalence L ⊗ K_v ≃[v.Completion] ∏ w ∣ v, L_w on fibers of comap
    (AlgEquiv.piCongrFiberwise
      (fun v : InfinitePlace K => (Completion.baseChangeEquiv L v).toAlgEquiv.symm)).symm

omit [∀ (v : InfinitePlace K) (wv : v.Extension L), Algebra v.Completion wv.val.Completion]
  [∀ (v : InfinitePlace K) (wv : v.Extension L), IsScalarTower K v.Completion wv.val.Completion]
  [∀ (v : InfinitePlace K) (wv : v.Extension L), ContinuousSMul v.Completion wv.val.Completion] in
theorem baseChangeAlgEquiv_tmul (l : L) (x : K∞) :
    baseChangeAlgEquiv K L (l ⊗ₜ[K] x) = algebraMap _ _ l * baseChange K L x := rfl

omit [∀ (v : InfinitePlace K) (wv : v.Extension L), Algebra v.Completion wv.val.Completion]
  [∀ (v : InfinitePlace K) (wv : v.Extension L), IsScalarTower K v.Completion wv.val.Completion]
  [∀ (v : InfinitePlace K) (wv : v.Extension L), ContinuousSMul v.Completion wv.val.Completion] in
open TensorProduct.AlgebraTensorModule in
instance : Module.Free K∞ (L ⊗[K] K∞) := by
  --  L ⊗ K_∞ ≃ₗ[K_∞] K_∞ ⊗ L
  let e₁ := (TensorProduct.RightActions.Algebra.TensorProduct.comm K K∞ L).toLinearEquiv.symm
  --  K_∞ ⊗ L ≃ₗ[K_∞] ∏ v, K_v ⊗ L
  let e₂ := finiteEquivPi K L K∞
  -- Compose to transfer freeness of ∏ v, K_v ⊗ L to L ⊗ K_∞
  exact Module.Free.of_equiv (e₁.trans e₂).symm

set_option backward.isDefEq.respectTransparency false in
/-- Take two arbitrary `Algebra K L∞` and `Algebra K∞ L∞` instances. Assume that
`Algebra K L∞` factors through (existing) `Algebra K L` and `Algebra L L∞`.
Assume further that `Algebra K∞ L∞` is determined by the fibers of restriction of infinite places
of `L` to `K` via (x • y) v = x (v.comap (algebraMap K L)) • y v. Then the `L` algebra base change
map is also linear in `K∞`. -/
instance [Algebra K∞ L∞]
    [Pi.FiberwiseSMul (fun a => a.comap (algebraMap K L)) Completion Completion] :
    IsBiscalar L K∞ (baseChangeAlgEquiv K L).toAlgHom where
  map_smul₁ l x := (InfiniteAdeleRing.baseChangeAlgEquiv K L).toAlgHom.map_smul_of_tower l x
  map_smul₂ a x := by
    induction x using TensorProduct.inductionOn with
    | tmul l r =>
        funext w
        have : w.val.LiesOver (w.comap (algebraMap K L)).val :=
          ⟨by simp [AbsoluteValue.under_def, InfinitePlace.comap]⟩
        -- specialise the instance families to `w`, which is not syntactically of the form `wv.val`
        let := ‹∀ (v : InfinitePlace K) (wv : v.Extension L),
          Algebra v.Completion wv.val.Completion›
          _ (w.toExtension K)
        have := ‹∀ (v : InfinitePlace K) (wv : v.Extension L),
          IsScalarTower K v.Completion wv.val.Completion› _ (w.toExtension K)
        have := ‹∀ (v : InfinitePlace K) (wv : v.Extension L),
          ContinuousSMul v.Completion wv.val.Completion› _ (w.toExtension K)
        erw [Pi.FiberwiseSMul.map_smul (fun a : InfinitePlace L => a.comap (algebraMap K L))
          Completion Completion a _ _ (w.toExtension K)]
        simp [baseChangeAlgEquiv_tmul, Algebra.smul_def,
          AbsoluteValue.Completion.algebraMap_apply_of_liesOver _ w.val, Completion.comapHom]
        ring
    | add x y _ _ => simp_all

-- `IsModuleTopology.continuousAlgEquivOfIsScalarTower` is then applicable in the same
-- way it was for `baseChangeEquiv` in `InfinitePlace.Completion`

/-- The canonical `L`-algebra homeomorphism from `L ⊗_K K_∞` to `L_∞` induced by the
`K`-algebra base change map `K_∞ → L_∞`. -/
noncomputable
def baseChangeEquiv [Algebra K∞ L∞]
    [Pi.FiberwiseSMul (fun a => a.comap (algebraMap K L)) Completion Completion] :
    L ⊗[K] K∞ ≃A[L] L∞ :=
  IsModuleTopology.continuousAlgEquivOfIsBiscalar K∞ (baseChangeAlgEquiv K L)

end NumberField.InfiniteAdeleRing
