/-
Copyright (c) 2024 Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Buzzard, Jonas Bayer, Mario Carneiro
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Geometry.Manifold.Algebra.LeftInvariantDerivation
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# The Global Langlands Conjectures for GL(n) over the rationals.

This code never fully worked because we didn't get as far as weights
at infinity. It has then since degraded (two major problems being the
bump to 4.29 and the introduction of the module system) and is now
probably worth very little.

## First sub-goal: definition of an automorphic form.

I've made the design decision of working with the functor
`Matrix.GeneralLinearGroup (Fin n)` as our implementation
of the `GL_n` functor. There's notation `GL (Fin n)` for this.

-/

suppress_compilation

@[expose] public section

open scoped Manifold
/- Next line is necessary while the manifold smoothness class is not extended to `ω`.
Later, replace with `open scoped ContDiff`. -/
local notation "∞" => (⊤ : ℕ∞)

namespace IsDedekindDomain

open scoped algebraMap

section

/-- The action of a Lie `R`-algebra on a Lie `R`-module, as an `R`-bilinear map. -/
@[simps!]
def bracketBilin (R L M) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M] :
    L →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ _ (Bracket.bracket)
    add_lie smul_lie lie_add lie_smul

attribute [ext] Bracket

open scoped TensorProduct

noncomputable instance instLieAlgebra'
  (S R A L : Type*) [CommRing S] [CommRing R] [CommRing A] [Algebra R A] [LieRing L]
    [LieAlgebra R L] [Algebra S A] [SMulCommClass R S A] :
    LieAlgebra S (A ⊗[R] L) where
  lie_smul a x y := by
    induction x using TensorProduct.inductionOn generalizing y
    · induction y using TensorProduct.inductionOn
      · simp [TensorProduct.smul_tmul']
      · simp_all
    · simp_all [add_lie]

variable (R A L M B : Type*)
variable [CommRing R] [CommRing A] [Ring B] [Algebra R A] [Algebra R B]

-- this broke after the bump to v4.31.0-rc1
attribute [local instance 100] LieRing.ofAssociativeRing
theorem diamond_fix :
    LieAlgebra.ExtendScalars.instBracketTensorProduct R A B B = Ring.instBracket := by
  ext x y
  conv_lhs => rw [← @bracketBilin_apply_apply R _ _ _ _]
  rw [← @bracketBilin_apply_apply R _ _ _ (_) (.ofAssociativeAlgebra) _ _ (_) (_) x y]
  rotate_left
  · exact @lieAlgebraSelfModule ..
  refine LinearMap.congr_fun₂ ?_ x y
  ext xa xb ya yb
  change @Bracket.bracket _ _ _ (xa ⊗ₜ[R] xb) (ya ⊗ₜ[R] yb) = _
  dsimp [Ring.lie_def]
  rw [TensorProduct.tmul_sub, mul_comm]
  -- proof used to end here
  norm_num
  symm
  simp [Ring.lie_def, mul_comm]


end

end IsDedekindDomain

namespace AutomorphicForm

open IsDedekindDomain
namespace GLn

open Manifold

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

-- this makes

-- variable (n : ℕ) in
-- #synth LieGroup 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)

--work

open Matrix

variable (n : ℕ)
variable (G : Type) [TopologicalSpace G] [Group G]
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ⊤ G]

attribute [local instance 100] LieRing.ofAssociativeRing
/-- The action of the Lie algebra of left-invariant derivations on a Lie group `G`
on smooth real-valued functions on `G`, viewed as a Lie algebra homomorphism. -/
def action :
    LeftInvariantDerivation 𝓘(ℝ, E) G →ₗ⁅ℝ⁆ (Module.End ℝ C^∞⟮𝓘(ℝ, E), G; ℝ⟯) where
  toFun l := Derivation.toLinearMap l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

open scoped TensorProduct

/-- Base change of a Lie module homomorphism `f : M →ₗ⁅R,L⁆ N` along a commutative
algebra `A` over `R`. -/
def LieModuleHom.baseChange
    (A : Type*) {R L M N : Type*}
    [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (f : M →ₗ⁅R,L⁆ N) : A ⊗[R] M →ₗ⁅A, A ⊗[R] L⁆ A ⊗[R] N where
      __ := (LinearMap.baseChange A f : A ⊗[R] M →ₗ[A] A ⊗[R] N)
      map_lie' := by
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom]
        intro x m
        induction x using TensorProduct.inductionOn
        · induction m using TensorProduct.inductionOn <;> simp_all
        · simp_all only [add_lie, map_add]

/-- Base change of a Lie algebra homomorphism `f : L →ₗ⁅R⁆ L'` along a commutative
algebra `A` over `R`. -/
def LieHom.baseChange
    (A : Type*) {R L L' : Type*}
    [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L']
    (f : L →ₗ⁅R⁆ L') : A ⊗[R] L →ₗ⁅A⁆ A ⊗[R] L' where
  __ := (LinearMap.baseChange A f : A ⊗[R] L →ₗ[A] A ⊗[R] L')
  map_lie' := by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom]
    intro x m
    induction x using TensorProduct.inductionOn
    · induction m using TensorProduct.inductionOn <;> simp_all
    · simp_all only [add_lie, map_add]

/-- Complexification of `AutomorphicForm.GLn.action`: the Lie action of the complexified Lie algebra
on the complexification of smooth real functions on `G`. -/
def actionTensorC :
    ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) G →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] (Module.End ℝ C^∞⟮𝓘(ℝ, E), G; ℝ⟯)) :=
  LieHom.baseChange _ (action _ _)

/-- Extension of `AutomorphicForm.GLn.actionTensorC` to the universal enveloping algebra of the
complexified Lie algebra. -/
def actionTensorCAlg :
  UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) G) →ₐ[ℂ]
    ℂ ⊗[ℝ] (Module.End ℝ C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℝ), ℝ⟯) := by
  have := actionTensorC G E; revert this
  convert ⇑(UniversalEnvelopingAlgebra.lift ℂ
    (L := ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) G)
    (A := ℂ ⊗[ℝ] (Module.End ℝ C^∞⟮𝓘(ℝ, E), G; ℝ⟯))) using 0
  congr
  · dsimp [LieAlgebra.ExtendScalars.instLieRing, LieRing.ofAssociativeRing]; congr
    apply diamond_fix
  · change HEq ({..} : LieAlgebra ..) (@LieAlgebra.mk _ _ _ (_) _ _)
    congr!
    -- broke after upgrade to module system
    dsimp [LieAlgebra.ExtendScalars.instLieRing, LieRing.ofAssociativeRing]; congr
    apply diamond_fix

/-- Variant of `actionTensorCAlg` whose codomain is the `ℂ`-linear endomorphisms
of the complexified function space. -/
def actionTensorCAlg' :
  UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) G) →ₐ[ℂ]
    Module.End ℂ (ℂ ⊗[ℝ] C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℝ), ℝ⟯) :=
  (LinearMap.tensorProductEnd ..).comp (actionTensorCAlg G E)

/-- Restriction of `actionTensorCAlg'` to the centre of the universal enveloping algebra. -/
def actionTensorCAlg'2 :
  Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ
    (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) G)) →ₐ[ℂ]
    Module.End ℂ (ℂ ⊗[ℝ] C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℝ), ℝ⟯) :=
  (actionTensorCAlg' G E).comp (SubalgebraClass.val _)

instance : Module ℝ C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℝ), ℝ⟯ := inferInstance
instance : Module ℂ C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯ := sorry

/-- The universal enveloping algebra over `ℂ` of the complexified Lie algebra of `G`. -/
def Alg := UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) G)
instance : Ring (Alg G E) := inferInstanceAs (Ring (UniversalEnvelopingAlgebra ..))
instance : Algebra ℂ (Alg G E) := inferInstanceAs (Algebra ℂ (UniversalEnvelopingAlgebra ..))

/-- The centre of the universal enveloping algebra `Alg G E`. -/
def Z : Type _ := Subalgebra.center ℂ (Alg G E)
instance : CommRing (Z G E) := (inferInstance : CommRing (Subalgebra.center ℂ (Alg G E)))
instance : AddCommGroup (Z G E) := inferInstanceAs (AddCommGroup (Subalgebra.center ..))
instance : Algebra ℂ (Z G E) := inferInstanceAs (Algebra ℂ (Subalgebra.center ..))

/-- The `ℂ`-algebra map from the centre of the universal enveloping algebra to
the endomorphism algebra of complex-valued smooth functions on `G`. -/
def actionTensorCAlg'3 : Z G E →ₐ[ℂ] Module.End ℂ C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯ := sorry


-- algebra needs to be done
-- Step 1: tensor up to ℂ
-- Step 2: induced action of univ env alg
-- Step 3: induced action of centre

variable {n : ℕ}
set_option backward.isDefEq.respectTransparency false in
/-- A function on `GL_n(𝔸_f) × GL_n(ℝ)` is smooth if it is continuous, locally constant
in the finite-adelic variable, and `C^∞` in the archimedean variable. -/
structure IsSmooth (f : GL (Fin n) (FiniteAdeleRing ℤ ℚ) × GL (Fin n) ℝ → ℂ) : Prop where
  continuous : Continuous f
  loc_cst (y : GL (Fin n) ℝ) :
    IsLocallyConstant (fun x ↦ f (x, y))
  smooth (x : GL (Fin n) (FiniteAdeleRing ℤ ℚ)) :
    ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, ℂ) ∞ (fun y ↦ f (x, y))

open Matrix

/-- An auxiliary "size" function on invertible real matrices used in the slowly
increasing condition; namely `tr(MMᵀ) + tr(M⁻¹(M⁻¹)ᵀ)`. -/
noncomputable abbrev s (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (M * Mᵀ).trace + (M⁻¹ * M⁻¹ᵀ).trace

/-- A function `f : GL_n(ℝ) → ℂ` is slowly increasing if there exist `C, N` such
that `‖f M‖ ≤ C · s(M)^N` for all `M`, where `s` is an auxiliary "size" function. -/
structure IsSlowlyIncreasing (f : GeneralLinearGroup (Fin n) ℝ → ℂ) : Prop where
  bounded_by : ∃ (C : ℝ) (N : ℕ),
    ∀ (M : GeneralLinearGroup (Fin n) ℝ),
    ‖f M‖ ≤ C * (s (M : Matrix (Fin n) (Fin n) ℝ)) ^ N

/-- A preweight for `GLₙ` is a continuous representation of the real orthogonal
group `O(n)` on a finite-dimensional complex vector space. -/
structure preweight (n : ℕ) where
  /-- The dimension of the underlying complex vector space. -/
  d : ℕ -- dimension
  /-- The continuous group homomorphism `O(n) → GLd(ℂ)` defining the representation. -/
  rho : orthogonalGroup (Fin n) ℝ →* GeneralLinearGroup (Fin d) ℂ
  rho_continuous: Continuous rho -- TODO -- should have used `→ₜ*`

open CategoryTheory

/-- The finite-dimensional `ℂ`-representation of `O(n)` associated to a preweight `w`. -/
noncomputable def preweight.fdRep (n : ℕ) (w : preweight n) :
    FDRep ℂ (orthogonalGroup (Fin n) ℝ) where
  V := FGModuleCat.of ℂ (Fin w.d → ℂ)
  ρ := {
    toFun := fun A ↦ .of <| FGModuleCat.ofHom {
      toFun := fun x ↦ (w.rho A).val *ᵥ x
      map_add' := fun _ _ ↦ Matrix.mulVec_add ..
      map_smul' := fun _ _ ↦ by simpa using Matrix.mulVec_smul .. }
    map_one' := by aesop
    map_mul' := fun _ _ ↦ by
      ext1
      simp only [_root_.map_mul, Units.val_mul, ← mulVec_mulVec, End.mul_asHom]
      rfl }

/-- A weight for `GLₙ`: a preweight whose associated `O(n)`-representation is simple. -/
structure Weight (n : ℕ) where
  /-- The underlying preweight, i.e. continuous representation of `O(n)`. -/
  w : preweight n
  isSimple : Simple w.fdRep

/-- Functoriality of `GLₘ`: a ring homomorphism `A →+* B` induces a group homomorphism
`GLₘ(A) →* GLₘ(B)` by applying it entrywise. -/
def _root_.RingHom.GL {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
  (m : Type*) [Fintype m] [DecidableEq m] :
  GL m A →* GL m B := Units.map <| (RingHom.mapMatrix φ).toMonoidHom

/-- The function `f : GL_n(𝔸_f) × GL_n(ℝ) → ℂ` is right-`U`-invariant in the
finite-adelic variable, where `U` is an open compact subgroup. -/
structure IsConstantOn (U : Subgroup (GL (Fin n) (FiniteAdeleRing ℤ ℚ)))
  (f : (GL (Fin n) (FiniteAdeleRing ℤ ℚ)) × (GL (Fin n) ℝ) → ℂ) : Prop where
  is_open : IsOpen U.carrier
  is_compact : IsCompact U.carrier
  finite_level (u : U.carrier) (x : GL (Fin n) (FiniteAdeleRing ℤ ℚ)) (y : GL (Fin n) ℝ) :
    f (x * u, y) = f (x, y)

/-- The annihilator of an element `a : M` in the module of `R`-linear maps `M →ₗ[R] N`:
those `f` with `f a = 0`. -/
def annihilator {R} [CommSemiring R]
    {M} [AddCommMonoid M] [Module R M]
    {N} [AddCommMonoid N] [Module R N]
    (a : M) : Submodule R (M →ₗ[R] N) :=
  Submodule.compatibleMaps (Submodule.span R {a}) ⊥

/-- Automorphic forms for GL_n/Q with weight ρ. -/
@[ext]
structure AutomorphicFormForGLnOverQ (n : ℕ) (ρ : Weight n) where
  /-- The underlying function `GL_n(𝔸_f) × GL_n(ℝ) → ℂ`. -/
  toFun : GL (Fin n) (FiniteAdeleRing ℤ ℚ) × GL (Fin n) ℝ → ℂ
  is_smooth : IsSmooth toFun
  is_periodic : ∀ (g : GL (Fin n) ℚ) (x : GL (Fin n) (FiniteAdeleRing ℤ ℚ)) (y : GL (Fin n) ℝ),
    toFun (RingHom.GL (algebraMap _ _) _ g * x, RingHom.GL (algebraMap _ _) _ g * y) = toFun (x, y)
  is_slowly_increasing (x : GL (Fin n) (FiniteAdeleRing ℤ ℚ)) :
    IsSlowlyIncreasing (fun y ↦ toFun (x, y))
  has_finite_level : ∃ U, IsConstantOn U toFun
  -- is_finite_cod (x : GL (Fin n) (FiniteAdeleRing ℤ ℚ)) :
  --   haveI f : C^∞⟮𝓘(ℝ, _), _; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨fun y ↦ toFun (x, y), is_smooth.smooth x⟩
  --   let m := (actionTensorCAlg'3 (GL (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)).toLinearMap
  --   let i : HasQuotient ((Z (GL (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)))
  --       (Submodule ℂ (Z (GL (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ))) :=
  --     inferInstance
  --   let bar : Submodule ℂ _ := (annihilator f).comap m
  --   -- fails in 4.29
  --   --let foo := (Z (GL (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ) ⧸ bar)
  --   --FiniteDimensional ℂ (Z (GL (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ) ⧸ (annihilator f).comap m)
  --   sorry
  -- missing: invariance under compact open subgroup
  -- missing: infinite part has a weight

namespace AutomorphicFormForGLnOverQ

-- not entirely sure what I'm doing here. Is it as simple as this?
-- attribute [coe] toFun
variable (n : ℕ) (ρ : Weight n) in
instance : CoeFun (AutomorphicFormForGLnOverQ n ρ) (fun _ ↦ (GL (Fin n) (FiniteAdeleRing ℤ ℚ)) ×
      (GL (Fin n) ℝ) → ℂ) :=
  ⟨toFun⟩

end AutomorphicFormForGLnOverQ

end GLn

end AutomorphicForm
