/-
Copyright (c) 2025 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang, Kevin Buzzard, Pietro Monticone, David Renshaw
-/
module

public import FLT.Patching.Ultraproduct
public import FLT.Patching.Utils.AdicTopology
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.FractionalIdeal.Basic
public import Mathlib.Topology.Algebra.Ring.Compact
import FLT.Patching.Utils.InverseLimit
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation

/-!
# The patching module

The patching module attached to a family of `R i`-modules `M i` of uniformly
bounded rank: the ultraproduct of the truncations `M i / I^k M i` along a
non-principal ultrafilter, viewed as a module over the patching algebra.
-/

@[expose] public section

local notation "Ann" => Module.annihilator

attribute [local instance] Module.quotientAnnihilator

section

open Submodule

variable {ι : Type*} (R : Type*) (M : ι → Type*) [CommRing R]
variable [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (F : Ultrafilter ι)

/-- A family of `R`-modules `M i` has uniformly bounded rank if there exists a single bound
`n : ℕ` such that for every `i`, the rank of `M i` over `R / Ann (M i)` is less than `n`. -/
class Module.UniformlyBoundedRank : Prop where
  cond : ∃ n : ℕ, ∀ i, Module.rank (R ⧸ Ann R (M i)) (M i) < n

variable [Module.UniformlyBoundedRank R M]

/-- A choice of uniform bound on the ranks of the modules `M i`. -/
noncomputable
def Module.UniformlyBoundedRank.bound : ℕ :=
  Module.UniformlyBoundedRank.cond (R := R) (M := M).choose

lemma Module.UniformlyBoundedRank.rank_lt_bound (i) :
    Module.rank (R ⧸ Ann R (M i)) (M i) < bound R M :=
  Module.UniformlyBoundedRank.cond (R := R) (M := M).choose_spec i

lemma Module.UniformlyBoundedRank.finrank_lt_bound (i) :
    Module.finrank (R ⧸ Ann R (M i)) (M i) < bound R M :=
  finrank_lt_of_rank_lt (rank_lt_bound R M i)

variable [∀ i, Module.Free (R ⧸ Ann R (M i)) (M i)]

instance (i) : Module.Finite (R ⧸ Ann R (M i)) (M i) :=
  Module.finite_of_rank_eq_nat (Cardinal.cast_toNat_of_lt_aleph0
    ((Module.UniformlyBoundedRank.rank_lt_bound R M i).trans Cardinal.natCast_lt_aleph0)).symm

instance (i) : Module.Finite R (M i) := Module.Finite.trans (R ⧸ Ann R (M i)) (M i)

lemma Module.UniformlyBoundedRank.exists_finsupp_surjective (i) :
    ∃ f : ((Fin (bound R M)) →₀ R) →ₗ[R] M i, Function.Surjective f := by
  cases subsingleton_or_nontrivial (M i)
  · refine ⟨0, fun x ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have : Nontrivial (R ⧸ Ann R (M i)) := by
    rw [Ideal.Quotient.nontrivial_iff, ne_eq, ← annihilator_top, Submodule.annihilator_eq_top_iff]
    exact top_ne_bot
  refine ⟨((Module.Free.chooseBasis (R ⧸ Ann R (M i))
    (M i)).repr.symm.restrictScalars R).toLinearMap ∘ₗ ?_, ?_⟩
  · refine Finsupp.mapRange.linearMap (Algebra.linearMap R (R ⧸ Ann R (M i))) ∘ₗ
      Finsupp.lcomapDomain ?_ ?_
    · exact fun x ↦ Fin.castLE
        (by rw [← finrank_eq_card_chooseBasisIndex]; exact (finrank_lt_bound R M i).le)
        (Fintype.equivFin _ x)
    · exact (Fin.castLE_injective _).comp (Fintype.equivFin _).injective
  · simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, EquivLike.comp_surjective]
    refine (Finsupp.mapRange_surjective _ (map_zero _) Ideal.Quotient.mk_surjective).comp ?_
    exact Finsupp.comapDomain_surjective
      ((Fin.castLE_injective _).comp (Fintype.equivFin _).injective)

lemma Module.UniformlyBoundedRank.finite_quotient_smul (i) (I : Ideal R) [Finite (R ⧸ I)] :
    Finite (M i ⧸ (I • ⊤ : Submodule R (M i))) := by
  obtain ⟨f, hf⟩ := exists_finsupp_surjective R M i
  let f' : (Fin (bound R M) → R ⧸ I) →ₗ[R] M i ⧸ (I • ⊤ : Submodule R (M i)) :=
    Pi.liftQuotientₗ (f ∘ₗ (Finsupp.linearEquivFunOnFinite _ _ _).symm.toLinearMap) _
  have hf' : Function.Surjective f' :=
    Pi.liftQuotientₗ_surjective _ _ (hf.comp (LinearEquiv.surjective _))
  exact _root_.Finite.of_surjective _ hf'

lemma Module.UniformlyBoundedRank.card_quotient_le (i) (I : Ideal R) [Finite (R ⧸ I)] :
    Nat.card (M i ⧸ (I • ⊤ : Submodule R (M i))) ≤ (Nat.card (R ⧸ I)) ^ bound R M := by
  obtain ⟨f, hf⟩ := exists_finsupp_surjective R M i
  let f' : (Fin (bound R M) → R ⧸ I) →ₗ[R] M i ⧸ (I • ⊤ : Submodule R (M i)) :=
    Pi.liftQuotientₗ (f ∘ₗ (Finsupp.linearEquivFunOnFinite _ _ _).symm.toLinearMap) _
  have hf' : Function.Surjective f' :=
    Pi.liftQuotientₗ_surjective _ _ (hf.comp (LinearEquiv.surjective _))
  refine (Nat.card_le_card_of_surjective _ hf').trans_eq ?_
  cases nonempty_fintype (R ⧸ I)
  simp

lemma Module.UniformlyBoundedRank.exists_rank :
    ∃ n : ℕ, ∀ᶠ i in F, Nonempty (M i ≃ₗ[R] Fin n → R ⧸ Ann R (M i)) := by
  let n := bound R M
  suffices ∃ i : Fin (n + 1), ∀ᶠ j in F, Nonempty (M j ≃ₗ[R] Fin i → R ⧸ Ann R (M j)) by
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hi⟩
  rw [← Ultrafilter.eventually_exists_iff]
  refine .of_forall fun i ↦ ?_
  cases subsingleton_or_nontrivial (M i)
  · exact ⟨⟨0, Nat.zero_lt_succ n⟩, instNonemptyOfInhabited⟩
  have : Nontrivial (R ⧸ Ann R (M i)) := by
    rw [Ideal.Quotient.nontrivial_iff, ne_eq, ← annihilator_top, Submodule.annihilator_eq_top_iff]
    exact top_ne_bot
  refine ⟨⟨_,(Module.finrank_lt_of_rank_lt (rank_lt_bound R M i)).trans_le n.le_succ⟩, ⟨?_⟩⟩
  refine (Module.Free.chooseBasis (R ⧸ Ann R (M i)) (M i)).repr.restrictScalars R ≪≫ₗ ?_
  refine Finsupp.linearEquivFunOnFinite _ _ _ ≪≫ₗ ?_
  refine LinearEquiv.funCongrLeft R (R ⧸ Ann R (M i)) (Fintype.equivOfCardEq ?_)
  simp [Module.finrank_eq_card_chooseBasisIndex]

/-- An ultrafilter-eventually attained common rank, assuming that `M i` is free
over `R / Ann (M i)` and the `M i` have uniformly bounded rank. This is a natural number `n` such
that `F`-eventually `M i ≃ₗ[R] Fin n → R / Ann (M i)`. -/
noncomputable
def Module.UniformlyBoundedRank.rank : ℕ := (exists_rank R M F).choose

lemma Module.UniformlyBoundedRank.rank_spec :
    ∀ᶠ i in F, Nonempty (M i ≃ₗ[R] Fin (rank R M F) → R ⧸ Ann R (M i)) :=
  (exists_rank R M F).choose_spec

/-- For each `i`, an `R`-linear map from `Fin (rank R M F) → R` to `M i`, surjective on
the `F`-eventual set. -/
noncomputable
def Module.UniformlyBoundedRank.linearMap (i) :
    (Fin (rank R M F) → R) →ₗ[R] M i :=
  letI := Classical.propDecidable
  if h : Nonempty (M i ≃ₗ[R] Fin (rank R M F) → R ⧸ Ann R (M i)) then
    h.some.symm.toLinearMap ∘ₗ ((Algebra.linearMap _ _).compLeft (Fin (rank R M F)))
  else 0

lemma Module.UniformlyBoundedRank.linearMap_surjective :
    ∀ᶠ i in F, Function.Surjective (linearMap R M F i) := by
  filter_upwards [rank_spec R M F] with i hi
  rw [linearMap, dite_eq_left hi]
  exact hi.some.symm.surjective.comp
    (Function.Surjective.comp_left Ideal.Quotient.mk_surjective)

lemma Module.UniformlyBoundedRank.linearMap_eq_zero :
    ∀ᶠ i in F, ∀ x, linearMap R M F i x = 0 ↔ ∀ j, x j ∈ Ann R (M i) := by
  filter_upwards [rank_spec R M F] with i hi x
  rw [linearMap, dite_eq_left hi]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    EmbeddingLike.map_eq_zero_iff, funext_iff]
  apply forall_congr' fun j ↦ ?_
  simp [Ideal.Quotient.eq_zero_iff_mem]

end

section topological_ring

variable (R : Type*) [TopologicalSpace R] [CommRing R] [IsTopologicalRing R]
variable [CompactSpace R] {ι : Type*}

set_option autoImplicit false

open Filter

variable (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
variable (F : Ultrafilter ι)


/-- The `α`-th component of the patching module associated to (i) a family of modules `M i`
over a commutative ring `R`, (ii) an ultrafilter on the index set for the `M i` and (iii)
an ideal of `R`. This is the ultraproduct of `M i / α • M i` along the ultrafilter `F`. -/
abbrev PatchingModule.Component (α : Ideal R) :=
  UltraProduct (fun i ↦ M i ⧸ (α • ⊤ : Submodule R (M i))) F

variable (M₀ : Type*) [AddCommGroup M₀] [Module R M₀]

open Submodule
/-- A family of linear maps `f i : M₀ →ₗ[R] M i` lifts to a linear map
`M₀ / α • M₀ → Component α`. -/
def PatchingModule.liftComponent (α : Ideal R) (f : ∀ i, M₀ →ₗ[R] M i) :
    M₀ ⧸ (α • ⊤ : Submodule R M₀) →ₗ[R] Component R M F α :=
  (UltraProduct.πₗ (fun _ ↦ R) _ _).restrictScalars R ∘ₗ LinearMap.pi fun i ↦
    mapQ _ _ (f i) (by
    rw [← Submodule.map_le_iff_le_comap, map_smul'']
    exact Submodule.smul_mono le_rfl le_top)

/-- The set of open ideals of a topological ring `R`. -/
def OpenIdeals : Type _ := { α : Ideal R // IsOpen (X := R) α }

instance : SemilatticeInf (OpenIdeals R) :=
  Subtype.semilatticeInf fun _ _ ↦ IsOpen.inter

instance : OrderTop (OpenIdeals R) :=
  Subtype.orderTop isOpen_univ

/-- The transition linear map between components for ideals `α ≤ β`:
`Component α → Component β`. -/
abbrev PatchingModule.componentMap {α β : Ideal R} (h : α ≤ β) :
    Component R M F α →ₗ[R] Component R M F β :=
  UltraProduct.map (R := fun _ ↦ R)
    (M := (fun i ↦ M i ⧸ (α • ⊤ : Submodule R (M i))))
    (N := (fun i ↦ M i ⧸ (β • ⊤ : Submodule R (M i)))) F
    (fun _ ↦ Submodule.mapQ _ _ LinearMap.id
    (Submodule.smul_mono h le_rfl))

attribute [-instance] instIsScalarTowerUltraProduct in
-- needs investigation why this instance slows everything
/-- The patching module as a submodule of the product of components: those families
compatible with the transition maps as `α ≤ β` ranges over open ideals.
This is just an explicit construction of the patching module (a projective limit of components)
as a subset of a product of components. -/
def PatchingModule.submodule : Submodule (ι → R) (Π α : OpenIdeals R, Component R M F α.val) where
  carrier := { x | ∀ (α β : OpenIdeals R) (h : α ≤ β), componentMap R M F h (x α) = x β }
  add_mem' {v w} hv hw α β h := by
    dsimp at *
    simp only [map_add, hv α β h, hw α β h]
  zero_mem' := by simp
  smul_mem' c {v} hv α β h := by
    dsimp at *
    simp only [LinearMap.map_smul_of_tower, hv α β h]

omit [IsTopologicalRing R] [CompactSpace R] in
lemma PatchingModule.isClosed_submodule :
    IsClosed (X := Π α : OpenIdeals R, Component R M F α.val) (submodule R M F) := by
  have (α β : OpenIdeals R) (h : α ≤ β) :
      IsClosed { v : Π α : OpenIdeals R, Component R M F α.val |
        componentMap R M F h (v α) = v β } := by
    exact isClosed_eq (by continuity) (by continuity)
  convert isClosed_iInter fun j ↦ isClosed_iInter fun k ↦ isClosed_iInter (this j k)
  ext; simp; rfl

/-- The patching module for a family `M i` of modules over a commutative topological ring `R`. This
is an inverse limit over `α` of ultraproducts of `M i / α • M i` along the ultrafilter `F`,
where `α` ranges over open ideals of `R`. -/
def PatchingModule : Type _ := PatchingModule.submodule R M F

instance : AddCommGroup (PatchingModule R M F) :=
  inferInstanceAs (AddCommGroup (PatchingModule.submodule R M F))

instance : Module (ι → R) (PatchingModule R M F) :=
  inferInstanceAs (Module (ι → R) (PatchingModule.submodule R M F))

instance : Module R (PatchingModule R M F) :=
  inferInstanceAs (Module R (PatchingModule.submodule R M F))

omit [IsTopologicalRing R] [CompactSpace R] in
@[simp]
lemma PatchingModule.smul_apply (r : R) (x : PatchingModule R M F) (α) :
  (r • x).val α = r • x.val α := rfl

instance : IsScalarTower R (ι → R) (PatchingModule R M F) :=
  inferInstanceAs (IsScalarTower R (ι → R) (PatchingModule.submodule R M F))

instance : TopologicalSpace (PatchingModule R M F) :=
  inferInstanceAs (TopologicalSpace (PatchingModule.submodule R M F))

instance : IsTopologicalAddGroup (PatchingModule R M F) :=
  inferInstanceAs (IsTopologicalAddGroup (PatchingModule.submodule R M F))

instance (α : OpenIdeals R) : ContinuousSMul R (PatchingModule.Component R M F α.val) := by
  refine ContinuousSMul.of_nhds_zero (by simp) ?_ (by simp)
  intro x
  obtain ⟨x, rfl⟩ := UltraProduct.πₗ_surjective (fun _ ↦ R) x
  simp only [← LinearMap.map_smul_of_tower, nhds_discrete, pure_zero, tendsto_zero,
    UltraProduct.πₗ_eq_zero, Pi.smul_apply]
  refine eventually_of_mem (α.property.mem_nhds (zero_mem _)) fun a ha ↦ .of_forall fun i ↦ ?_
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (x i)
  rw [← hx, ← Quotient.mk_smul, Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul ha trivial

instance : ContinuousSMul R (PatchingModule R M F) :=
  ContinuousSMul.induced ((PatchingModule.submodule R M F).restrictScalars R).subtype

instance : TotallyDisconnectedSpace (PatchingModule R M F) :=
  Subtype.totallyDisconnectedSpace

instance : T2Space (PatchingModule R M F) :=
  inferInstanceAs (T2Space (PatchingModule.submodule R M F))

-- instance : CompactSpace (PatchingModule R M F) :=
--   (IsClosed.isClosedEmbedding_subtypeVal (PatchingModule.isClosed_submodule R M F)).compactSpace

/-- The projection from the patching module onto its `α`-th component, for an open
ideal `α` of `R`. -/
def PatchingModule.π (α : OpenIdeals R) :
    PatchingModule R M F →ₗ[ι → R] PatchingModule.Component R M F α.val :=
  (LinearMap.proj α) ∘ₗ (PatchingModule.submodule R M F).subtype

/-- Auxiliary linear map from indexed sequences of representatives to the product of
components, used to construct `PatchingModule.incl`. -/
def PatchingModule.ofPi :
    (OpenIdeals R → Π i, M i) →ₗ[OpenIdeals R → ι → R]
      Π α : OpenIdeals R, Component R M F α.val :=
  LinearMap.piMap' fun _ ↦ UltraProduct.πₗ _ _ _ ∘ₗ LinearMap.piMap' fun _ ↦ Submodule.mkQ _

omit [IsTopologicalRing R] [CompactSpace R] in
@[simp]
lemma PatchingModule.ofPi_apply (x α) :
    ofPi R M F x α = UltraProduct.πₗ (fun _ ↦ R) _ _ fun i ↦ Submodule.Quotient.mk (x α i) := rfl

omit [IsTopologicalRing R] [CompactSpace R] in
variable {R M F} in
lemma PatchingModule.ofPi_surjective :
    Function.Surjective (ofPi R M F) := by
  intro x
  choose y hy using fun a ↦ UltraProduct.πₗ_surjective (fun _ ↦ R) (x a)
  choose z hz using fun i j ↦ Submodule.Quotient.mk_surjective _ (y i j)
  exact ⟨z, by ext; simp [← hy, ← hz]⟩

/-- The natural `(ι → R)`-linear map `∏ i, M i → PatchingModule R M F`. -/
def PatchingModule.incl :
    (Π i, M i) →ₗ[ι → R] PatchingModule R M F :=
  LinearMap.codRestrict (PatchingModule.submodule R M F)
    ((ofPi R M F).restrictScalars _ ∘ₗ LinearMap.pi fun _ ↦ .id) <| by
  intro v α β h
  rfl

omit [IsTopologicalRing R] [CompactSpace R] in
@[simp]
lemma PatchingModule.incl_apply (x) (α) :
    (PatchingModule.incl R M F x).val α =
    UltraProduct.πₗ (fun _ ↦ R) (fun i ↦ M i ⧸ (α.val • ⊤ : Submodule R (M i))) F
      (fun i ↦ Submodule.Quotient.mk (x i)) := rfl

open Module.UniformlyBoundedRank in
instance {α : OpenIdeals R} [Module.UniformlyBoundedRank R M]
    [∀ i, Module.Free (R ⧸ Ann R (M i)) (M i)] :
    Finite (PatchingModule.Component R M F α.val) := by
  let M₁ := fun i ↦ M i ⧸ (α.val • ⊤ : Submodule R (M i))
  have : Finite (R ⧸ α.val) := AddSubgroup.quotient_finite_of_isOpen _ α.property
  have H₁ := UltraProduct.exists_bijective_of_bddAbove_card (R₀ := R ⧸ α.val) (M := M₁)
    F (Nat.card (R ⧸ α.val) ^ bound R M).succ
    (.of_forall fun i ↦ ⟨Module.UniformlyBoundedRank.finite_quotient_smul R M i α.val,
      (Module.UniformlyBoundedRank.card_quotient_le R M i α.val).trans_lt (Nat.lt_succ_self _)⟩)
  obtain ⟨i, -, hi⟩ := H₁.exists
  have := Module.UniformlyBoundedRank.finite_quotient_smul R M i α.val
  exact (LinearEquiv.ofBijective _ hi).finite_iff.mp inferInstance

variable {M}

section Functorial

variable {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
variable {N' : ι → Type*} [∀ i, AddCommGroup (N' i)] [∀ i, Module R (N' i)]
variable (f : ∀ i, M i →ₗ[R] N i) (g : ∀ i, N i →ₗ[R] N' i)

/-- Functoriality of `PatchingModule.Component` in the family of modules: a family of linear
maps `f i : M i →ₗ[R] N i` induces a map between the `α`-th components. -/
abbrev PatchingModule.componentMapModule (α : Ideal R) :
    Component R M F α →ₗ[ι → R] Component R N F α :=
  UltraProduct.map (R := fun _ ↦ R)
    (M := (fun i ↦ M i ⧸ (α • ⊤ : Submodule R (M i))))
    (N := (fun i ↦ N i ⧸ (α • ⊤ : Submodule R (N i)))) F
    (fun _ ↦ Submodule.mapQ _ _ (f _) (by
      simp only [← Submodule.map_le_iff_le_comap, map_smul'', Submodule.map_top]
      exact Submodule.smul_mono le_rfl le_top))

omit [TopologicalSpace R]
  [IsTopologicalRing R]
  [CompactSpace R] in
lemma PatchingModule.componentMapModule_surjective
    (hf : ∀ i, Function.Surjective (f i)) (α : Ideal R) :
    Function.Surjective (componentMapModule R F f α) := by
  apply UltraProduct.map_surjective
  intro i
  rw [← LinearMap.range_eq_top, Submodule.mapQ, Submodule.range_liftQ, LinearMap.range_eq_top]
  exact (Submodule.mkQ_surjective _).comp (hf _)

/-- Functoriality of `PatchingModule` in the family of modules. -/
def PatchingModule.map :
    PatchingModule R M F →ₗ[ι → R] PatchingModule R N F :=
  LinearMap.restrict (p := submodule R M F) (q := submodule R N F)
    ((LinearMap.piMap' fun α : OpenIdeals R ↦
      componentMapModule R F f α.val).restrictScalars (ι → R))
    (fun x hx α β h ↦ by
      obtain ⟨a, ha⟩ := UltraProduct.πₗ_surjective (fun _ ↦ R) (x α)
      simp only [LinearMap.coe_restrictScalars, LinearMap.piMap'_apply,
        ← hx α β h, ← ha, UltraProduct.map_πₗ, LinearMap.coe_restrictScalars,
        UltraProduct.πₗ_eq_iff]
      filter_upwards with i
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Submodule.mapQ_comp,
        ← Submodule.mapQ_comp]
      rfl)

omit [IsTopologicalRing R] [CompactSpace R] in
@[simp]
lemma PatchingModule.map_apply (x : PatchingModule R M F) (α) :
    (map R F f x).val α = componentMapModule R F f α.val (x.val α) := rfl

omit [IsTopologicalRing R] [CompactSpace R] in
lemma PatchingModule.map_comp_apply (x) :
    map R F (fun i ↦ g i ∘ₗ f i) x = map R F g (map R F f x) := by
  refine Subtype.ext (funext fun α ↦ ?_)
  obtain ⟨y, hy⟩ := ofPi_surjective x.val
  simp [← hy]

omit [IsTopologicalRing R] [CompactSpace R] in
lemma PatchingModule.map_comp :
    map R F (fun i ↦ g i ∘ₗ f i) = map R F g ∘ₗ map R F f :=
  LinearMap.ext (map_comp_apply R F f g)

omit [IsTopologicalRing R] [CompactSpace R] in
@[simp]
lemma PatchingModule.map_id :
    map R F (fun i ↦ .id (M := M i)) = .id := by
  ext x
  refine Subtype.ext (funext fun α ↦ ?_)
  obtain ⟨y, hy⟩ := UltraProduct.πₗ_surjective (fun _ ↦ R) (x.val α)
  simp [← hy]

/-- A family of linear equivalences `M i ≃ₗ[R] N i` lifts to a linear equivalence between
the corresponding patching modules. -/
@[simps! apply symm_apply]
def PatchingModule.mapEquiv (f : ∀ i, M i ≃ₗ[R] N i) :
    PatchingModule R M F ≃ₗ[ι → R] PatchingModule R N F where
  __ := map R F fun i ↦ (f i).toLinearMap
  invFun := map R F fun i ↦ (f i).symm.toLinearMap
  left_inv x := by simp [← map_comp_apply]
  right_inv x := by simp [← map_comp_apply]

set_option backward.isDefEq.respectTransparency.types false in
open IsLocalRing in
lemma PatchingModule.map_surjective
    [IsLocalRing R] [IsAdicTopology R]
    [Module.UniformlyBoundedRank R M]
    [∀ i, Module.Free (R ⧸ Ann R (M i)) (M i)]
    (hf : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (map R F f) := by
  intro x
  let s (α : OpenIdeals R) : Set (Component R M F α.val) :=
    componentMapModule R F f α.val ⁻¹' {x.val α}
  let fs (α β) (h : α ≤ β) (a : s α) : s β :=
    ⟨componentMap R M F h a.val, by
      obtain ⟨a, ha⟩ := a
      obtain ⟨a, rfl⟩ := UltraProduct.πₗ_surjective (fun _ ↦ R) a
      simp only [LinearMap.coe_restrictScalars, Set.mem_preimage, Set.mem_singleton_iff, s] at ha ⊢
      rw [← x.property _ _ h, ← ha]
      simp only [UltraProduct.map_πₗ, LinearMap.coe_restrictScalars, UltraProduct.πₗ_eq_iff]
      filter_upwards with i
      obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (a i)
      simp only [← hb, mapQ_apply, LinearMap.id_coe, id_eq]⟩
  have (α : OpenIdeals R) : Nonempty (s α) := by
    simp only [nonempty_subtype, Set.mem_preimage, Set.mem_singleton_iff, s]
    exact PatchingModule.componentMapModule_surjective R F f hf α.val (x.val α)
  obtain ⟨v, hv⟩ := nonempty_inverseLimit_of_finite (s ·) fs (by
      intro i
      ext ⟨a, ha⟩
      obtain ⟨a, rfl⟩ := UltraProduct.πₗ_surjective (fun _ ↦ R) a
      simp only [LinearMap.coe_restrictScalars, mapQ_id,
        UltraProduct.map_πₗ, LinearMap.id_coe, id_eq, fs]) (by
      intro i j k hij hjk
      ext ⟨a, ha⟩
      obtain ⟨a, rfl⟩ := UltraProduct.πₗ_surjective (fun _ ↦ R) a
      simp only [Function.comp_apply, LinearMap.coe_restrictScalars,
        UltraProduct.map_πₗ, UltraProduct.πₗ_eq_iff, fs]
      filter_upwards with i
      obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (a i)
      simp only [← hb, mapQ_apply, LinearMap.id_coe, id_eq])
    (l := fun k ↦ ⟨maximalIdeal R ^ k, isOpen_maximalIdeal_pow'' R k⟩)
    (fun i j ↦ Ideal.pow_le_pow_right)
    (fun α ↦ have : Finite (R ⧸ α.val) := AddSubgroup.quotient_finite_of_isOpen _ α.property
      exists_maximalIdeal_pow_le_of_isArtinianRing_quotient _)
  refine ⟨⟨fun i ↦ (v i).val, fun α β h ↦ congr_arg Subtype.val (hv α β h)⟩, ?_⟩
  refine Subtype.ext (funext fun α ↦ ?_)
  have : _ = _ := (v α).property
  simpa using this

end Functorial

/-- The natural map from a fixed module `M` to the patching module of the constant family
`fun _ ↦ M`. -/
def PatchingModule.toConst (M) [AddCommGroup M] [Module R M] :
    M →ₗ[R] PatchingModule R (fun _ ↦ M) F :=
  (incl R (fun _ ↦ M) F).restrictScalars R ∘ₗ .pi fun _ ↦ .id

lemma PatchingModule.toConst_surjective (M) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Function.Surjective (toConst R F M) := by
  let := moduleTopology R M
  have : IsModuleTopology R M := ⟨rfl⟩
  have : CompactSpace M := IsModuleTopology.compactSpace R M
  have H : Continuous (toConst R F M) := by
    exact IsModuleTopology.continuous_of_linearMap _
  suffices DenseRange (toConst R F M) by
    rw [← Set.range_eq_univ, ← this.closure_eq,
      (isCompact_range H).isClosed.closure_eq]
  refine denseRange_inverseLimit (ι := OpenIdeals R) _ _
    (fun _ _ _ ↦ continuous_of_discreteTopology) _
    fun α ↦ denseRange_discrete.mpr ?_
  suffices Function.Surjective (liftComponent R (fun _ ↦ M) F M _ (fun _ ↦ .id)) by
    exact this.comp (Submodule.Quotient.mk_surjective _)
  have : Finite (M ⧸ (α.val • ⊤ : Submodule R M)) := by
    have : Finite (R ⧸ α.val) := AddSubgroup.quotient_finite_of_isOpen _ α.property
    have : Module.Finite (R ⧸ α.val) (M ⧸ (α.val • ⊤ : Submodule R M)) :=
      .of_restrictScalars_finite R _ _
    exact Module.finite_of_finite (R ⧸ α.val)
  apply UltraProduct.surjective_of_eventually_surjective
  filter_upwards with i
  rw [← LinearMap.range_eq_top, mapQ, range_liftQ, LinearMap.range_eq_top]
  exact Submodule.mkQ_surjective _

set_option backward.isDefEq.respectTransparency false in
/-- For a finitely generated module `M` over a complete local Noetherian Hausdorff ring,
the canonical isomorphism from `M` to the patching module of the constant family `fun _ ↦ M`. -/
noncomputable
def PatchingModule.constEquiv [IsLocalRing R] [T2Space R] [IsNoetherianRing R]
    (M) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    M ≃ₗ[R] PatchingModule R (fun _ ↦ M) F := by
  refine .ofBijective (toConst R F M) ⟨?_, toConst_surjective R F M⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  have : ∀ α : OpenIdeals R, a ∈ α.val • (⊤ : Submodule R M) := by
    simpa [toConst, incl_apply] using congr_fun (congr_arg Subtype.val ha)
  rw [← Submodule.mem_bot (R := R), ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top, Submodule.mem_iInf]
  intro i
  exact this ⟨_, IsLocalRing.isOpen_maximalIdeal_pow R i⟩

variable (M)

/-- A family of modules `M i` is a patching system along the filter `F` if for every open
ideal `α ⊆ R`, the annihilator `Ann (M i)` is `F`-eventually contained in `α`. -/
class IsPatchingSystem (F : Filter ι) : Prop where
  cond : ∀ α : Ideal R, IsOpen (X := R) α → ∀ᶠ i in F, Ann R (M i) ≤ α

variable [∀ i, Module.Free (R ⧸ Ann R (M i)) (M i)]
variable [Module.UniformlyBoundedRank R M] [IsPatchingSystem R M F]

open Module.UniformlyBoundedRank

/-- The induced linear map from `Fin (rank R M F) → R/α` to `M i / α • M i` for a patching
system, when the `M i` have uniformly bounded rank. -/
noncomputable
def IsPatchingSystem.linearMap (α : Ideal R) (i) :
    (Fin (rank R M F) → R ⧸ α) →ₗ[R] M i ⧸ (α • ⊤ : Submodule R (M i)) :=
  Pi.liftQuotientₗ (Module.UniformlyBoundedRank.linearMap R M F i) _

omit [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [IsPatchingSystem R M F] in
lemma IsPatchingSystem.linearMap_compLeft (α : Ideal R) (i) (x) :
    linearMap R M F α i ((Algebra.linearMap R (R ⧸ α)).compLeft _ x) =
      Submodule.Quotient.mk (Module.UniformlyBoundedRank.linearMap R M F i x) := by
  simp [linearMap, LinearMap.quotKerEquivOfSurjective, LinearEquiv.ofTop_symm_apply,
    Pi.liftQuotientₗ]

omit [IsTopologicalRing R] [CompactSpace R] in
lemma IsPatchingSystem.linearMap_bijective (α : Ideal R) (hα : IsOpen (X := R) α) :
    ∀ᶠ i in F, Function.Bijective (linearMap R M F α i) := by
  filter_upwards [linearMap_surjective R M F,
    linearMap_eq_zero R M F,
    IsPatchingSystem.cond (M := M) (F := F) α hα] with i h₁ h₂ h₃
  refine Pi.liftQuotientₗ_bijective _ _ h₁ fun x hx ↦ ?_
  simpa [funext_iff, Ideal.Quotient.eq_zero_iff_mem] using fun i ↦ h₃ ((h₂ _).mp hx i)

/-- For a patching system, each component is isomorphic to a power of `R / α` of size
`rank R M F`. -/
noncomputable
def PatchingModule.equivComponent (α : Ideal R) (hα : IsOpen (X := R) α) :
    (Fin (rank R M F) → R ⧸ α) ≃ₗ[R] Component R M F α :=
  haveI : Finite (R ⧸ α) := AddSubgroup.quotient_finite_of_isOpen _ hα
  LinearEquiv.ofBijective _ (UltraProduct.bijective_of_eventually_bijective
    (IsPatchingSystem.linearMap R M F α) F
    (IsPatchingSystem.linearMap_bijective R M F α hα))

/-- The canonical map `R^(rank R M F) → PatchingModule R M F` for a patching system,
assembled from the component-wise isomorphisms. -/
noncomputable
def PatchingModule.mapOfIsPatchingSystem :
    (Fin (rank R M F) → R) →ₗ[R] PatchingModule R M F :=
  LinearMap.codRestrict
    ((submodule R M F).restrictScalars R)
    (LinearMap.pi fun α ↦ (equivComponent R M F α.val α.property).toLinearMap ∘ₗ
      (Algebra.linearMap _ _).compLeft _) fun c α β hαβ ↦ by
    simp [equivComponent, IsPatchingSystem.linearMap_compLeft]

lemma PatchingModule.continuous_ofPi : Continuous (mapOfIsPatchingSystem R M F) :=
  LinearMap.continuous_on_pi (mapOfIsPatchingSystem R M F)

end topological_ring

section nonarchimedean_ring
-- overlapping instance linter doesn't like [IsTopologicalRing R] and [NonarchimedeanRing R]
-- at the same time, for some reason.

variable (R : Type*) [TopologicalSpace R] [CommRing R]
variable [CompactSpace R] {ι : Type*}

set_option autoImplicit false

open Filter

variable (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
variable (F : Ultrafilter ι)

variable [∀ i, Module.Free (R ⧸ Ann R (M i)) (M i)]
variable [Module.UniformlyBoundedRank R M] [IsPatchingSystem R M F]

-- Compact + T2 actually implies NonarchimedeanRing.
variable [NonarchimedeanRing R] [T2Space R]

lemma PatchingModule.mapOfIsPatchingSystem_bijective :
    Function.Bijective (mapOfIsPatchingSystem R M F) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    ext i
    replace hx : ∀ α : OpenIdeals R, equivComponent R M F α.val α.property _ = 0 :=
      funext_iff.mp (congr_arg Subtype.val hx)
    replace hx : ∀ α : OpenIdeals R, ∀ i, x i ∈ α.val := by
      simpa [funext_iff, Ideal.Quotient.eq_zero_iff_mem] using hx
    by_contra hx'
    obtain ⟨U, hU, h0U, hxU⟩ := t1Space_iff_exists_open.mp (inferInstanceAs (T1Space R)) (.symm hx')
    obtain ⟨I, hI, hIU⟩ := exists_ideal_isOpen_and_subset (hU.mem_nhds h0U)
    exact hxU (hIU (hx ⟨I, hI⟩ i))
  · suffices DenseRange (mapOfIsPatchingSystem R M F) by
      rw [← Set.range_eq_univ, ← this.closure_eq,
        (isCompact_range (continuous_ofPi R M F)).isClosed.closure_eq]
    refine denseRange_inverseLimit (ι := OpenIdeals R) _ _
      (fun _ _ _ ↦ continuous_of_discreteTopology) _
      fun α ↦ denseRange_discrete.mpr ?_
    exact (equivComponent R M F α.val α.property).surjective.comp
      (Function.Surjective.comp_left Ideal.Quotient.mk_surjective)

instance : Module.Free R (PatchingModule R M F) :=
  .of_equiv (LinearEquiv.ofBijective _ (PatchingModule.mapOfIsPatchingSystem_bijective R M F))

instance : Module.Finite R (PatchingModule R M F) :=
  .of_surjective _ (PatchingModule.mapOfIsPatchingSystem_bijective R M F).surjective

open Module.UniformlyBoundedRank

lemma PatchingModule.rank_patchingModule [Nontrivial R] :
    Module.rank R (PatchingModule R M F) = rank R M F := by
  simpa using LinearEquiv.lift_rank_eq
    (LinearEquiv.ofBijective _ (PatchingModule.mapOfIsPatchingSystem_bijective R M F)).symm

end nonarchimedean_ring
