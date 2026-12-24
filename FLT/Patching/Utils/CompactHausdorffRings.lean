/-
Copyright (c) 2026 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning, Kevin Buzzard
-/
module

public import Mathlib.GroupTheory.Divisible
public import Mathlib.Topology.Algebra.Group.CompactOpen
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Ring.Ideal
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.UrysohnsLemma

/-!
# Compact Hausdorff rings

Structure results for compact Hausdorff topological groups / rings:
in particular, a compact Hausdorff `𝔽_p`-vector space is totally
disconnected, and a connected compact Hausdorff abelian group is divisible.
-/

@[expose] public section

section CompactHausdorff

private theorem fixed_of_pow_eq_one {A H : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [ConnectedSpace A] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : A → H →ₗᵢ[ℝ] H) (h1 : ∀ x, U 1 x = x) (hm : ∀ a b x, U (a * b) x = U a (U b x))
    (hc : Continuous fun z : A × H ↦ U z.1 z.2) (p : ℕ) (hp : p ≠ 0)
    (ha : ∀ a : A, a ^ p = 1) (E : Submodule ℝ H) [FiniteDimensional ℝ E]
    (he : ∀ a x, x ∈ E → U a x ∈ E) (a : A) (x : H) (hx : x ∈ E) : U a x = x := by
  let S := {b : A | ∀ y : H, y ∈ E → U b y = y}
  have hs : IsClosed S := by
    simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_eq (hc.comp (continuous_id.prodMk (continuous_const (y := y)))) continuous_const
  -- If b moves y, the orbit sum of U b y - y vanishes.
  let K := Metric.sphere (0 : E) 1
  let F (z : A × K) := ∑ i ∈ Finset.range p, U (z.1 ^ i) z.2.val.val
  have hf : Continuous F := by
    exact continuous_finsetSum _ fun i _ ↦ hc.comp (show Continuous
      (fun z : A × K ↦ (z.1 ^ i, z.2.val.val)) by fun_prop)
  have hS : Sᶜ = Prod.fst '' {z | F z = 0} := by
    ext b
    constructor
    · intro hb
      change ¬ ∀ y : H, y ∈ E → U b y = y at hb
      push Not at hb
      obtain ⟨y, hy, hby⟩ := hb
      let w : E := ⟨U b y - y, E.sub_mem (he b y hy) hy⟩
      have hw : w ≠ 0 := fun h ↦ hby (sub_eq_zero.mp (congrArg Subtype.val h))
      refine ⟨(b, ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr ?_⟩), ?_, rfl⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
      change (∑ i ∈ Finset.range p, U (b ^ i) (‖w‖⁻¹ • (U b y - y))) = 0
      simp only [map_smul, map_sub, ← hm, ← pow_succ, ← Finset.smul_sum]
      rw [Finset.sum_range_sub (fun i ↦ U (b ^ i) y)]
      simp [ha]
    · rintro ⟨⟨b, y⟩, hy, rfl⟩ hb
      have hpow (i : ℕ) : U (b ^ i) y.val.val = y.val.val := by
        induction i with
        | zero => simp [h1]
        | succ i ih => rw [pow_succ', hm, ih, hb _ y.val.property]
      change (∑ i ∈ Finset.range p, U (b ^ i) y.val.val) = 0 at hy
      have hne : y.val.val ≠ 0 := fun h ↦ by
        have := mem_sphere_zero_iff_norm.mp y.property
        rw [show y.val = 0 from Subtype.ext h, norm_zero] at this
        exact zero_ne_one this
      simp [hpow, ← Nat.cast_smul_eq_nsmul ℝ, hp, hne] at hy
  have ho : IsOpen S := by
    rw [← isClosed_compl_iff, hS]
    exact isClosedMap_fst_of_compactSpace _ (isClosed_eq hf continuous_const)
  have hcl : IsClopen S := ⟨hs, ho⟩
  have haS : a ∈ S := by rw [hcl.eq_univ ⟨1, fun y _ ↦ h1 y⟩]; trivial
  exact haS x hx

open MeasureTheory InnerProductSpace Module in
open scoped RealInnerProductSpace in
private theorem fixed_of_compact {A H : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [ConnectedSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (U : A → H →ₗᵢ[ℝ] H) (h1 : ∀ x, U 1 x = x) (hm : ∀ a b x, U (a * b) x = U a (U b x))
    (hc : Continuous fun z : A × H ↦ U z.1 z.2) (p : ℕ) (hp : p ≠ 0)
    (ha : ∀ a : A, a ^ p = 1) (b : A) (u : H) : U b u = u := by
  let v := U b u - u
  let f (a : A) := U a v
  have cf : Continuous f := hc.comp (continuous_id.prodMk (continuous_const (y := v)))
  -- Average the rank-one operators along the orbit of the difference.
  let R (a : A) := rankOne ℝ (f a) (f a)
  have cr : Continuous R := ((rankOne ℝ (E := H) (F := H)).continuous.comp cf).clm_apply cf
  have ir : Integrable R μ := cr.integrable_of_hasCompactSupport (.of_compactSpace _)
  let T := ∫ a, R a ∂μ
  have ct : IsCompactOperator T := by
    apply (compactOperator (RingHom.id ℝ) H H).convex.integral_mem
      isClosed_setOfPred_isCompactOperator _ ir
    refine Filter.Eventually.of_forall fun a ↦ ?_
    have h : IsCompactOperator (id : ℝ → ℝ) :=
      (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
    exact (h.comp_clm (innerSL ℝ (f a))).clm_comp (.toSpanSingleton ℝ (f a))
  have ix (x : H) : Integrable (fun a ↦ R a x) μ :=
    (show Continuous (fun a ↦ R a x) by fun_prop).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have ht (x y : H) : ⟪x, T y⟫ = ∫ a, ⟪f a, y⟫ * ⟪f a, x⟫ ∂μ := by
    rw [show T y = _ from ContinuousLinearMap.integral_apply ir y, ← integral_inner (ix y)]
    simp only [R, rankOne_apply, real_inner_smul_right, real_inner_comm x]
  have st : T.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪T x, y⟫ = ⟪x, T y⟫
    rw [real_inner_comm, ht, ht]
    simp only [mul_comm]
  have comm (b : A) (x : H) : T (U b x) = U b (T x) := by
    rw [show T (U b x) = _ from ContinuousLinearMap.integral_apply ir _,
      show T x = _ from ContinuousLinearMap.integral_apply ir _,
      ← integral_mul_left_eq_self (fun a ↦ R a (U b x)) b]
    change _ = (U b).toContinuousLinearMap _
    rw [← ContinuousLinearMap.integral_comp_comm _ (ix x)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun a ↦ ?_
    simp [R, f, hm, LinearIsometry.inner_map_map]
  have tz : T = 0 := by
    apply (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero ct st).mp
    intro r hr
    by_contra hn
    let E := End.eigenspace T.toLinearMap r
    have : FiniteDimensional ℝ E := ContinuousLinearMap.finite_dimensional_eigenspace ct r hn
    have he (a : A) (x : H) (hx : x ∈ E) : U a x ∈ E := by
      have hx : T x = r • x := End.mem_eigenspace_iff.mp hx
      exact End.mem_eigenspace_iff.mpr (show T (U a x) = _ by rw [comm, hx, map_smul])
    obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (End.hasEigenvalue_iff.mp hr)
    have fix (a : A) := fixed_of_pow_eq_one U h1 hm hc p hp ha E he a x hx
    have orth (a : A) : ⟪f a, x⟫ = 0 := by
      unfold f v
      rw [← fix a, LinearIsometry.inner_map_map, inner_sub_left,
        ← fix b, LinearIsometry.inner_map_map, fix, sub_self]
    have htx : T x = r • x := End.mem_eigenspace_iff.mp hx
    have h := ht x x
    simp [htx, real_inner_smul_right, orth, hn, hne] at h
  by_contra h
  have hv : v ≠ 0 := sub_ne_zero.mpr h
  have c : Continuous (fun a ↦ ⟪f a, v⟫ * ⟪f a, v⟫) := by fun_prop
  have pos := integral_pos_of_integrable_nonneg_ne_zero (μ := μ) (x := 1) c
    (c.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun _ ↦ mul_self_nonneg _)
    (by simp [f, h1, hv])
  rw [← ht, tz] at pos
  simp at pos

open MeasureTheory in
private theorem subsingleton_of_pow_prime_eq_one_aux
    (A : Type*) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [ConnectedSpace A] [CompactSpace A] [T2Space A]
    (p : ℕ) (hp : p.Prime) (hAp : ∀ a : A, a ^ p = 1) : Subsingleton A := by
  let := borel A
  have : BorelSpace A := ⟨rfl⟩
  let K : TopologicalSpace.PositiveCompacts A := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure K
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := K)⟩
  let m : C(A × A, A) := ⟨fun z ↦ z.1 * z.2, continuous_fst.mul continuous_snd⟩
  let U (a : A) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
    Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_mul_left μ a)
  have h1 (x : Lp ℝ 2 μ) : U 1 x = x := by
    change Lp.compMeasurePreserving (fun y ↦ (1 : A) * y) _ x = x
    simpa only [one_mul] using! Lp.compMeasurePreserving_id_apply x
  have hm (a b : A) (x : Lp ℝ 2 μ) : U (a * b) x = U a (U b x) := by
    change Lp.compMeasurePreserving (fun y ↦ a * b * y) (measurePreserving_mul_left μ _) x = _
    simpa only [Function.comp_def, mul_left_comm b a, mul_assoc] using!
      Lp.compMeasurePreserving_comp_apply x (measurePreserving_mul_left μ b)
        (measurePreserving_mul_left μ a)
  have hc : Continuous fun z : A × Lp ℝ 2 μ ↦ U z.1 z.2 :=
    continuous_snd.compMeasurePreservingLp (m.curry.continuous.comp continuous_fst)
      (fun z ↦ measurePreserving_mul_left μ z.1) (by simp)
  suffices ∀ a : A, a = 1 from ⟨fun a b ↦ (this a).trans (this b).symm⟩
  intro a
  by_contra h
  obtain ⟨u, hu, hv, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := a)) (isClosed_singleton (x := (1 : A)))
    (Set.disjoint_singleton.mpr h)
  have eq : u.comp (m.curry a) = u := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μ
    exact fixed_of_compact μ U h1 hm hc p hp.ne_zero hAp a (ContinuousMap.toLp 2 μ ℝ u)
  have e : u (a * 1) = u 1 := DFunLike.congr_fun eq 1
  rw [mul_one, hu (Set.mem_singleton a), hv (Set.mem_singleton 1)] at e
  exact zero_ne_one e

private theorem subsingleton_of_nsmul_prime_eq_zero_aux
    (A : Type*) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ConnectedSpace A] [CompactSpace A] [T2Space A]
    (p : ℕ) (hp : p.Prime) (hAp : ∀ a : A, p • a = 0) : Subsingleton A := by
  have : ConnectedSpace (Multiplicative A) := ‹ConnectedSpace A›
  have : T2Space (Multiplicative A) := ‹T2Space A›
  exact subsingleton_of_pow_prime_eq_one_aux (Multiplicative A) p hp hAp

attribute [to_additive existing] subsingleton_of_pow_prime_eq_one_aux

/-- A connected compact Hausdorff vector space over `𝔽_p` is trivial.

Translations act trivially on each finite-dimensional invariant subspace of real L².
Averaging rank-one operators over the group shows that any nontrivial translation
would give a nontrivial action on such a subspace. -/
@[to_additive]
theorem Group.subsingleton_of_pow_prime_eq_one
    (A : Type*) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [ConnectedSpace A] [CompactSpace A] [T2Space A]
    (p : ℕ) (hp : p.Prime) (hAp : ∀ a : A, a ^ p = 1) :
    Subsingleton A := by
  exact subsingleton_of_pow_prime_eq_one_aux A p hp hAp

/-- A compact Hausdorff vector space over `𝔽_p` is totally disconnected. -/
@[to_additive]
theorem Group.totallyDisconnected_of_pow_prime_eq_one
    (A : Type*) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] [CompactSpace A] (p : ℕ) (hp : p.Prime) (hA : ∀ a : A, a ^ p = 1) :
    TotallyDisconnectedSpace A := by
  have : ConnectedSpace (Subgroup.connectedComponentOfOne A) :=
    Subtype.connectedSpace isConnected_connectedComponent
  have : CompactSpace (Subgroup.connectedComponentOfOne A) :=
    isCompact_iff_compactSpace.mp (isClosed_connectedComponent.isCompact)
  have := subsingleton_of_pow_prime_eq_one (Subgroup.connectedComponentOfOne A) p hp
    fun a ↦ Subtype.ext (hA a)
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  exact ((Set.subsingleton_coe _).mp this).eq_singleton_of_mem mem_connectedComponent

/-- A connected compact Hausdorff abelian topological group is divisible. -/
@[to_additive /-- A connected compact Hausdorff abelian topological group is divisible. -/,
  implicit_reducible]
noncomputable def Group.rootable
    (A : Type*) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [ConnectedSpace A] [CompactSpace A] [T2Space A] : RootableBy A ℕ := by
  apply rootableByOfPowLeftSurj
  suffices ∀ p : ℕ, p.Prime → Function.Surjective fun a : A ↦ a ^ p by
    apply Nat.prime_composite_induction
    · simp
    · simpa using! Function.surjective_id
    · grind
    · intro a _ ha b _ hb _
      simp only [pow_mul]
      exact (hb (by grind)).comp (ha (by grind))
  intro p hp
  let f : A →* A := powMonoidHom p
  change Function.Surjective f
  have hf : ∀ a : A ⧸ f.range, a ^ p = 1 := by
    intro a
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨a, rfl⟩
  have : IsClosed (f.range : Set A) := (isCompact_range (continuous_pow p)).isClosed
  have := totallyDisconnected_of_pow_prime_eq_one (A ⧸ f.range) p hp hf
  have : ConnectedSpace (A ⧸ f.range) :=
    QuotientGroup.mk_surjective.connectedSpace QuotientGroup.continuous_mk
  rw [← MonoidHom.range_eq_top, ← QuotientGroup.subsingleton_iff]
  exact subsingleton_of_preconnected_totallyDisconnected

/-- A connected compact Hausdorff abelian topological group does not admit a nontrivial compact
group of automorphisms. -/
@[to_additive]
theorem CommGroup.no_compact_automorphisms
    {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [ConnectedSpace A] [CompactSpace A] [T2Space A] (K : Subgroup (ContinuousMonoidHom A A))
    (hK : IsCompact (K : Set (ContinuousMonoidHom A A))) :
    K = ⊥ := by
  have A_rootable : RootableBy A ℕ := Group.rootable A
  rw [eq_bot_iff]
  intro f hf
  ext a
  rw [ContinuousMonoidHom.one_toFun]
  by_contra! ha
  let U : Set A := {f a}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have hU1 : 1 ∈ U := ha.symm
  let W : Set (A →ₜ* A) := {f | Set.MapsTo f Set.univ U}
  have hW : IsOpen W :=
    (ContinuousMonoidHom.isInducing_toContinuousMap A A).continuous.isOpen_preimage _
      (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hU)
  have hW1 : 1 ∈ W := by simpa [W]
  replace hW1 : W ∈ nhds 1 := hW.mem_nhds hW1
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨n, hn0, hnf⟩ :=
    (mapClusterPt_iff_frequently.mp (mapClusterPt_one_atTop_pow ⟨f, hf⟩) (Subtype.val ⁻¹' W)
    (continuousAt_subtypeVal.preimage_mem_nhds (by exact hW1))).forall_exists_of_atTop 1
  replace hn0 : n ≠ 0 := by grind
  rw [Set.mem_preimage, Subgroup.coe_pow, Subtype.coe_mk,
    Set.mem_ofPred_eq, Set.mapsTo_univ_iff, ← Set.range_subset_iff] at hnf
  change (f ^ n).range ≤ U at hnf
  suffices f.range ≤ (f ^ n).range by
    exact (Set.Subset.trans this hnf) ⟨a, rfl⟩ rfl
  rintro - ⟨b, rfl⟩
  use RootableBy.root b n
  simp [ContinuousMonoidHom.pow_apply, ← map_pow, RootableBy.root_cancel b hn0]

/-- A compact Hausdorff ring is totally disconnected. -/
instance {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [T2Space R] : TotallyDisconnectedSpace R := by
  let C₀ : Ideal R := Ideal.connectedComponentOfZero R
  suffices C₀ = ⊥ from
    totallyDisconnectedSpace_iff_connectedComponent_zero.mpr (SetLike.ext'_iff.mp this)
  have C₀_isClosed : IsClosed (C₀ : Set R) := isClosed_connectedComponent
  have C₀_isCompact : IsCompact (C₀ : Set R) := C₀_isClosed.isCompact
  have : CompactSpace C₀ := isCompact_iff_compactSpace.mp C₀_isCompact
  have C₀_isConnected : IsConnected (C₀ : Set R) := isConnected_connectedComponent
  have : ConnectedSpace C₀ := isConnected_iff_connectedSpace.mp C₀_isConnected
  let f : ContinuousAddMonoidHom R (ContinuousAddMonoidHom C₀ C₀) :=
  { toFun r :=
    { toFun := fun c ↦ r • c
      map_zero' := by simp
      map_add' := by simp [smul_add]
      continuous_toFun := by fun_prop }
    map_zero' := by apply DFunLike.ext; intros; apply zero_smul
    map_add' := by intros; apply DFunLike.ext; intros; apply add_smul
    continuous_toFun := ContinuousAddMonoidHom.continuous_of_continuous_uncurry _ continuous_smul }
  have key := AddCommGroup.no_compact_automorphisms f.range (isCompact_range f.continuous)
  refine eq_bot_iff.mpr fun c hc ↦ ?_
  replace key : f.toAddMonoidHom 1 ⟨c, hc⟩ = (0 : ContinuousAddMonoidHom C₀ C₀) ⟨c, hc⟩ := by
    rw [AddMonoidHom.range_eq_bot_iff.mp key, AddMonoidHom.zero_apply]
  exact (one_smul R c).symm.trans (Subtype.ext_iff.mp key)

end CompactHausdorff
