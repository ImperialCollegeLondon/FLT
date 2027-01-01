/-
Copyright (c) 2024 Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Buzzard
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Topology.Instances.ZMod
public import FLT.Deformations.RepresentationTheory.GaloisRep

/-!

See
https://leanprover.zulipchat.com/#narrow/stream/217875-Is-there-code-for-X.3F/topic/n-torsion.20or.20multiplication.20by.20n.20as.20an.20additive.20group.20hom/near/429096078

The main theorems in this file are part of the PhD thesis work of David Angdinata, one of KB's
PhD students. It would be great if anyone who is interested in working on these results
could talk to David first. Note that he has already made substantial progress.

-/

@[expose] public section

universe u

variable {k : Type u} [Field k] (E : WeierstrassCurve k) [E.IsElliptic] [DecidableEq k]

open WeierstrassCurve WeierstrassCurve.Affine

/-- The `n`-torsion subgroup of an elliptic curve `E` over `k`: the kernel of multiplication
by `n` on the group of `k`-points of `E`. -/
abbrev WeierstrassCurve.nTorsion (n : ℕ) : Type u := Submodule.torsionBy ℤ (E⁄k).Point n

--variable (n : ℕ) in
--#synth AddCommGroup (E.nTorsion n)

-- not sure if this instance will cause more trouble than it's worth
noncomputable instance (n : ℕ) : Module (ZMod n) (E.nTorsion n) :=
  AddCommGroup.zmodModule <| by
  intro ⟨P, hP⟩
  simpa using hP

-- This theorem needs e.g. a theory of division polynomials. It's ongoing work of David Angdinata.
-- Please do not work on it without talking to KB and David first.
theorem WeierstrassCurve.n_torsion_finite {n : ℕ} (hn : 0 < n) : Finite (E.nTorsion n) := sorry

-- This theorem needs e.g. a theory of division polynomials. It's ongoing work of David Angdinata.
-- Please do not work on it without talking to KB and David first.
-- This theorem was well-known in the early part of the 20th century.
theorem WeierstrassCurve.n_torsion_card [IsSepClosed k] {n : ℕ} (hn : (n : k) ≠ 0) :
    Nat.card (E.nTorsion n) = n^2 := sorry

-- This theorem was well-known in the early part of the 20th century.
theorem group_theory_lemma {A : Type*} [AddCommGroup A] {n : ℕ} (hn : 0 < n) (r : ℕ)
    (h : ∀ d : ℕ, d ∣ n → Nat.card (Submodule.torsionBy ℤ A d) = d ^ r) :
    Nonempty ((Submodule.torsionBy ℤ A n) ≃+ (Fin r → (ZMod n))) := sorry

-- I only need this if n is prime but there's no harm thinking about it in general I guess.
-- It follows from the previous theorem using pure group theory (possibly including the
-- structure theorem for finite abelian groups)
theorem WeierstrassCurve.n_torsion_dimension [IsSepClosed k] {n : ℕ} (hn : (n : k) ≠ 0) :
    Nonempty (E.nTorsion n ≃+ (ZMod n) × (ZMod n)) := by
  obtain ⟨φ⟩ : Nonempty (E.nTorsion n ≃+ (Fin 2 → (ZMod n))) := by
    apply group_theory_lemma (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn)
    intro d hd
    apply E.n_torsion_card
    contrapose hn
    rcases hd with ⟨c, rfl⟩
    simp [hn]
  exact ⟨φ.trans (RingEquiv.piFinTwo _).toAddEquiv⟩

-- follows easily from the above
noncomputable instance (n : ℕ) [NeZero n] : Module.Finite (ZMod n) (E.nTorsion n) :=
  have := E.n_torsion_finite (NeZero.pos n)
  Module.Finite.of_finite

-- This should be a straightforward but perhaps long unravelling of the definition
/-- The map on points for an elliptic curve over `k` induced by a morphism of `k`-algebras
is a group homomorphism. -/
noncomputable def WeierstrassCurve.Points.map {K L : Type u} [Field K] [Field L] [Algebra k K]
    [Algebra k L] [DecidableEq K] [DecidableEq L]
    (f : K →ₐ[k] L) : (E⁄K).Point →+ (E⁄L).Point := WeierstrassCurve.Affine.Point.map f

omit [E.IsElliptic] [DecidableEq k] in
lemma WeierstrassCurve.Points.map_id (K : Type u) [Field K] [DecidableEq K] [Algebra k K] :
    WeierstrassCurve.Points.map E (AlgHom.id k K) = AddMonoidHom.id _ := by
      ext
      exact WeierstrassCurve.Affine.Point.map_id _

omit [E.IsElliptic] [DecidableEq k] in
lemma WeierstrassCurve.Points.map_comp (K L M : Type u) [Field K] [Field L] [Field M]
    [DecidableEq K] [DecidableEq L] [DecidableEq M] [Algebra k K] [Algebra k L] [Algebra k M]
    (f : K →ₐ[k] L) (g : L →ₐ[k] M) :
    (WeierstrassCurve.Affine.Point.map g).comp (WeierstrassCurve.Affine.Point.map f) =
    WeierstrassCurve.Affine.Point.map (W' := E) (g.comp f) := by
  ext P
  exact WeierstrassCurve.Affine.Point.map_map _ _ _

/-- The Galois action on the points of an elliptic curve. -/
noncomputable instance WeierstrassCurve.galoisRepresentationSmul
    (K : Type u) [Field K] [DecidableEq K] [Algebra k K] :
    SMul (K ≃ₐ[k] K) (E⁄K).Point := ⟨
  fun g P ↦ WeierstrassCurve.Affine.Point.map (g : K →ₐ[k] K) P⟩

/-- The Galois action on the points of an elliptic curve. -/
noncomputable instance WeierstrassCurve.galoisRepresentation
    (K : Type u) [Field K] [DecidableEq K] [Algebra k K] :
    DistribMulAction (K ≃ₐ[k] K) (E⁄K).Point where
      one_smul := sorry -- these should all be easy
      mul_smul := sorry
      smul_zero := sorry
      smul_add := sorry

-- the next `sorry` is data but the only thing which should be missing is
-- the continuity argument, which follows from the finiteness asserted above.

/-- A classical decidable instance on `AlgebraicClosure ℚ`, given that there is
no hope of a constructive one with the current definition of algebraic closure. -/
noncomputable instance : DecidableEq (AlgebraicClosure ℚ) := Classical.typeDecidableEq _

/-- The continuous Galois representation associated to an elliptic curve over a field. -/
noncomputable def WeierstrassCurve.galoisRep {K : Type u} [Field K] (E : WeierstrassCurve K)
    [E.IsElliptic] [DecidableEq K] [DecidableEq (AlgebraicClosure K)] (n : ℕ) (hn : 0 < n) :
    GaloisRep K (ZMod n) ((E.map (algebraMap K (AlgebraicClosure K))).nTorsion n) := by
  let L := AlgebraicClosure K
  let E' : WeierstrassCurve L := E.map (algebraMap K L)
  have hE' : (E'⁄L) = (E⁄L) := by
    change (E'.map (RingHom.id L)).toAffine = E'.toAffine
    rw [WeierstrassCurve.map_id]
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : Finite (E'.nTorsion n) := E'.n_torsion_finite hn
  let mkCurveEquiv : ∀ {W₁ W₂ : WeierstrassCurve.Affine L}, W₁ = W₂ →
      Submodule.torsionBy ℤ W₁.Point n ≃+ Submodule.torsionBy ℤ W₂.Point n := by
    intro W₁ W₂ h; subst h; exact AddEquiv.refl _
  let eCurve : Submodule.torsionBy ℤ (E⁄L).Point n ≃+ E'.nTorsion n :=
    mkCurveEquiv hE'.symm
  let mapPt (σ : Field.absoluteGaloisGroup K) :
      Submodule.torsionBy ℤ (E⁄L).Point n →+ Submodule.torsionBy ℤ (E⁄L).Point n :=
    { toFun := fun P ↦ ⟨WeierstrassCurve.Affine.Point.map (W' := E) (σ : L →ₐ[K] L) P.val, by
        have hP : (n : ℤ) • P.val = 0 := P.property
        change (n : ℤ) • WeierstrassCurve.Affine.Point.map (W' := E) (σ : L →ₐ[K] L) P.val = 0
        rw [← map_zsmul, hP, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun P Q ↦ Subtype.ext (map_add _ P.val Q.val) }
  let actAdd (σ : Field.absoluteGaloisGroup K) : E'.nTorsion n →+ E'.nTorsion n :=
    (eCurve.toAddMonoidHom.comp (mapPt σ)).comp eCurve.symm.toAddMonoidHom
  let actHom (σ : Field.absoluteGaloisGroup K) : Module.End (ZMod n) (E'.nTorsion n) :=
    { toFun := actAdd σ
      map_add' := map_add (actAdd σ)
      map_smul' := fun c P ↦ by
        simp only [RingHom.id_apply]
        rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul] }
  let φ : Field.absoluteGaloisGroup K →* Module.End (ZMod n) (E'.nTorsion n) :=
    { toFun := actHom
      map_one' := LinearMap.ext fun P ↦ by
        change eCurve (mapPt 1 (eCurve.symm P)) = P
        have h1 : mapPt 1 (eCurve.symm P) = eCurve.symm P := Subtype.ext <| by
          change WeierstrassCurve.Affine.Point.map (W' := E) (AlgHom.id K L) (eCurve.symm P).val =
            (eCurve.symm P).val
          exact WeierstrassCurve.Affine.Point.map_id _
        rw [h1, AddEquiv.apply_symm_apply]
      map_mul' := fun σ τ ↦ LinearMap.ext fun P ↦ by
        change eCurve (mapPt (σ * τ) (eCurve.symm P)) =
          eCurve (mapPt σ (eCurve.symm (eCurve (mapPt τ (eCurve.symm P)))))
        rw [AddEquiv.symm_apply_apply]
        congr 1
        apply Subtype.ext
        change WeierstrassCurve.Affine.Point.map (W' := E)
            ((σ : L →ₐ[K] L).comp (τ : L →ₐ[K] L)) (eCurve.symm P).val =
          WeierstrassCurve.Affine.Point.map (W' := E) (σ : L →ₐ[K] L)
            (WeierstrassCurve.Affine.Point.map (W' := E) (τ : L →ₐ[K] L) (eCurve.symm P).val)
        exact (WeierstrassCurve.Affine.Point.map_map
          (W' := E) (τ : L →ₐ[K] L) (σ : L →ₐ[K] L) (eCurve.symm P).val).symm }
  have hfix_elem : ∀ x : L, IsOpen {σ : Field.absoluteGaloisGroup K | σ x = x} := fun x ↦ by
    have : FiniteDimensional K (IntermediateField.adjoin K ({x} : Set L)) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    have hopen : IsOpen ((IntermediateField.adjoin K ({x} : Set L)).fixingSubgroup :
        Set (Field.absoluteGaloisGroup K)) :=
      IntermediateField.fixingSubgroup_isOpen _
    convert hopen using 1
    ext σ
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hx y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem z hz =>
        rcases Set.mem_singleton_iff.mp hz with rfl
        exact hx
      | algebraMap r => exact σ.commutes r
      | add a b _ _ ha hb => rw [map_add, ha, hb]
      | mul a b _ _ ha hb => rw [map_mul, ha, hb]
      | inv a _ ha => rw [map_inv₀, ha]
    · intro h
      exact h x (IntermediateField.subset_adjoin K {x} (Set.mem_singleton x))
  have hfix_pt : ∀ P : E'.nTorsion n,
      IsOpen {σ : Field.absoluteGaloisGroup K | actHom σ P = P} := fun P ↦ by
    have heqP : {σ : Field.absoluteGaloisGroup K | actHom σ P = P} =
        {σ : Field.absoluteGaloisGroup K | mapPt σ (eCurve.symm P) = eCurve.symm P} := by
      ext σ
      simp only [Set.mem_ofPred_eq, actHom, actAdd, LinearMap.coe_mk, AddHom.coe_mk,
        AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      exact eCurve.toEquiv.eq_symm_apply.symm
    rw [heqP]
    rcases hP : (eCurve.symm P).val with _ | ⟨x, y, hxy⟩
    · have huniv : {σ : Field.absoluteGaloisGroup K |
          mapPt σ (eCurve.symm P) = eCurve.symm P} = Set.univ :=
        Set.eq_univ_of_forall fun σ ↦ by
          simp [mapPt, Subtype.ext_iff, hP]
          rfl
      rw [huniv]
      exact isOpen_univ
    · have hsub : {σ : Field.absoluteGaloisGroup K | mapPt σ (eCurve.symm P) = eCurve.symm P} =
          {σ | σ x = x} ∩ {σ | σ y = y} := by
        ext σ
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Subtype.ext_iff, mapPt,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk, hP, WeierstrassCurve.Affine.Point.map_some,
          WeierstrassCurve.Affine.Point.some.injEq, AlgEquiv.coe_toAlgHom]
      rw [hsub]
      exact (hfix_elem x).inter (hfix_elem y)
  have hker_open : IsOpen {σ : Field.absoluteGaloisGroup K | φ σ = 1} := by
    have heq : {σ : Field.absoluteGaloisGroup K | φ σ = 1} =
        ⋂ P : E'.nTorsion n, {σ : Field.absoluteGaloisGroup K | actHom σ P = P} := by
      ext σ
      simp [φ, LinearMap.ext_iff]
    rw [heq]
    exact isOpen_iInter_of_finite hfix_pt
  letI := moduleTopology (ZMod n) (Module.End (ZMod n) (E'.nTorsion n))
  refine ⟨φ, ?_⟩
  refine IsLocallyConstant.continuous (IsLocallyConstant.iff_isOpen_fiber.mpr fun g ↦ ?_)
  change IsOpen (φ ⁻¹' {g})
  rcases Set.eq_empty_or_nonempty (φ ⁻¹' {g}) with hemp | ⟨τ, hτ⟩
  · rw [hemp]; exact isOpen_empty
  · have hτ' : φ τ = g := Set.mem_singleton_iff.mp hτ
    have hfib : φ ⁻¹' {g} = (fun σ : Field.absoluteGaloisGroup K ↦ τ⁻¹ * σ) ⁻¹'
        {σ : Field.absoluteGaloisGroup K | φ σ = 1} := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, map_mul]
      constructor
      · intro hσ
        rw [hσ, ← hτ', ← map_mul, inv_mul_cancel, map_one]
      · intro hσ
        calc
          φ σ = φ (τ * (τ⁻¹ * σ)) := by rw [mul_inv_cancel_left]
          _ = φ τ * (φ τ⁻¹ * φ σ) := by rw [map_mul, map_mul]
          _ = g := by rw [hσ, mul_one, hτ']
    rw [hfib]
    exact hker_open.preimage (Homeomorph.mulLeft τ⁻¹).continuous
