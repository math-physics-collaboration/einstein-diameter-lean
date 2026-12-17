import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux9
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitAux5
import EinsteinSmallDiameter.Existence.PackageSplitStokes2

/-!
# Helpers (10): maximality of `A` (core of `step3_maximal`)

* `SThetaSymm`: `⋆Θ'` is symmetric on `L²_φ(Λ³)` (`ps_hess_symm`);
* `codiff_explicit`: the explicit formal codifferential `⋆d⋆χ`;
* `exists_starInv`: `⋆ : L²(Λ⁴) → L²(Λ³)` is a surjective isometry;
* `exists_T4`: `W ↦ P(𝔤W)` as a bounded `H¹(TM) → H⁰(Λ⁴)` (order-one weak operator, as `exists_Pg_aux`);
* `exists_Sol`, `maximal_step`, `maximal_core`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpE

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

section Sym
variable {D : G2Datum}

/-- Pointwise symmetry of `⋆Θ'`: `⟨⋆Θ'a, b⟩ = ⟨a, ⋆Θ'b⟩` in the metric of a positive `w`. -/
theorem star_theta_symm_pt {w : Alt 3} (hw : IsPositive w) (a b : Alt 3) :
    innerKφ w (starφ w Models.four_add_three (fderiv ℝ Theta w a : Alt 4)) b =
      innerKφ w a (starφ w Models.four_add_three (fderiv ℝ Theta w b : Alt 4)) := by
  have h := ps_hess_symm hw b a
  rw [SolvJetAux.topRatio_wedge_eq_inner3φ (four_add_three := Models.four_add_three),
    SolvJetAux.topRatio_wedge_eq_inner3φ (four_add_three := Models.four_add_three)] at h
  rw [L2FormsAux.innerKφ_comm, ← grpD_inner3_eq, ← grpD_inner3_eq]
  exact h

/-- `S ∘ Θ'` is symmetric on `L²_φ(Λ³)` (`⋆P` is formally self-adjoint at order `0`). -/
theorem SThetaSymm (u v : L2F D 3) :
    ⟪starL2F D (thetaL2F D u), v⟫ = ⟪u, starL2F D (thetaL2F D v)⟫ := by
  have hS : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      starL2F D (smL D 4 w) = smL D 3 (fun x => starφ (D.φ x) Models.four_add_three (w x)) :=
    (exists_starL2F D).choose_spec.1
  have hT := (exists_thetaL2F D).choose_spec
  have hss : ∀ a b : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ a →
      TauCeti.IsSmoothForm 𝓘₇ ∞ b →
      ⟪starL2F D (thetaL2F D (smL D 3 a)), smL D 3 b⟫ =
        ⟪smL D 3 a, starL2F D (thetaL2F D (smL D 3 b))⟫ := by
    intro a b ha hb
    have hΘa : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun x => (fderiv ℝ Theta (D.φ x) (a x) : Alt 4) :
        TauCeti.RoughForm 𝓘₇ D.M ℝ 4) := SolvOpsAux.isSmoothForm_dThetaL D a ha
    have hΘb : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun x => (fderiv ℝ Theta (D.φ x) (b x) : Alt 4) :
        TauCeti.RoughForm 𝓘₇ D.M ℝ 4) := SolvOpsAux.isSmoothForm_dThetaL D b hb
    have hSa : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun x => starφ (D.φ x) Models.four_add_three
        (fderiv ℝ Theta (D.φ x) (a x) : Alt 4) : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) :=
      SolvOpsAux.isSmoothForm_starLg D (a := 4) (b := 3) (by norm_num) _ hΘa
    have hSb : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun x => starφ (D.φ x) Models.four_add_three
        (fderiv ℝ Theta (D.φ x) (b x) : Alt 4) : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) :=
      SolvOpsAux.isSmoothForm_starLg D (a := 4) (b := 3) (by norm_num) _ hΘb
    have e1 : thetaL2F D (smL D 3 a) = smL D 4 (fun x => (fderiv ℝ Theta (D.φ x) (a x) : Alt 4)) :=
      hT a ha
    have e2 : thetaL2F D (smL D 3 b) = smL D 4 (fun x => (fderiv ℝ Theta (D.φ x) (b x) : Alt 4)) :=
      hT b hb
    rw [e1, e2, hS _ hΘa, hS _ hΘb, inner_smL D _ _ hSa hb, inner_smL D _ _ ha hSb]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    exact star_theta_symm_pt (D.positive z.ofWithMetric) _ _
  have h1 : ∀ b : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ b → ∀ u : L2F D 3,
      ⟪starL2F D (thetaL2F D u), smL D 3 b⟫ = ⟪u, starL2F D (thetaL2F D (smL D 3 b))⟫ := by
    intro b hb u
    refine l2_induction (P := fun u => ⟪starL2F D (thetaL2F D u), smL D 3 b⟫ =
      ⟪u, starL2F D (thetaL2F D (smL D 3 b))⟫) ?_ (fun a ha => hss a b ha hb) u
    exact isClosed_eq (((starL2F D).continuous.comp (thetaL2F D).continuous).inner continuous_const)
      (continuous_id.inner continuous_const)
  refine l2_induction (P := fun v => ⟪starL2F D (thetaL2F D u), v⟫ =
    ⟪u, starL2F D (thetaL2F D v)⟫) ?_ (fun b hb => h1 b hb u) v
  exact isClosed_eq (continuous_const.inner continuous_id)
    (continuous_const.inner ((starL2F D).continuous.comp (thetaL2F D).continuous))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- The explicit formal codifferential `⋆ d ⋆ χ`. -/
theorem codiff_explicit (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (hχ : TauCeti.IsSmoothForm 𝓘₇ ∞ χ)
    (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    ⟪smL D 4 (TauCeti.mextDeriv w), smL D 4 χ⟫ =
      ⟪smL D 3 w, smL D 3 (fun x => starφ (D.φ x) Models.four_add_three (atPoint (k := 4)
        (TauCeti.mextDeriv (fun y => starφ (D.φ y) Models.four_add_three (χ y) :
          TauCeti.RoughForm 𝓘₇ D.M ℝ 3)) x))⟫ := by
  let ν : TauCeti.RoughForm 𝓘₇ D.M ℝ 3 := fun x => starφ (D.φ x) Models.four_add_three (χ x)
  have hν : TauCeti.IsSmoothForm 𝓘₇ ∞ ν :=
    SolvOpsAux.isSmoothForm_starLg D (a := 4) (b := 3) (by norm_num) χ hχ
  have hdν : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv ν) := SolvOpsAux.isSmoothForm_mextDeriv' hν
  let χ' : TauCeti.RoughForm 𝓘₇ D.M ℝ 3 := fun x =>
    starφ (D.φ x) Models.four_add_three (atPoint (k := 4) (TauCeti.mextDeriv ν) x)
  have hχ' : TauCeti.IsSmoothForm 𝓘₇ ∞ χ' :=
    SolvOpsAux.isSmoothForm_starLg D (a := 4) (b := 3) (by norm_num) _ hdν
  have hdw : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv w) := SolvOpsAux.isSmoothForm_mextDeriv' hw
  rw [inner_smL D _ _ hdw hχ, inner_smL D _ _ hw hχ']
  have h0 := SolvJetAux.integral_topRatio_mextDeriv D (TauCeti.RoughForm.wedge w ν)
    (hw.wedge hν)
  have e : ∀ z : TauCeti.WithMetric (Assembly.formMetric D),
      topRatio (atPoint (k := 3) D.φ z.ofWithMetric) (atPoint (k := 7) (TauCeti.mextDeriv
        (TauCeti.RoughForm.wedge w ν)) z.ofWithMetric) =
      pairK D (TauCeti.mextDeriv w) χ z - pairK D w χ' z := by
    intro z
    rw [codiff_pt D w ν hw hν]
    congr 1
    · refine (grpD_inner3_eq _ _ _).trans ?_
      refine (grpD_innerKφ_star (D.φ z.ofWithMetric) Models.four_add_three (χ z.ofWithMetric)
        (atPoint (k := 4) (TauCeti.mextDeriv w) z.ofWithMetric)).trans ?_
      exact L2FormsAux.innerKφ_comm _ _ _
    · exact grpD_inner3_eq _ _ _
  simp only [e] at h0
  rw [integral_sub (pairK_integrable D _ _ hdw hχ) (pairK_integrable D _ _ hw hχ')] at h0
  exact sub_eq_zero.mp h0

end Sym


section Max
variable {D : G2Datum} (O : SolvOps D)

/-- `⋆ : L²(Λ⁴) → L²(Λ³)` is a surjective isometry; `Sinv` is its inverse. -/
theorem exists_starInv (D : G2Datum) : ∃ Sinv : L2F D 3 →L[ℝ] L2F D 4,
    (∀ a, starL2F D (Sinv a) = a) ∧ (∀ a u, ⟪Sinv a, u⟫ = ⟪a, starL2F D u⟫) := by
  have hSn : ∀ u, ‖starL2F D u‖ = ‖u‖ := (exists_starL2F D).choose_spec.2
  have hS : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      starL2F D (smL D 4 w) = smL D 3 (fun x => starφ (D.φ x) Models.four_add_three (w x)) :=
    (exists_starL2F D).choose_spec.1
  let Si : L2F D 4 →ₗᵢ[ℝ] L2F D 3 := { (starL2F D).toLinearMap with norm_map' := hSn }
  have hSi : ∀ u v, ⟪starL2F D u, starL2F D v⟫ = ⟪u, v⟫ := fun u v => Si.inner_map_map u v
  have hcl : IsClosed (Set.range Si) := Si.isometry.isClosedEmbedding.isClosed_range
  have hsurj : Function.Surjective Si := by
    intro a
    have key : a ∈ Set.range Si := by
      refine l2_induction (P := fun a => a ∈ Set.range Si) hcl (fun w hw => ?_) a
      have hs : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun x => starφ (D.φ x) three_add_four (w x) :
          TauCeti.RoughForm 𝓘₇ D.M ℝ 4) :=
        SolvOpsAux.isSmoothForm_starLg D (a := 3) (b := 4) (by norm_num) w hw
      refine ⟨smL D 4 (fun x => starφ (D.φ x) three_add_four (w x)), ?_⟩
      show starL2F D _ = _
      rw [hS _ hs]
      exact congrArg (smL D 3) (funext fun x => grpD_star_star (D.φ x) (w x))
    exact key
  let e := LinearIsometryEquiv.ofSurjective Si hsurj
  have h1 : ∀ a, starL2F D (e.symm a) = a := fun a => e.apply_symm_apply a
  refine ⟨(e.symm : L2F D 3 ≃ₗᵢ[ℝ] L2F D 4).toContinuousLinearEquiv.toContinuousLinearMap,
    fun a => h1 a, fun a u => ?_⟩
  show ⟪e.symm a, u⟫ = _
  calc ⟪e.symm a, u⟫ = ⟪starL2F D (e.symm a), starL2F D u⟫ := (hSi _ _).symm
    _ = ⟪a, starL2F D u⟫ := by rw [h1]

/-- `W ↦ P(𝔤W)` as a bounded operator `H¹(TM) → H⁰(Λ⁴)` agreeing with `P ∘ 𝔤` on `H²`. -/
theorem exists_T4 : ∃ T4 : HVF D.toSevenManifold 1 →L[ℝ] HF D.toSevenManifold 4 0,
    ∀ W₂ : HVF D.toSevenManifold 2,
      T4 ((vecSCP D.toSevenManifold).inclusion (by norm_num : (1 : ℝ) ≤ 2) W₂) = O.P (O.gmap2 W₂) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨T4, hT4⟩ := SolvOpsAux.exists_clm_vec (GrpF.isWeakOp_Pg4 (D := D) o) (s := 1) (s' := 0)
    (by norm_num)
  refine ⟨T4, fun W₂ => ?_⟩
  have hcl : IsClosed {W₂ : HVF D.toSevenManifold 2 |
      T4 ((vecSCP D.toSevenManifold).inclusion (by norm_num : (1 : ℝ) ≤ 2) W₂) = O.P (O.gmap2 W₂)} :=
    isClosed_eq (T4.continuous.comp ((vecSCP D.toSevenManifold).inclusion _).continuous)
      (O.P.continuous.comp O.gmap2.continuous)
  refine closure_minimal ?_ hcl (smV_dense D.toSevenManifold 2 W₂)
  rintro _ ⟨V, hV, rfl⟩
  have hg := grpD_smooth_gaugeMap V hV
  show T4 ((vecSCP D.toSevenManifold).inclusion _ (smV D.toSevenManifold 2 V)) =
    O.P (O.gmap2 (smV D.toSevenManifold 2 V))
  rw [smV_incl (by norm_num) V hV, hT4 V hV, O.gmap2_sm V hV, O.P_sm _ hg]

/-- `Sig ⟂ 𝔤(H¹)`. -/
theorem orth_gmap1 (W : HVF D.toSevenManifold 1) (ζ : L2F D 3) (hζ : ζ ∈ Sig D) :
    ⟪ζ, toL2 D 3 (O.gmap W)⟫ = 0 := by
  let f3 : HVF D.toSevenManifold 1 →L[ℝ] L2F D 3 := (toL2 D 3 : _ →L[ℝ] L2F D 3).comp O.gmap
  have hcl : IsClosed {W : HVF D.toSevenManifold 1 | ⟪ζ, f3 W⟫ = 0} :=
    isClosed_eq (continuous_const.inner f3.continuous) continuous_const
  refine closure_minimal ?_ hcl (smV_dense D.toSevenManifold 1 W)
  rintro _ ⟨Z, hZ, rfl⟩
  show ⟪ζ, toL2 D 3 (O.gmap (smV D.toSevenManifold 1 Z))⟫ = 0
  rw [O.gmap_sm Z hZ]
  exact hζ Z hZ

set_option maxRecDepth 200000 in
/-- A bounded solution operator `Sol : L² → H¹(TM)` with `ζ - 𝔤 Sol ζ ∈ 𝒮²`, vanishing in `𝔤` on `𝒮²`. -/
theorem exists_Sol : ∃ Sol : L2F D 3 →L[ℝ] HVF D.toSevenManifold 1,
    (∀ ζ, ζ - toL2 D 3 (O.gmap (Sol ζ)) ∈ Sig D) ∧ (∀ ζ ∈ Sig D, O.gmap (Sol ζ) = 0) := by
  obtain ⟨hker, hcl⟩ := grpD_T_props O
  obtain ⟨Sol, hSol⟩ := grpD_exists_sol (grpD_T O) hker hcl
  refine ⟨Sol, fun ζ => ?_, fun ζ hζ => ?_⟩
  · obtain ⟨y, hy, zz, hz, hζ, hT⟩ := hSol ζ
    have e : ζ - toL2 D 3 (O.gmap (Sol ζ)) = zz := by
      have : toL2 D 3 (O.gmap (Sol ζ)) = y := hT
      rw [this, sub_eq_iff_eq_add']; exact hζ
    rw [e]
    intro Z hZ
    exact grpD_orth_sig O zz hz Z hZ
  · obtain ⟨y, hy, zz, hz, hζ', hT⟩ := hSol ζ
    have hyζ : ⟪ζ, y⟫ = 0 := by
      obtain ⟨W, rfl⟩ := hy
      exact orth_gmap1 O W ζ hζ
    have hyz : ⟪y, zz⟫ = 0 := (Submodule.mem_orthogonal _ _).1 hz y hy
    have hyy : ⟪y, y⟫ = 0 := by
      have e : y = ζ - zz := by rw [hζ']; abel
      calc ⟪y, y⟫ = ⟪y, ζ - zz⟫ := by rw [← e]
        _ = 0 := by rw [inner_sub_right, real_inner_comm, hyζ, hyz]; ring
    have hy0 : y = 0 := inner_self_eq_zero.1 hyy
    have : toL2 D 3 (O.gmap (Sol ζ)) = 0 := hT.trans hy0
    exact (toL2 D 3).injective (this.trans (map_zero _).symm)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Key step of maximality.** If `z` satisfies the symmetry relation on `H¹` forms of `𝒮²`, then
`⟪z, ⋆Pχ⟫ = ⟪h + k, χ⟫` on smooth `χ`, for some `k ⟂ 𝒮²`. -/
theorem maximal_step (z h : L2F D 3) (hh : h ∈ Sig D)
    (Hz : ∀ σ : HF D.toSevenManifold 3 1,
      toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) σ) ∈ Sig D →
      ⟪z, starL2F D (toL2 D 4 (O.P σ))⟫ =
        ⟪h, toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) σ)⟫) :
    ∃ k ∈ (Sig D)ᗮ, ∀ χ : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ χ →
      ⟪z, starL2F D (smL D 4 (D.P χ))⟫ = ⟪h + k, smL D 3 χ⟫ := by
  obtain ⟨T4, hT4⟩ := exists_T4 O
  obtain ⟨Sol, hSol1, hSol2⟩ := exists_Sol O
  let F : L2F D 3 →L[ℝ] L2F D 3 :=
    (starL2F D).comp (((toL2 D 4 : HF D.toSevenManifold 4 0 →L[ℝ] L2F D 4).comp T4).comp Sol)
  let ℓ : L2F D 3 →L[ℝ] ℝ := (innerSL ℝ z).comp F
  let k : L2F D 3 := (InnerProductSpace.toDual ℝ (L2F D 3)).symm ℓ
  have hk : ∀ ζ', ⟪k, ζ'⟫ = ⟪z, F ζ'⟫ := fun ζ' => by
    rw [InnerProductSpace.toDual_symm_apply]; rfl
  -- the weak equation, shared by both uses of `gg_reg`
  have hreg : ∀ (W : HVF D.toSevenManifold 1) (a : HF D.toSevenManifold 1 0),
      (∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
        ⟪toL2 D 3 (O.gmap W), smL D 3 (D.gaugeMap Z)⟫ = ⟪toL2 D 1 a, smL D 1 (flatφ D.φ Z)⟫) →
      ∃ W₂ : HVF D.toSevenManifold 2, (vecSCP D.toSevenManifold).inclusion (by norm_num : (1 : ℝ) ≤ 2) W₂ = W :=
    fun W a hweak => by
      obtain ⟨h12, W₂, hW₂⟩ := gg_reg O W a hweak
      exact ⟨W₂, hW₂⟩
  refine ⟨k, ?_, fun χ hχ => ?_⟩
  · -- `k ⟂ 𝒮²`
    rw [Submodule.mem_orthogonal]
    intro ζ' hζ'
    rw [real_inner_comm, hk]
    have h0 : F ζ' = 0 := by
      have hg0 : O.gmap (Sol ζ') = 0 := hSol2 ζ' hζ'
      obtain ⟨W₂, hW₂⟩ := hreg (Sol ζ') 0 (fun Z hZ => by
        rw [hg0, map_zero, map_zero, inner_zero_left, inner_zero_left])
      have hg2 : O.gmap2 W₂ = 0 := by
        apply (formSCP D.toSevenManifold 3).inclusion_injective (show (0 : ℝ) ≤ 1 by norm_num)
        rw [incl_gmap2, hW₂, hg0, map_zero]
      have hT : T4 (Sol ζ') = 0 := by
        rw [← hW₂, hT4, hg2, map_zero]
      show starL2F D (toL2 D 4 (T4 (Sol ζ'))) = 0
      rw [hT, map_zero, map_zero]
    rw [h0, inner_zero_right]
  · -- the identity on smooth `χ`
    have hW := hSol1 (smL D 3 χ)
    have hweak : ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
        ⟪toL2 D 3 (O.gmap (Sol (smL D 3 χ))), smL D 3 (D.gaugeMap Z)⟫ =
          ⟪toL2 D 1 (O.gauge (smH D.toSevenManifold 3 1 χ)), smL D 1 (flatφ D.φ Z)⟫ := by
      intro Z hZ
      have h1 : ⟪smL D 3 χ - toL2 D 3 (O.gmap (Sol (smL D 3 χ))), smL D 3 (D.gaugeMap Z)⟫ = 0 :=
        hW Z hZ
      rw [inner_sub_left, sub_eq_zero] at h1
      rw [← h1, ← gauge_adj_H1 O _ Z hZ, smH_incl (by norm_num) χ hχ]
    obtain ⟨W₂, hW₂⟩ := hreg _ _ hweak
    set σ : HF D.toSevenManifold 3 1 := smH D.toSevenManifold 3 1 χ - O.gmap2 W₂ with hσ
    have hincl_σ : (formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1) σ =
        smH D.toSevenManifold 3 0 χ - O.gmap (Sol (smL D 3 χ)) := by
      rw [hσ, map_sub, smH_incl (by norm_num) χ hχ, incl_gmap2, hW₂]
    have hσL : toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) σ) =
        smL D 3 χ - toL2 D 3 (O.gmap (Sol (smL D 3 χ))) := by
      rw [hincl_σ, map_sub]
    have hmem : toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) σ) ∈ Sig D := by
      rw [hσL]; exact hW
    have hHz := Hz σ hmem
    have hPσ : O.P σ = smH D.toSevenManifold 4 0 (D.P χ) - T4 (Sol (smL D 3 χ)) := by
      rw [hσ, map_sub, O.P_sm χ hχ, ← hW₂, hT4]
    have horth : ⟪h, toL2 D 3 (O.gmap (Sol (smL D 3 χ)))⟫ = 0 := by
      rw [orth_gmap1 O _ h hh]
    rw [hPσ, hσL] at hHz
    simp only [map_sub, inner_sub_right] at hHz
    rw [horth] at hHz
    rw [inner_add_left, hk]
    have e1 : starL2F D (toL2 D 4 (smH D.toSevenManifold 4 0 (D.P χ))) =
        starL2F D (smL D 4 (D.P χ)) := rfl
    rw [e1] at hHz
    have e2 : F (smL D 3 χ) = starL2F D (toL2 D 4 (T4 (Sol (smL D 3 χ)))) := rfl
    rw [e2]
    linarith

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Core of `step3_maximal`.** If `z, h ∈ 𝒮²` satisfy `⟪z, ⋆(g - τ₀Θ'ζ)⟫ = ⟪h, ζ⟫` for every
`(ζ, g) ∈ E`, then `(z, g̃) ∈ E` for `g̃ = τ₀Θ'z + ⋆⁻¹(h + k)` and `Π ⋆(g̃ - τ₀Θ'z) = h`. -/
theorem maximal_core (O : SolvOps D) (z h : L2F D 3) (hz : z ∈ Sig D) (hh : h ∈ Sig D)
    (Hz : ∀ (ζ : L2F D 3) (g : L2F D 4), ζ ∈ Sig D →
      (∀ χ χ', IsCodiffK D 3 χ χ' → ⟪g, smL D 4 χ⟫ = ⟪ζ, smL D 3 χ'⟫) →
      ⟪z, starL2F D (g - D.τ₀ • thetaL2F D ζ)⟫ = ⟪h, ζ⟫) :
    ∃ g : L2F D 4, (∀ χ χ', IsCodiffK D 3 χ χ' → ⟪g, smL D 4 χ⟫ = ⟪z, smL D 3 χ'⟫) ∧
      ((Sig D).orthogonalProjectionOnto (starL2F D (g - D.τ₀ • thetaL2F D z)) : L2F D 3) = h := by
  have hS := (exists_starL2F D).choose_spec.1
  have hT := (exists_thetaL2F D).choose_spec
  have hSn : ∀ u, ‖starL2F D u‖ = ‖u‖ := (exists_starL2F D).choose_spec.2
  have hSi : ∀ u v, ⟪starL2F D u, starL2F D v⟫ = ⟪u, v⟫ := by
    intro u v
    let Si : L2F D 4 →ₗᵢ[ℝ] L2F D 3 := { (starL2F D).toLinearMap with norm_map' := hSn }
    exact Si.inner_map_map u v
  have Hz' : ∀ σ : HF D.toSevenManifold 3 1,
      toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) σ) ∈ Sig D →
      ⟪z, starL2F D (toL2 D 4 (O.P σ))⟫ =
        ⟪h, toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) σ)⟫ := by
    intro σ hσ
    have := Hz _ (toL2 D 4 (O.P σ) + D.τ₀ • thetaL2F D (toL2 D 3
      ((formSCP D.toSevenManifold 3).inclusion (by norm_num) σ))) hσ
      (fun χ χ' hC => weakd_H1 O σ χ χ' hC.2.2)
    rwa [add_sub_cancel_right] at this
  obtain ⟨k, hk, hkey⟩ := maximal_step O z h hh Hz'
  obtain ⟨Sinv, hSinv1, hSinv2⟩ := exists_starInv D
  set m : L2F D 3 := h + k with hm
  refine ⟨D.τ₀ • thetaL2F D z + Sinv m, fun χ χ' hC => ?_, ?_⟩
  · obtain ⟨hχ, hχ'sm, hw⟩ := hC
    let ν : TauCeti.RoughForm 𝓘₇ D.M ℝ 3 := fun x => starφ (D.φ x) Models.four_add_three (χ x)
    have hν : TauCeti.IsSmoothForm 𝓘₇ ∞ ν :=
      SolvOpsAux.isSmoothForm_starLg D (a := 4) (b := 3) (by norm_num) χ hχ
    have hdν : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv ν) :=
      SolvOpsAux.isSmoothForm_mextDeriv' hν
    let χe : TauCeti.RoughForm 𝓘₇ D.M ℝ 3 := fun x =>
      starφ (D.φ x) Models.four_add_three (atPoint (k := 4) (TauCeti.mextDeriv ν) x)
    have hχe : TauCeti.IsSmoothForm 𝓘₇ ∞ χe :=
      SolvOpsAux.isSmoothForm_starLg D (a := 4) (b := 3) (by norm_num) _ hdν
    have huniq : smL D 3 χ' = smL D 3 χe := by
      have h0 : smL D 3 χ' - smL D 3 χe = 0 := by
        refine eq_zero_of_smL_orth _ (fun w hw' => ?_)
        have e1 : ⟪smL D 3 w, smL D 3 χ'⟫ = ⟪smL D 3 w, smL D 3 χe⟫ := by
          rw [← hw w hw']
          exact codiff_explicit χ hχ w hw'
        rw [inner_sub_left, real_inner_comm (smL D 3 w) (smL D 3 χ'),
          real_inner_comm (smL D 3 w) (smL D 3 χe), e1, sub_self]
      exact sub_eq_zero.1 h0
    have hSχ : starL2F D (smL D 4 χ) = smL D 3 ν := hS χ hχ
    have hSdν : starL2F D (smL D 4 (TauCeti.mextDeriv ν)) = smL D 3 χe := hS _ hdν
    have hdec := P_add_theta_smooth ν hν
    have hPν : starL2F D (smL D 4 (D.P ν)) = smL D 3 χe -
        D.τ₀ • starL2F D (thetaL2F D (smL D 3 ν)) := by
      have : smL D 4 (D.P ν) = smL D 4 (TauCeti.mextDeriv ν) - D.τ₀ • thetaL2F D (smL D 3 ν) := by
        rw [← hdec]
        show toL2 D 4 (smH D.toSevenManifold 4 0 (D.P ν)) = _
        abel
      rw [this, map_sub, map_smul, hSdν]
    have h1 := hkey ν hν
    rw [hPν, inner_sub_right, real_inner_smul_right] at h1
    have e3 : ⟪thetaL2F D z, smL D 4 χ⟫ = ⟪z, starL2F D (thetaL2F D (smL D 3 ν))⟫ := by
      have := hSi (thetaL2F D z) (smL D 4 χ)
      rw [hSχ] at this
      rw [← this]
      exact SThetaSymm z _
    rw [inner_add_left, real_inner_smul_left, hSinv2, hSχ, e3, huniq]
    linarith
  · show ((Sig D).orthogonalProjectionOnto (starL2F D (D.τ₀ • thetaL2F D z + Sinv m -
      D.τ₀ • thetaL2F D z)) : L2F D 3) = h
    rw [add_sub_cancel_left, hSinv1]
    have e : h + k = (((⟨h, hh⟩ : Sig D)) : L2F D 3) + k := rfl
    have e2 : (Sig D).orthogonalProjectionOnto (h + k) = ⟨h, hh⟩ := by
      rw [e, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        (Submodule.orthogonalProjectionOnto_eq_zero_iff).2 hk, add_zero]
    exact congrArg Subtype.val e2

end Max

end GrpE
end Existence
end EinsteinSmallDiameter
