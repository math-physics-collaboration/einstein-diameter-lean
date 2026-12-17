import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux3
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux1
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRegWK1
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRegWK2
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRegWK3
import EinsteinSmallDiameter.Existence.SolvInstJetAuxN4a

/-!
# Helpers 13: Noether duality on all of `𝒴` (`B_eq_zero_iff`)

Plan. For a smooth vector field `Z` let `b_Z` be the smooth
5-form `-τ₀⁻¹ ⋆(ι_Z φ)`. Then `⟪B(0, g), Z♭⟫ = ⟪g, b_Z⟫` for every `g ∈ L²(Λ⁵)` (smooth `g` by `B_sm2`,
then density), and on `𝒴` `⟪g, b_Z⟫ = ⟪f, b_Z'⟫` (`d4_codiff`). So `Λ(f, g) = ⟪B(f,g), Z♭⟫ -
τ₀⁻¹⟪⋆f, 𝔤Z⟫` depends only on `f`, is continuous and linear in `f`, and vanishes on smooth `f`
(`B_sm`, `integral_noether`); hence it vanishes.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpDB

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

theorem castDeg_id25 (h : 2 + 5 = 7) (X : Alt (2 + 5)) : (SolvOpsAux.castDeg h X : Alt 7) = X := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [SolvOpsAux.castDeg_apply]; rfl

theorem topRatio_neg (w : Alt 3) (X : Alt 7) : topRatio w (-X) = - topRatio w X := by
  unfold topRatio
  simp only [ContinuousAlternatingMap.neg_apply, neg_div]

theorem h25 : 2 + 5 = Module.finrank ℝ E7 := by rw [G2.finrank_E7.out]
theorem h52 : 5 + 2 = Module.finrank ℝ E7 := by rw [G2.finrank_E7.out]

/-- Pointwise: `topRatio_w(α ∧ g) = ⟨g, ⋆_w α⟩_w` for a 2-form `α` and a 5-form `g`. -/
theorem pt_wedge25 (w : Alt 3) (α : Alt 2) (g : Alt 5) :
    topRatio w (ContinuousAlternatingMap.wedge α g : Alt 7) = innerKφ w g (starφ w h25 α) := by
  have h1 := GrpRWK.topRatio_wedge_gen w (a := 2) (b := 5) (by norm_num) α g
  rw [castDeg_id25] at h1
  rw [h1]
  have h2 := grpD_innerKφ_star w h25 α (starφ w h52 g)
  rw [GrpRWK.starφ_starφ_gen w h52 h25 g] at h2
  rw [← h2, L2FormsAux.innerKφ_comm]

/-- The smooth 5-form `b_Z = -τ₀⁻¹ ⋆(ι_Z φ)`. -/
noncomputable def bForm (D : G2Datum) (Z : (x : D.M) → TangentSpace 𝓘₇ x) :
    TauCeti.RoughForm 𝓘₇ D.M ℝ 5 :=
  (-D.τ₀⁻¹ : ℝ) • (fun x => starφ (D.φ x) h25
    (atPoint (k := 2) (TauCeti.RoughForm.interior Z D.φ) x) : TauCeti.RoughForm 𝓘₇ D.M ℝ 5)

theorem bForm_smooth (D : G2Datum) (Z : (x : D.M) → TangentSpace 𝓘₇ x)
    (hZ : SmoothVF D.toSevenManifold Z) : TauCeti.IsSmoothForm 𝓘₇ ∞ (bForm D Z) := by
  have hint : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.interior Z D.φ) := D.smooth.interior hZ
  have hs := SolvOpsAux.isSmoothForm_starLg D (a := 2) (b := 5) (by norm_num) _ hint
  exact (hs.smul _ : _)

variable {D : G2Datum}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- `noetherForm` with `f = 0`, evaluated on `![Z x]`: `-τ₀⁻¹ ⟨g, ⋆(ι_Zφ)⟩ = ⟨g, b_Z⟩`. -/
theorem nf_zero_pt (g : TauCeti.RoughForm 𝓘₇ D.M ℝ 5)
    (Z : (x : D.M) → TangentSpace 𝓘₇ x) (x : D.M) :
    (noetherForm D.φ D.τ₀ 0 g x) ![Z x] =
      innerKφ (D.φ x) (atPoint (k := 5) g x) (atPoint (k := 5) (bForm D Z) x) := by
  have e := SolvJetAux.nj_nf_eval D.φ D.τ₀ 0 g x (Z x)
  refine e.trans ?_
  have h0 : atPoint (k := 4) (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) x = 0 := rfl
  rw [h0, ContinuousAlternatingMap.wedge_zero_right, add_zero, topRatio_neg,
    pt_wedge25 (atPoint (k := 3) D.φ x)]
  change _ = innerKφ (atPoint (k := 3) D.φ x) (atPoint (k := 5) g x)
    ((-D.τ₀⁻¹ : ℝ) • (starφ (atPoint (k := 3) D.φ x) h25
      ((atPoint (k := 3) D.φ x).curryLeft (Z x)) : Alt 5))
  rw [L2FormsAux.innerKφ_smul_right]
  ring

theorem smooth_noether_zero (g : TauCeti.RoughForm 𝓘₇ D.M ℝ 5) (hg : TauCeti.IsSmoothForm 𝓘₇ ∞ g) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (noetherForm D.φ D.τ₀ 0 g) := by
  have : noetherForm D.φ D.τ₀ 0 g =
      fun x => SolvOpsAux.sdoB1 D x ((0 : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) x) +
        SolvOpsAux.sdoB2 D x (g x) :=
    funext fun x => SolvOpsAux.sdo_noether_eq D 0 g x
  rw [this]
  exact (SolvOpsAux.sdoB1_smooth D 0 (TauCeti.IsSmoothForm.zero (I := 𝓘₇) ∞)).add
    (SolvOpsAux.sdoB2_smooth D g hg)

/-- `⟪B(0, g), Z♭⟫ = ⟪g, b_Z⟫` for smooth `g`. -/
theorem l2_b_smooth (O : SolvOps D) (Z : (x : D.M) → TangentSpace 𝓘₇ x)
    (hZ : SmoothVF D.toSevenManifold Z) (g : TauCeti.RoughForm 𝓘₇ D.M ℝ 5)
    (hg : TauCeti.IsSmoothForm 𝓘₇ ∞ g) :
    ⟪toL2 D 1 (O.B (0, smH D.toSevenManifold 5 0 g)), smL D 1 (flatφ D.φ Z)⟫ =
      ⟪smL D 5 g, smL D 5 (bForm D Z)⟫ := by
  have h0 : (0 : HF D.toSevenManifold 4 0) =
      smH D.toSevenManifold 4 0 (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) := (smH_zero _ _ _).symm
  have hB := O.B_sm2 0 g (TauCeti.IsSmoothForm.zero (I := 𝓘₇) ∞) hg
  rw [← h0] at hB
  rw [hB]
  show ⟪smL D 1 (noetherForm D.φ D.τ₀ 0 g), smL D 1 (flatφ D.φ Z)⟫ = _
  rw [grpD_inner_one_flat _ (smooth_noether_zero g hg) Z hZ,
    inner_smL D _ _ hg (bForm_smooth D Z hZ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact nf_zero_pt g Z z.ofWithMetric

/-- `⟪B(0, g), Z♭⟫ = ⟪g, b_Z⟫` for every `g ∈ L²(Λ⁵)`. -/
theorem l2_b_all (O : SolvOps D) (Z : (x : D.M) → TangentSpace 𝓘₇ x)
    (hZ : SmoothVF D.toSevenManifold Z) (g : HF D.toSevenManifold 5 0) :
    ⟪toL2 D 1 (O.B (0, g)), smL D 1 (flatφ D.φ Z)⟫ = ⟪toL2 D 5 g, smL D 5 (bForm D Z)⟫ := by
  have hcl : IsClosed {g : HF D.toSevenManifold 5 0 |
      ⟪toL2 D 1 (O.B (0, g)), smL D 1 (flatφ D.φ Z)⟫ = ⟪toL2 D 5 g, smL D 5 (bForm D Z)⟫} :=
    isClosed_eq (((toL2 D 1).continuous.comp (O.B.continuous.comp
      (continuous_const.prodMk continuous_id))).inner continuous_const)
      ((toL2 D 5).continuous.inner continuous_const)
  refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 5 0 g)
  rintro _ ⟨w, hw, rfl⟩
  exact l2_b_smooth O Z hZ w hw

/-- A class of `L²_φ(Λᵏ)` orthogonal to all smooth classes is zero. -/
theorem eq_zero_of_smL_orth' {k : ℕ} (u : L2F D k)
    (h : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ w → ⟪u, smL D k w⟫ = 0) :
    u = 0 := by
  have hcl : IsClosed {x : HF D.toSevenManifold k 0 | ⟪u, toL2 D k x⟫ = 0} :=
    isClosed_eq (continuous_const.inner (toL2 D k).continuous) continuous_const
  have hall : ∀ x : HF D.toSevenManifold k 0, ⟪u, toL2 D k x⟫ = 0 := fun x => by
    refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold k 0 x)
    rintro _ ⟨α, hα, rfl⟩
    exact h α hα
  have := hall ((toL2 D k).symm u)
  simpa using this

/-- Every smooth 1-form is `Z♭` for a smooth vector field `Z`. -/
theorem exists_smooth_flat (θ : TauCeti.RoughForm 𝓘₇ D.M ℝ 1) (hθ : TauCeti.IsSmoothForm 𝓘₇ ∞ θ) :
    ∃ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z ∧ flatφ D.φ Z = θ := by
  refine ⟨fun x => pcSharp (atPoint (k := 3) D.φ x) (atPoint (k := 1) θ x), ?_, ?_⟩
  · exact cpcA_sharp_smooth D.φ D.smooth D.positive θ hθ
  · funext x
    exact pcFlat_pcSharp _ _

/-- **Key identity of Noether duality on `𝒴`:** `⟪B(f, g), Z♭⟫ = τ₀⁻¹⟪⋆f, 𝔤Z⟫` whenever `df = g` weakly. -/
theorem key_Y (O : SolvOps D) (S : L2F D 4 →L[ℝ] L2F D 3)
    (hS : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      S (smL D 4 w) = smL D 3 (fun x => starφ (D.φ x) Models.four_add_three (w x)))
    (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z)
    (f : HF D.toSevenManifold 4 0) (g : HF D.toSevenManifold 5 0) (hfg : O.d4 f = incl5 g) :
    ⟪toL2 D 1 (O.B (f, g)), smL D 1 (flatφ D.φ Z)⟫ =
      D.τ₀⁻¹ * ⟪S (toL2 D 4 f), smL D 3 (D.gaugeMap Z)⟫ := by
  obtain ⟨b', hb'1, hb'⟩ := GrpRWK.codiffK_gen D (k := 4) (l := 2) (by norm_num) (bForm D Z)
    (bForm_smooth D Z hZ)
  let c : L2F D 1 := smL D 1 (flatφ D.φ Z)
  let m : HF D.toSevenManifold 4 0 → ℝ := fun f' =>
    ⟪toL2 D 1 (O.B (f', 0)), c⟫ + ⟪toL2 D 4 f', smL D 4 b'⟫ -
      D.τ₀⁻¹ * ⟪S (toL2 D 4 f'), smL D 3 (D.gaugeMap Z)⟫
  have hmc : Continuous m := by
    refine ((((toL2 D 1).continuous.comp (O.B.continuous.comp
      (continuous_id.prodMk continuous_const))).inner continuous_const).add
      ((toL2 D 4).continuous.inner continuous_const)).sub
      (continuous_const.mul ((S.continuous.comp (toL2 D 4).continuous).inner continuous_const))
  have hcl : IsClosed {f' : HF D.toSevenManifold 4 0 | m f' = 0} := isClosed_eq hmc continuous_const
  have hm0 : ∀ f' : HF D.toSevenManifold 4 0, m f' = 0 := fun f' => by
    refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 4 0 f')
    rintro _ ⟨w, hw, rfl⟩
    have hdw : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv w) :=
      SolvOpsAux.isSmoothForm_mextDeriv' hw
    have hsplit : ((smH D.toSevenManifold 4 0 w, smH D.toSevenManifold 5 0 (TauCeti.mextDeriv w)) :
        HF D.toSevenManifold 4 0 × HF D.toSevenManifold 5 0) =
        (smH D.toSevenManifold 4 0 w, 0) + (0, smH D.toSevenManifold 5 0 (TauCeti.mextDeriv w)) := by
      simp
    have h1 : ⟪toL2 D 1 (O.B (smH D.toSevenManifold 4 0 w, smH D.toSevenManifold 5 0
        (TauCeti.mextDeriv w))), c⟫ = D.τ₀⁻¹ * ⟪S (smL D 4 w), smL D 3 (D.gaugeMap Z)⟫ := by
      rw [O.B_sm w hw]
      show ⟪smL D 1 _, _⟫ = D.τ₀⁻¹ * ⟪S (smL D 4 w), _⟫
      rw [grpD_inner_one_flat _ (grpD_smooth_noether w hw) Z hZ,
        grpD_inner_star_gauge S hS w hw Z hZ, integral_noether D w hw Z hZ]
    have h2 := l2_b_smooth O Z hZ _ hdw
    have h3 := hb' w hw
    rw [hsplit, map_add, map_add, inner_add_left] at h1
    show ⟪toL2 D 1 (O.B (smH D.toSevenManifold 4 0 w, 0)), c⟫ +
      ⟪toL2 D 4 (smH D.toSevenManifold 4 0 w), smL D 4 b'⟫ -
      D.τ₀⁻¹ * ⟪S (toL2 D 4 (smH D.toSevenManifold 4 0 w)), smL D 3 (D.gaugeMap Z)⟫ = 0
    have e1 : toL2 D 4 (smH D.toSevenManifold 4 0 w) = smL D 4 w := rfl
    rw [e1]
    have h2' : ⟪toL2 D 1 (O.B (0, smH D.toSevenManifold 5 0 (TauCeti.mextDeriv w))), c⟫ =
        ⟪smL D 4 w, smL D 4 b'⟫ := h2.trans h3
    have h1' : ⟪toL2 D 1 (O.B (smH D.toSevenManifold 4 0 w, 0)), c⟫ +
        ⟪toL2 D 1 (O.B (0, smH D.toSevenManifold 5 0 (TauCeti.mextDeriv w))), c⟫ =
        D.τ₀⁻¹ * ⟪S (smL D 4 w), smL D 3 (D.gaugeMap Z)⟫ := h1
    rw [h2'] at h1'
    linarith
  have hsplit : ((f, g) : HF D.toSevenManifold 4 0 × HF D.toSevenManifold 5 0) = (f, 0) + (0, g) := by
    simp
  have e1 := l2_b_all O Z hZ g
  have e2 := GrpRWK.d4_codiff_aux O f g hfg (bForm D Z) b' (bForm_smooth D Z hZ) hb'
  have e3 := hm0 f
  show ⟪toL2 D 1 (O.B (f, g)), c⟫ = _
  rw [hsplit, map_add, map_add, inner_add_left, e1, e2]
  have e3' : ⟪toL2 D 1 (O.B (f, 0)), c⟫ + ⟪toL2 D 4 f, smL D 4 b'⟫ -
      D.τ₀⁻¹ * ⟪S (toL2 D 4 f), smL D 3 (D.gaugeMap Z)⟫ = 0 := e3
  linarith

/-- **`B_eq_zero_iff` (abstract form).** For `(f, g)` with `O.d4 f = incl5 g`:
`B(f, g) = 0` iff `⟪⋆f, 𝔤Z⟫ = 0` for every smooth `Z`. -/
theorem B_zero_iff_aux (O : SolvOps D) (S : L2F D 4 →L[ℝ] L2F D 3)
    (hS : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      S (smL D 4 w) = smL D 3 (fun x => starφ (D.φ x) Models.four_add_three (w x)))
    (f : HF D.toSevenManifold 4 0) (g : HF D.toSevenManifold 5 0) (hfg : O.d4 f = incl5 g) :
    O.B (f, g) = 0 ↔ ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
      ⟪S (toL2 D 4 f), smL D 3 (D.gaugeMap Z)⟫ = 0 := by
  constructor
  · intro h Z hZ
    have := key_Y O S hS Z hZ f g hfg
    rw [h, map_zero, inner_zero_left] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (inv_ne_zero D.τ₀_ne)
  · intro h
    have hu : toL2 D 1 (O.B (f, g)) = 0 := by
      refine eq_zero_of_smL_orth' _ fun θ hθ => ?_
      obtain ⟨Z, hZ, rfl⟩ := exists_smooth_flat θ hθ
      rw [key_Y O S hS Z hZ f g hfg, h Z hZ, mul_zero]
    exact (toL2 D 1).injective (by simpa using hu)

end GrpDB
end Existence
end EinsteinSmallDiameter
