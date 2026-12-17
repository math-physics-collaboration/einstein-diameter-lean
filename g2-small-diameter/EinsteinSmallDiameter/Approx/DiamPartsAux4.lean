import EinsteinSmallDiameter.Approx.DiamPartsAux3
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Curve

/-!
# Helpers for `diam_core`, part 4: `g_app`-length of a lifted curve of `Y`

`dpc_length`: if `err ≤ δ` (`δ` a constant of `exists_formInner_add_le`), a `C¹` curve `γ` of `Y` on `[0,T]` with
`g_s r_Y(γ t) < r₁` lifts to `t ↦ coreMap F (n, γ t)` whose endpoints are at `g_app`-distance `≤ 2 g_s ·` (the `g_Y`-length
of `γ`) (`dpb_speed`: `g_app ≤ 4 g_prod`, `g_prod(0,w) = g_s²|w|²`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set MeasureTheory

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem dpcLift_smooth' (P : Params) (AH : AtiyahHitchinData) (Y : CoreY) (h : Y.ah = AH) (n : E3)
    (γ : ℝ → AH.Y) (q₀ : CoreCover P AH) (T : ℝ) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₄ 1 γ (Icc 0 T))
    (hr : ∀ t ∈ Icc 0 T, P.gs * AH.r (γ t) < P.r1) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₇ 1 (dpcLift P AH n γ q₀) (Icc 0 T) := by
  subst h
  exact dpcLift_smooth P Y n γ q₀ T hγ hr

theorem dpcLift_mfderiv' (P : Params) (AH : AtiyahHitchinData) (Y : CoreY) (h : Y.ah = AH) (n : E3)
    (γ : ℝ → AH.Y) (q₀ : CoreCover P AH) (T : ℝ) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₄ 1 γ (Icc 0 T))
    (hr : ∀ t ∈ Icc 0 T, P.gs * AH.r (γ t) < P.r1) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (dpcLift P AH n γ q₀) t 1 = e37 (0, mfderiv 𝓘(ℝ, ℝ) 𝓘₄ γ t 1) := by
  subst h
  exact dpcLift_mfderiv P Y n γ q₀ T hγ hr t ht

/-- **Length of a lifted curve.** For a `C¹` curve `γ` of `Y` on `[0,T]` with `g_s r_Y(γ t) < r₁`, the curve
`t ↦ coreMap F (n, γ t)` has `g_app`-length (hence the endpoints `g_app`-distance) `≤ 2 g_s ·` the `g_Y`-length,
provided `err ≤ δ` (`δ` as in `exists_formInner_add_le`). -/
theorem dpc_length {I : ConstructionInput} {L : L4Inputs I} {K : ℝ → ℝ} (S : ApproxSolution I L K)
    (Y : CoreY) (hY : Y.ah = I.AH) (δ : ℝ)
    (hδ : ∀ w η : Existence.Alt 3, IsPositive w → formNorm w η ≤ δ →
      IsPositive (w + η) ∧ ∀ v : E7, Assembly.formInner (w + η) v v ≤ 2 ^ 2 * Assembly.formInner w v v)
    (herr : S.err ≤ δ) (F : Fam) (n : E3) (γ : ℝ → I.AH.Y) (T : ℝ) (hT : 0 ≤ T)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₄ 1 γ (Icc 0 T))
    (hr : ∀ t ∈ Icc 0 T, I.P.gs * I.AH.r (γ t) < I.P.r1) :
    riemannianEDist 𝓘₇
        (TauCeti.WithMetric.toWithMetric (Assembly.formMetricOf S.φ S.smooth S.positive)
          (L.coreMap F ⟨(n, γ 0), hr 0 ⟨le_rfl, hT⟩⟩))
        (TauCeti.WithMetric.toWithMetric (Assembly.formMetricOf S.φ S.smooth S.positive)
          (L.coreMap F ⟨(n, γ T), hr T ⟨hT, le_rfl⟩⟩)) ≤
      ENNReal.ofReal (2 * I.P.gs) * pathELength 𝓘₄ γ 0 T := by
  set g := Assembly.formMetricOf S.φ S.smooth S.positive with hg
  set q₀ : CoreCover I.P I.AH := ⟨(n, γ 0), hr 0 ⟨le_rfl, hT⟩⟩ with hq₀
  set lift := dpcLift I.P I.AH n γ q₀ with hlift
  set c : ℝ → I.sevenManifold.M := fun t ↦ L.coreMap F (lift t) with hc
  have hlsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₇ 1 lift (Icc 0 T) := dpcLift_smooth' I.P I.AH Y hY n γ q₀ T hγ hr
  have hcm : ContMDiff 𝓘₇ 𝓘₇ 1 (L.coreMap F) := (L.coreMap_smooth F).of_le (by simp)
  have hcsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₇ 1 c (Icc 0 T) := hcm.comp_contMDiffOn hlsm
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₇ 1 (fun t ↦ TauCeti.WithMetric.toWithMetric g (c t)) (Icc 0 T) :=
    (TauCeti.WithMetric.contMDiff_toWithMetric (g := g) (k := 1)).comp_contMDiffOn hcsm
  have hl0 : lift 0 = q₀ := dif_pos (hr 0 ⟨le_rfl, hT⟩)
  have hlT : lift T = ⟨(n, γ T), hr T ⟨hT, le_rfl⟩⟩ := by
    apply Subtype.ext
    exact dpcLift_val I.P I.AH n γ q₀ T (hr T ⟨hT, le_rfl⟩)
  refine (riemannianEDist_le_pathELength hsm ?_ ?_ hT).trans ?_
  · simp only [hc, hl0]
  · simp only [hc, hlT]
  rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hnhds : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hltv : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ lift t 1 = e37 (0, mfderiv 𝓘(ℝ, ℝ) 𝓘₄ γ t 1) :=
    dpcLift_mfderiv' I.P I.AH Y hY n γ q₀ T hγ hr t ht
  have hlt_at : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘₇ lift t :=
    ((hlsm.contMDiffAt hnhds).mdifferentiableAt one_ne_zero)
  have hcm_at : MDifferentiableAt 𝓘₇ 𝓘₇ (L.coreMap F) (lift t) :=
    ((hcm (lift t)).mdifferentiableAt one_ne_zero)
  have hcv : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c t 1 =
      mfderiv 𝓘₇ 𝓘₇ (L.coreMap F) (lift t) (e37 (0, mfderiv 𝓘(ℝ, ℝ) 𝓘₄ γ t 1)) := by
    have := mfderiv_comp t hcm_at hlt_at
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c t 1 =
        mfderiv 𝓘₇ 𝓘₇ (L.coreMap F) (lift t) (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ lift t 1) :=
      congrArg (fun L => L (1 : ℝ)) this
    exact h1.trans (congrArg (mfderiv 𝓘₇ 𝓘₇ (L.coreMap F) (lift t)) hltv)
  set w : TangentSpace 𝓘₄ (γ t) := mfderiv 𝓘(ℝ, ℝ) 𝓘₄ γ t 1 with hw
  have hq : lift t = ⟨(n, γ t), hr t htI⟩ := dif_pos (hr t htI)
  have hsp := dpb_speed S Y hY δ hδ herr F ⟨(n, γ t), hr t htI⟩ w
  have hspeed : Assembly.formInner (atPoint S.φ (c t)) (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c t 1)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c t 1) ≤ 2 ^ 2 * (I.P.gs ^ 2 * ‖w‖ ^ 2) := by
    rw [hcv]
    have key : ∀ q' : CoreCover I.P I.AH, q' = ⟨(n, γ t), hr t htI⟩ →
        Assembly.formInner (atPoint S.φ (L.coreMap F q')) (mfderiv 𝓘₇ 𝓘₇ (L.coreMap F) q' (e37 (0, w)))
          (mfderiv 𝓘₇ 𝓘₇ (L.coreMap F) q' (e37 (0, w))) ≤ 2 ^ 2 * (I.P.gs ^ 2 * ‖w‖ ^ 2) := by
      intro q' hq'
      subst hq'
      exact hsp
    exact key (lift t) hq
  have hnorm := Bundle.ContMDiffRiemannianMetric.norm_curveVelocity_toWithMetric g (γ := c) t
  have hcv1 : TauCeti.Manifold.curveVelocity 𝓘₇ c t = mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c t 1 := TauCeti.Manifold.curveVelocity_apply
  have hcv2 : TauCeti.Manifold.curveVelocity 𝓘₇ (TauCeti.WithMetric.toWithMetric g ∘ c) t =
      mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun t ↦ TauCeti.WithMetric.toWithMetric g (c t)) t 1 :=
    TauCeti.Manifold.curveVelocity_apply
  rw [hcv1] at hnorm
  rw [hcv2] at hnorm
  have hX : g.inner (c t) (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c t 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c t 1) ≤
      (2 * I.P.gs * ‖w‖) ^ 2 := by
    have : g.inner (c t) (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c t 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c t 1) =
        Assembly.formInner (atPoint S.φ (c t)) (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c t 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c t 1) := rfl
    rw [this]
    refine hspeed.trans (le_of_eq ?_)
    ring
  have hs : Real.sqrt (g.inner (c t) (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c t 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c t 1)) ≤
      2 * I.P.gs * ‖w‖ := by
    refine (Real.sqrt_le_sqrt hX).trans ?_
    rw [Real.sqrt_sq (by have := I.P.gs_pos; positivity)]
  rw [← ofReal_norm, hnorm, ← ofReal_norm]
  rw [← ENNReal.ofReal_mul (by have := I.P.gs_pos; positivity)]
  refine ENNReal.ofReal_le_ofReal (hs.trans (le_of_eq ?_))
  ring

end Approx
end EinsteinSmallDiameter
