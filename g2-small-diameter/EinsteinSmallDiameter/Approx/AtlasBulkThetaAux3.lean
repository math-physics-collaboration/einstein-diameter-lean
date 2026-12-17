import EinsteinSmallDiameter.Approx.AtlasBulkThetaAux2
import EinsteinSmallDiameter.Approx.AtlasBulkAux9
import EinsteinSmallDiameter.Approx.DiamBulkAux4

/-!
# Bulk atlas, fibre part: `θ̃` along a ray of the chart (radial value)

Along the curve `t ↦ rotB (t τ₁) (flowOf (hVec ξ) t p)` the connection form has value `g_s τ₁`:
`θ̃(hLift) = 0`, `rot_t^* θ̃ = θ̃`, `θ̃(generator) = g_s`.
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem abt_theta_hLift (I : ConstructionInput) (w : E6) (q : BulkCover I.D) :
    atPoint (thetaCover I.D).val q ![hLift I w q] = 0 := by
  have h := coord_cofr I q 0 (hLift I w q)
  rw [abx_cofr_hLift] at h
  simp only [E7.coord_ofFun, Fin.cons_zero] at h
  exact h.symm


/-- **Radial value of `θ̃`.** Along `γ(t) = rotB (t τ₁) (flowOf (hVec ξ) t p)`: `θ̃(γ') = g_s τ₁`. -/
theorem abt_ray_theta (I : ConstructionInput) (ξ : E6) (p : BulkCover I.D) (τ₁ : ℝ) {t : ℝ}
    (ht : (t, p) ∈ TauCeti.flowDomain (hVec I ξ)) :
    atPoint (thetaCover I.D).val (rotB I (t * τ₁) (TauCeti.flowOf (hVec I ξ) t p))
      ![mfderiv 𝓘(ℝ, ℝ) 𝓘₇
        (fun t' => rotB I (t' * τ₁) (TauCeti.flowOf (hVec I ξ) t' p)) t 1] = I.P.gs * τ₁ := by
  set c : ℝ → BulkCover I.D := fun t' => TauCeti.flowOf (hVec I ξ) t' p with hc
  have hJ : IsOpen {t | (t, p) ∈ TauCeti.flowDomain (hVec I ξ)} :=
    (TauCeti.isOpen_flowDomain (abx_hVec_smooth1 I ξ)).preimage (continuous_id.prodMk continuous_const)
  have hcurve := TauCeti.isMIntegralCurveOn_flowOf (abx_hVec_smooth1 I ξ) p
  have hc' := (hcurve t ht).hasMFDerivAt (hJ.mem_nhds ht)
  have hcm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘₇ c t := hc'.mdifferentiableAt
  have vc : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c t 1 = hLift I ξ (c t) := by
    have := hc'.mfderiv
    rw [this]
    change (1 : ℝ →L[ℝ] ℝ) 1 • hLift I ξ (c t) = hLift I ξ (c t)
    simp
  -- the curve in `P`
  set γ : ℝ → BulkCover I.D := fun t' => rotB I (t' * τ₁) (c t') with hγ
  set cP : ℝ → I.D.P := fun t' => (c t').1 with hcP
  have hcPd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘₇ cP t :=
    (TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff (U := bulkCoverOpens I.D)).2 hcm
  have e1 : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ cP t 1 = hLift I ξ (c t) := by
    have := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (J := 𝓘(ℝ, ℝ)) (I := 𝓘₇)
      (U := bulkCoverOpens I.D) (f := c) (x := t) (1 : ℝ)
    rw [← vc]; exact this
  set γP : ℝ → I.D.P := fun t' => I.D.rot (t' * τ₁) (cP t') with hγP
  have hJs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇ ∞ (fun x : ℝ × I.D.P => I.D.rot x.1 x.2) := I.D.rot_smooth_joint
  have hpair : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘₇) (fun t' : ℝ => (t' * τ₁, cP t')) t :=
    ((((contMDiff_id.mul contMDiff_const (n := ∞)).mdifferentiableAt (by simp)).prodMk hcPd) :)
  have hmpair : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘₇) (fun t' : ℝ => (t' * τ₁, cP t')) t 1 =
      (τ₁, hLift I ξ (c t)) := by
    have h1 := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘₇)
      (f := fun t' : ℝ => t' * τ₁) (g := cP) (x := t)
      ((contMDiff_id.mul contMDiff_const (n := ∞)).mdifferentiableAt (by simp)) hcPd
    have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘₇) (fun t' : ℝ => (t' * τ₁, cP t')) t 1 =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t' : ℝ => t' * τ₁) t 1, mfderiv 𝓘(ℝ, ℝ) 𝓘₇ cP t 1) :=
      congrArg (fun L => L (1 : ℝ)) h1
    rw [h3, e1]
    refine Prod.ext ?_ rfl
    have hd : HasDerivAt (fun t' : ℝ => t' * τ₁) τ₁ t := by
      simpa using (hasDerivAt_id' t).mul_const τ₁
    show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t' : ℝ => t' * τ₁) t 1 = τ₁
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    exact one_mul τ₁
  have hJd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇ (fun x : ℝ × I.D.P => I.D.rot x.1 x.2) (t * τ₁, cP t) :=
    hJs.mdifferentiableAt (by simp)
  have hγPv : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ γP t 1 =
      τ₁ • mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun r => I.D.rot r (cP t)) (t * τ₁) 1 +
        mfderiv 𝓘₇ 𝓘₇ (I.D.rot (t * τ₁)) (cP t) (hLift I ξ (c t)) := by
    have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘₇) (I'' := 𝓘₇) t hJd hpair
    have h2 := congrArg (fun L => L (1 : ℝ)) h1
    simp only [ContinuousLinearMap.comp_apply] at h2
    refine (show mfderiv 𝓘(ℝ, ℝ) 𝓘₇ γP t 1 = mfderiv 𝓘(ℝ, ℝ) 𝓘₇
      ((fun x : ℝ × I.D.P => I.D.rot x.1 x.2) ∘ fun t' : ℝ => (t' * τ₁, cP t')) t 1 from rfl).trans (h2.trans ?_)
    show (mfderiv (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇ (fun x : ℝ × I.D.P => I.D.rot x.1 x.2) (t * τ₁, cP t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘₇) (fun t' : ℝ => (t' * τ₁, cP t')) t 1) = _
    rw [hmpair]
    have hsplit : ((τ₁, hLift I ξ (c t)) : ℝ × E7) = τ₁ • ((1 : ℝ), (0 : E7)) + ((0 : ℝ), hLift I ξ (c t)) := by
      ext <;> simp
    rw [hsplit]
    erw [map_add, map_smul]
    rw [dbm_rotJ_fst I.D (cP t) (t * τ₁), dbm_rotJ_snd I.D (cP t) (t * τ₁)]
  -- apply `θ`
  have hθ : I.D.θ.val (γP t) ![mfderiv 𝓘(ℝ, ℝ) 𝓘₇ γP t 1] = I.P.gs * τ₁ := by
    rw [hγPv]
    show I.D.θ.val (I.D.rot (t * τ₁) (cP t)) ![_ + _] = _
    erw [dbm_alt1_add, bt_alt1_smul, dbm_rotVel I.D (cP t) (t * τ₁), dbm_theta_rot I.D (cP t) (t * τ₁) _]
    have h0 := abt_theta_hLift I ξ (c t)
    rw [bt_theta_apply] at h0
    rw [h0]; ring
  have e2 : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ γP t 1 = mfderiv 𝓘(ℝ, ℝ) 𝓘₇ γ t 1 :=
    TauCeti.Manifold.mfderiv_subtype_val_comp_apply (J := 𝓘(ℝ, ℝ)) (I := 𝓘₇)
      (U := bulkCoverOpens I.D) (f := γ) (x := t) (1 : ℝ)
  refine (bt_theta_apply I.D _ _).trans ?_
  rw [← e2]
  exact hθ

end Approx
end EinsteinSmallDiameter
