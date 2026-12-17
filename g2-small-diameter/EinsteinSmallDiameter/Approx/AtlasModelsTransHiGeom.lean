import EinsteinSmallDiameter.Approx.AtlasModelsTransHiAlg
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAux1
import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux4

/-!
# Transitions of the bulkHigh model charts, part 3: geometry of the model charts

Hypotheses on the model (`TrhModel`: margin to ALL base planes on every chart ball, allowed maps induced) and on the
scales (`TrhScale`), and the chart facts at an admissible centre that the transitions need: lift of the centre,
flow domain on the radial rays, smoothness, base identity in the BCH form, `rmin`/`varrho` lower bounds (the
hypotheses of `hiB_theta_close`). All from L1/L2 of `AtlasModelsBulkHighReadingAux1`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **Model hypotheses of the transitions** (model `m`, size parameter `R` of its admissible set, base point `y₀`,
scale `s`): every chart ball `B(v, rad v)` keeps distance `≥ 1/(2R)` from ALL rescaled base planes (not only from
the deleted set of `m`), and the allowed maps are induced by `Π̂`. Satisfied by `hiMV` (`trh_model_V`) and `hiMIV`
(`trh_model_IV`, window argument). -/
structure TrhModel (P : Params) (y₀ : H) (s : ℝ) (m : FlatModel) (R : ℝ) : Prop where
  margin : ∀ v ∈ m.Adm R, ∀ y ∈ ball v (m.rad v), 1 / (2 * R) ≤ infDist y (⋃ Q ∈ mdlLall P y₀ s, (Q : Set E7))
  allowed_sub : m.allowed ⊆ inducedMaps P y₀ s

/-- **Scale hypotheses of the transitions** at scale `s`, size `R` (all hold in the upper bulk for `R ≤ hiRX`, tail:
`trh_tail`). -/
structure TrhScale (I : ConstructionInput) (s R : ℝ) : Prop where
  pos : 0 < s
  le_Lb : s ≤ Scales.Lb I.P
  LT_le : I.P.LT ≤ s / R
  R_small : 16 * I.P.R ≤ I.P.LT
  mt_le : Scales.mt I.P * s ≤ 1 / 2
  R_ge : 2 ≤ R

variable {I : ConstructionInput} {p₀ : BulkCover I.D} {s : ℝ} {m : FlatModel} {R : ℝ}

/-- `rad v > 0` and `rad v ≤ 1` at admissible centres. -/
theorem trh_rad_pos (hR : 0 < R) {v : E7} (hv : v ∈ m.Adm R) : 0 < m.rad v ∧ m.rad v ≤ 1 := by
  have h1 : 0 < 1 / R := by positivity
  have h2 := hv.2
  exact ⟨lt_min one_pos (by linarith), min_le_left _ _⟩

/-- Margin along the radial segments of a chart ball: `s/(2R) ≤ s · dist(v + t y, all planes)`. -/
theorem trh_geo_seg (hm : TrhModel I.P (bulkProj I.D p₀) s m R) (hsc : TrhScale I s R) {v : E7}
    (hv : v ∈ m.Adm R) {y : E7} (hy : y ∈ ball (0 : E7) (m.rad v)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    s / (2 * R) ≤ s * infDist (v + t • y) (⋃ Q ∈ mdlLall I.P (bulkProj I.D p₀) s, (Q : Set E7)) := by
  have hmem : v + t • y ∈ ball v (m.rad v) := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have := mem_ball_zero_iff.1 hy
    nlinarith [ht.2, norm_nonneg y]
  have := hm.margin v hv _ hmem
  have hs := hsc.pos
  calc s / (2 * R) = s * (1 / (2 * R)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this hs.le

/-- The margin constant `s/(2R)` exceeds `R_P` and `L_T/64`. -/
theorem trh_geo_c (hsc : TrhScale I s R) : I.P.R < s / (2 * R) ∧ I.P.LT / 64 ≤ s / (2 * R) := by
  have h1 := hsc.LT_le
  have h2 := hsc.R_small
  have hT := I.P.LT_pos
  have hR : 0 < R := by linarith [hsc.R_ge]
  have e : s / (2 * R) = (s / R) / 2 := by field_simp
  constructor <;> rw [e] <;> linarith

/-- **G1.** The centre `π(p₀)·exp(s v_H)` of an admissible chart has a lift (so `mdlCentre` is a real
lift, `mdl_proj_centre`). Plan: `mdl_rmin_ge_infDist` at `y = hExpAt …` (base coordinates by `mdl_base_coord` with
`t = 1`, `toE6.symm (toE6 y₀) = y₀`), margin `trh_geo_seg` with `t = 0`, `trh_geo_c`, then `mdl_lift_exists`. -/
theorem trh_geo_lift (hm : TrhModel I.P (bulkProj I.D p₀) s m R) (hsc : TrhScale I s R) {v : E7}
    (hv : v ∈ m.Adm R) :
    ∃ c : BulkCover I.D, bulkProj I.D c = hExpAt I.P (bulkProj I.D p₀) (s • v16 v) := by
  have hR0 : 0 < R := by linarith [hsc.R_ge]
  have hseg := trh_geo_seg hm hsc hv (y := 0) (mem_ball_self (trh_rad_pos hR0 hv).1) (t := 0) ⟨le_rfl, zero_le_one⟩
  simp only [zero_smul, add_zero] at hseg
  obtain ⟨hc1, -⟩ := trh_geo_c hsc
  apply mdl_lift_exists
  refine lt_of_lt_of_le hc1 (hseg.trans ?_)
  apply mdl_rmin_ge_infDist I.P (bulkProj I.D p₀) _ hsc.pos v
  intro j
  unfold hExpAt
  rw [mul_sub, mdl_base_coord]
  simp only [Equiv.symm_apply_apply, one_mul]
  ring

/-- **G2.** Flow domain on the radial rays of the chart ball. Plan: `mdl_flowDomain_model` with
`c = s/(2R)` (`trh_geo_c`, `trh_geo_seg`, `trh_geo_lift`) gives time `1`; times in `[0,1]` by
`TauCeti.ordConnected_setOf_mem_flowDomain` and `TauCeti.mem_flowDomain_zero (abx_hVec_smooth1 …)`. -/
theorem trh_geo_flow (hm : TrhModel I.P (bulkProj I.D p₀) s m R) (hsc : TrhScale I s R) {v : E7}
    (hv : v ∈ m.Adm R) :
    ∀ y ∈ ball (0 : E7) (m.rad v), ∀ τ ∈ Icc (0 : ℝ) 1,
      (τ, mdlCentre I p₀ s v) ∈ TauCeti.flowDomain (hVec I (s • v16 y)) := by
  intro y hy τ hτ
  obtain ⟨hc1, -⟩ := trh_geo_c hsc
  have h1 : ((1 : ℝ), mdlCentre I p₀ s v) ∈ TauCeti.flowDomain (hVec I (s • v16 y)) :=
    mdl_flowDomain_model I p₀ hsc.pos v y hc1 (trh_geo_lift hm hsc hv) (fun t ht => trh_geo_seg hm hsc hv hy ht)
  have hv1 := abx_hVec_smooth1 I (s • v16 y)
  have h0 := TauCeti.mem_flowDomain_zero hv1 (mdlCentre I p₀ s v)
  exact (TauCeti.ordConnected_setOf_mem_flowDomain (hVec I (s • v16 y)) (mdlCentre I p₀ s v)).out h0 h1 hτ

/-- **G3.** The chart map is smooth on the chart ball: `abx_chart_smoothAt` with `w = id` and G2 at
`τ = 1`; `ContMDiffAt` on the open ball gives `ContMDiffOn`. -/
theorem trh_geo_smooth (hm : TrhModel I.P (bulkProj I.D p₀) s m R) (hsc : TrhScale I s R) {v : E7}
    (hv : v ∈ m.Adm R) :
    ContMDiffOn 𝓘₇ 𝓘₇ ∞ (bulkChartUp I (mdlCentre I p₀ s v) s) (ball 0 (m.rad v)) := by
  intro y hy
  exact (abx_chart_smoothAt I _ s (w := fun v => v) contDiff_id
    (trh_geo_flow hm hsc hv y hy 1 ⟨zero_le_one, le_rfl⟩)).contMDiffWithinAt

/-- **G4.** Base identity in the BCH form: for `y` in the chart ball,
`toE6 π(Φ_v y) = cf(s y_H, cf(s v_H, u₀, 1), 1)` with `u₀ = toE6 π(p₀)`. Plan: `abx_chartUp_base` (G2 at `τ = 1`),
`mdl_proj_centre` (G1), `hExpAt` unfolds to `toE6.symm (abxCFt …)`, `Equiv.apply_symm_apply`. -/
theorem trh_geo_base (hm : TrhModel I.P (bulkProj I.D p₀) s m R) (hsc : TrhScale I s R) {v : E7}
    (hv : v ∈ m.Adm R) :
    ∀ y ∈ ball (0 : E7) (m.rad v), toE6 (bulkProj I.D (bulkChartUp I (mdlCentre I p₀ s v) s y)) =
      abxCFt I.P (s • v16 y) (abxCFt I.P (s • v16 v) (toE6 (bulkProj I.D p₀)) 1) 1 := by
  intro y hy
  rw [abx_chartUp_base I _ s y (trh_geo_flow hm hsc hv y hy 1 ⟨zero_le_one, le_rfl⟩),
    mdl_proj_centre I p₀ s v (trh_geo_lift hm hsc hv)]
  unfold abxBase hExpAt
  rw [Equiv.apply_symm_apply]

/-- **G5.** The `rmin`/`varrho` hypotheses of `hiB_theta_close` on the chart ball, in the form used
there (`abxBase` of the centre): `L_T/64 ≤ rmin` and `s/(2R) ≤ varrho = min(rmin, L_b)`. Plan: `abxBase P s u y` is by
definition `abxCFt P (s • v16 y) u 1`; with `u = toE6 π(c_v) = cf(s v_H, u₀, 1)` (G1, `mdl_proj_centre`) the base
coordinates are `L_i u₀^i + s (v + y)_i` (`mdl_base_coord` twice), so `mdl_rmin_ge_infDist` at `v + y` and
`hm.margin` (`v + y ∈ ball v (rad v)`) give `rmin ≥ s/(2R)`; `trh_geo_c`; `s/(2R) ≤ s ≤ L_b`. -/
theorem trh_geo_rmin (hm : TrhModel I.P (bulkProj I.D p₀) s m R) (hsc : TrhScale I s R) {v : E7}
    (hv : v ∈ m.Adm R) :
    ∀ y ∈ ball (0 : E7) (m.rad v),
      I.P.LT / 64 ≤ rmin I.P.L2 I.P.L3 I.P.LT
        (toE6.symm (abxBase I.P s (toE6 (bulkProj I.D (mdlCentre I p₀ s v))) y)) ∧
      s / (2 * R) ≤ varrho I.P (toE6.symm (abxBase I.P s (toE6 (bulkProj I.D (mdlCentre I p₀ s v))) y)) := by
  intro y hy
  have hb : toE6 (bulkProj I.D (mdlCentre I p₀ s v)) = abxCFt I.P (s • v16 v) (toE6 (bulkProj I.D p₀)) 1 := by
    rw [mdl_proj_centre I p₀ s v (trh_geo_lift hm hsc hv)]
    unfold hExpAt
    exact Equiv.apply_symm_apply _ _
  rw [hb]
  have hseg := trh_geo_seg hm hsc hv hy (t := 1) ⟨zero_le_one, le_rfl⟩
  rw [one_smul] at hseg
  have hr : s / (2 * R) ≤ rmin I.P.L2 I.P.L3 I.P.LT
      (toE6.symm (abxBase I.P s (abxCFt I.P (s • v16 v) (toE6 (bulkProj I.D p₀)) 1) y)) := by
    refine hseg.trans ?_
    apply mdl_rmin_ge_infDist I.P (bulkProj I.D p₀) _ hsc.pos (v + y)
    intro j
    unfold abxBase
    rw [mul_sub, mdl_base_coord, mdl_base_coord]
    simp only [Equiv.symm_apply_apply, one_mul, map_add]
    ring
  have hR1 : (1 : ℝ) ≤ 2 * R := by linarith [hsc.R_ge]
  have hsl : s / (2 * R) ≤ Scales.Lb I.P :=
    (div_le_self hsc.pos.le hR1).trans hsc.le_Lb
  exact ⟨(trh_geo_c hsc).2.trans hr, le_min hr hsl⟩

end Approx
end EinsteinSmallDiameter
