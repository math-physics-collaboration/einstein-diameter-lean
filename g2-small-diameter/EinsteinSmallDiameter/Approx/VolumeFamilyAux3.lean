import EinsteinSmallDiameter.Approx.VolumeFamilyAux1
import EinsteinSmallDiameter.Approx.VolumeBulk
import EinsteinSmallDiameter.Approx.VolumeBase
import EinsteinSmallDiameter.Approx.VolumeDefs
import EinsteinSmallDiameter.Approx.DiamBulkParts

/-!
# Helpers for `VolumeFamily`: the bulk tubes
-/

open MeasureTheory Set Filter
open scoped ENNReal Manifold Topology ContDiff

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil

variable {Is : ℕ → ConstructionInput}

theorem vfa_bulkProj_smul (I : ConstructionInput) (g : Pihat) (p : BulkCover I.D) :
    bulkProj I.D (g • p) = (g.1 : H → H) (bulkProj I.D p) := by
  show ((I.D.proj (I.D.lift g p.1) : HcircOpens) : H) = _
  rw [I.D.proj_lift]
  rfl

/-- The set of base points of `E6` lying in `volBoxG` is measurable. -/
theorem vfa_measurable_box : MeasurableSet {z : E6 | toE6.symm z ∈ volBoxG} := by
  have hc : ∀ z : E6, (toE6.symm z).y1 = z.ofLp 0 ∧ (toE6.symm z).y2 = z.ofLp 1 ∧ (toE6.symm z).y3 = z.ofLp 2 ∧
      (toE6.symm z).y4 = z.ofLp 3 ∧ (toE6.symm z).y5 = z.ofLp 4 ∧ (toE6.symm z).y6 = z.ofLp 5 := fun z => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← toE6_c0, Equiv.apply_symm_apply]
    · rw [← toE6_c1, Equiv.apply_symm_apply]
    · rw [← toE6_c2, Equiv.apply_symm_apply]
    · rw [← toE6_c3, Equiv.apply_symm_apply]
    · rw [← toE6_c4, Equiv.apply_symm_apply]
    · rw [← toE6_c5, Equiv.apply_symm_apply]
  have : {z : E6 | toE6.symm z ∈ volBoxG} = {z : E6 | 0 ≤ z.ofLp 0 ∧ z.ofLp 0 ≤ 4 ∧ 0 ≤ z.ofLp 1 ∧ z.ofLp 1 ≤ 2 ∧
      0 ≤ z.ofLp 2 ∧ z.ofLp 2 ≤ 2 ∧ 0 ≤ z.ofLp 3 ∧ z.ofLp 3 ≤ 4 ∧ 0 ≤ z.ofLp 4 ∧ z.ofLp 4 ≤ 4 ∧
      0 ≤ z.ofLp 5 ∧ z.ofLp 5 ≤ 2} := by
    ext z
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc z
    simp only [mem_setOf_eq, volBoxG, h1, h2, h3, h4, h5, h6]
  rw [this]
  refine IsClosed.measurableSet ?_
  simp only [setOf_and]
  repeat' apply IsClosed.inter
  all_goals exact isClosed_le (by fun_prop) (by fun_prop)

/-- The bulk part with `L_T/4 ≤ r ≤ t` is contained in the part over a fundamental box. -/
theorem vfa_bulk_sub (I : ConstructionInput) (t : ℝ) (x : I.sevenManifold.M) (h1 : I.P.LT / 4 ≤ I.rM x)
    (h2 : I.rM x ≤ t) :
    x ∈ bulkOver I {z : E6 | toE6.symm z ∈ volBoxG ∧ I.P.LT / 4 ≤ rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z) ∧
      rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z) ≤ t} := by
  obtain ⟨p, hp, hr⟩ := bulk_far_points I x h1
  obtain ⟨π, hπ, hbox⟩ := vb_box_cover' (bulkProj I.D p)
  let g : Pihat := ⟨π, hπ⟩
  refine ⟨g • p, ?_, (bulkMap_invariant I g p).trans hp⟩
  show toE6.symm (toE6 (bulkProj I.D (g • p))) ∈ volBoxG ∧ _
  rw [vfa_bulkProj_smul, Equiv.symm_apply_apply]
  have hrm := rmin_Pihat (L2 := I.P.L2) (L3 := I.P.L3) (LT := I.P.LT) hπ (bulkProj I.D p)
  refine ⟨hbox, ?_, ?_⟩
  · rw [show ((g.1 : H → H)) = π from rfl, hrm, hr]; exact h1
  · rw [show ((g.1 : H → H)) = π from rfl, hrm, hr]; exact h2

/-- `vol{L_T/4 ≤ r ≤ t} ≤ C (t/L_b)² g_s L_T² L_b⁴` (proof of `vol_bulk_tube'`). -/
theorem vfa_vol_bulk_tube (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) : VolBulkSpec hI Sf := by
  obtain ⟨Cm, k₀, hCm⟩ := bulk_speed_far hI hF Sf Yc hY
  refine ⟨Real.sqrt (max Cm 0) ^ 7 * (2 * Real.pi) * 18432, k₀, fun k hk t ht1 ht2 => ?_⟩
  set I := Is (k + Sf.N₀) with hIdef
  have hgs := fam_gs_lt hI (k + Sf.N₀)
  have hLb := fam_LT_lt hI (k + Sf.N₀)
  have hτ := fam_τ₀_ne (Is := Is) (k + Sf.N₀)
  have hLT := I.P.LT_pos
  have hL2 := I.P.L2_pos
  have hL3 := I.P.L3_pos
  have hgs0 := I.P.gs_pos
  have hLD : (Sf.datum hI k).LT = I.P.LT := rfl
  have hLbD : (Sf.datum hI k).Lb = Scales.Lb I.P := rfl
  have hLb2 : Scales.Lb I.P ^ 2 = I.P.L2 * I.P.L3 := Real.sq_sqrt (by positivity)
  rw [hLD] at ht1
  set B : Set E6 := {z : E6 | toE6.symm z ∈ volBoxG ∧ I.P.LT / 4 ≤ rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z) ∧
      rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z) ≤ t} with hB
  have hBm : MeasurableSet B := by
    have hc : Continuous (fun z : E6 => rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z)) :=
      (continuous_rmin I.P.L2_pos I.P.L3_pos I.P.LT_pos).comp continuous_toE6_symm
    have h1 : MeasurableSet {z : E6 | I.P.LT / 4 ≤ rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z)} :=
      (isClosed_le continuous_const hc).measurableSet
    have h2 : MeasurableSet {z : E6 | rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z) ≤ t} :=
      (isClosed_le hc continuous_const).measurableSet
    exact vfa_measurable_box.inter (h1.inter h2)
  have hR : ∀ z ∈ B, I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z) := fun z hz => by
    have := I.P.R_lt_LT; have := hz.2.1; linarith
  have hcmp : ∀ p : BulkCover I.D, toE6 (bulkProj I.D p) ∈ B → ∀ v : E7,
      Assembly.formInner (atPoint (Sf.S k).φ (bulkMap I p)) (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) p v)
        (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) p v) ≤ max Cm 0 * coframeSq p v := by
    intro p hp v
    have hp1 := hp.2.1
    rw [Equiv.symm_apply_apply] at hp1
    have h := hCm k hk p (by simp only [Scales.rc]; linarith) v
    refine h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    positivity
  have hup := bulkVol_upper (Sf.S k) hgs hLb hτ B hBm hR (max Cm 0) (le_max_right _ _) hcmp
  have hsub : {z : TauCeti.WithMetric (Assembly.formMetric (Sf.datum hI k)) |
      (Sf.datum hI k).LT / 4 ≤ (Sf.datum hI k).r z.ofWithMetric ∧ (Sf.datum hI k).r z.ofWithMetric ≤ t} ⊆
      {z | z.ofWithMetric ∈ bulkOver I B} := fun z hz => vfa_bulk_sub I t z.ofWithMetric hz.1 hz.2
  have htube := vb_tube_meas' I.P.L2 I.P.L3 I.P.LT t hL2 hL3 hLT (by linarith)
  have hBsub : B ⊆ {z : E6 | toE6.symm z ∈ volBoxG ∧ rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z) ≤ t} :=
    fun z hz => ⟨hz.1, hz.2.2⟩
  have hvB : volume B ≤ ENNReal.ofReal (18432 * (t / I.P.L2) * (t / I.P.L3)) :=
    le_trans (measure_mono hBsub) htube
  have hmul : ENNReal.ofReal (Real.sqrt (max Cm 0) ^ 7 * (2 * Real.pi * I.P.gs * I.P.LT ^ 2 * I.P.L2 ^ 2 * I.P.L3 ^ 2)) *
      volume B ≤ ENNReal.ofReal (Real.sqrt (max Cm 0) ^ 7 * (2 * Real.pi * I.P.gs * I.P.LT ^ 2 * I.P.L2 ^ 2 * I.P.L3 ^ 2)) *
      ENNReal.ofReal (18432 * (t / I.P.L2) * (t / I.P.L3)) := by gcongr
  refine le_trans (measure_mono hsub) (hup.trans (hmul.trans ?_))
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hvr : volRef (Sf.datum hI k) = I.P.gs * I.P.LT ^ 2 * (I.P.L2 * I.P.L3) ^ 2 := by
    unfold volRef
    rw [hLbD, show Scales.Lb I.P ^ 4 = (Scales.Lb I.P ^ 2) ^ 2 by ring, hLb2]; rfl
  rw [hLbD, hvr, div_pow, hLb2]
  apply le_of_eq
  field_simp

end Approx
end EinsteinSmallDiameter
