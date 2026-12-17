import EinsteinSmallDiameter.Approx.AtlasBulkRawAux2
import EinsteinSmallDiameter.Approx.AtlasBulkKernelAux5
import EinsteinSmallDiameter.Approx.AtlasBulkRawAux4
import EinsteinSmallDiameter.Approx.AtlasFamilyDefs
import EinsteinSmallDiameter.Approx.Verify

/-!
# Bulk raw chart, auxiliary 3: the `RawChart` of one bulk chart

`abr_rawChart`: for one member `k`, one valid bulk piece and parameter, `raw = bulkMap ∘ Φ₂` is a `RawChart` of `bulkPsi q`
(constants `A ≥ max (A₀ + M) (2A₀)`), given the `φ_add` reading bounds `AbrAddRead` (interface to the cover clause),
the band data `TubeBounds4` and the smallness of `err`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Existence.AtlasPartsAux Assembly Curv RminLip BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- Composition of invertible differentials. -/
theorem abr_isInv_comp {a b : E7 →L[ℝ] E7} (ha : a.IsInvertible) (hb : b.IsInvertible) : (a.comp b).IsInvertible := by
  obtain ⟨ea, rfl⟩ := ha
  obtain ⟨eb, rfl⟩ := hb
  exact ⟨eb.trans ea, rfl⟩

/-- The clamp `min (max a g) L` is `1`-Lipschitz. -/
theorem abr_clamp (a b g L : ℝ) : |min (max a g) L - min (max b g) L| ≤ |a - b| := by
  have h1 : a - b ≤ |a - b| := le_abs_self _
  have h2 : b - a ≤ |a - b| := by rw [abs_sub_comm]; exact le_abs_self _
  rw [abs_le]
  constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

/-- The chart is centred at the centre of the parameter. -/
theorem abr_chartUp_zero (I : ConstructionInput) (p : BulkCover I.D) (s : ℝ) : bulkChartUp I p s 0 = p := by
  unfold bulkChartUp
  have h1 : (s * E7.coord 0 (0 : E7) / I.P.gs) = 0 := by simp
  have h2 : v16 (0 : E7) = 0 := by ext a; simp [v16]
  rw [h1, h2, smul_zero, abx_hFlow_zero]
  exact Subtype.ext (I.D.rot_zero p.1)


set_option maxHeartbeats 800000 in
/-- **The raw chart of a bulk chart** (hypotheses: see the file header). `Cp * err ≤ δ`, `|err| ≤ 1`, `gs ≤ rc`,
`c₀ ≤ 1/8`, `A ≥ A₀ + M`, `A ≥ 2A₀`. -/
theorem abr_rawChart (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) {Kt : ℝ → ℝ} {Cp δ : ℝ}
    (hT : TubeBounds4 (Sf.S k) Kt Cp)
    (hg : ∀ w η : Alt 3, IsPositive w → formNorm w η ≤ δ → IsPositive (w + η) ∧ ∀ v : E7,
        (1 / 2) * formInner w v v ≤ formInner (w + η) v v)
    (hδ : Cp * (Sf.S k).err ≤ δ) (herr : |(Sf.S k).err| ≤ 1)
    (hgs : (Is (k + Sf.N₀)).P.gs ≤ Scales.rc (Is (k + Sf.N₀)).P)
    {c₀ A₀ A : ℝ} (hA0 : 0 < A₀) (hc0 : 0 < c₀) (hc8 : c₀ ≤ 1 / 8)
    (hAM : A₀ + 2 * ((2 * (2 * c₀))⁻¹ ^ 3 * ((2 * c₀)⁻¹ ^ 3 *
        |Kt (max ((2 * (2 * c₀)) ^ 3 * A₀) (A₀ / (2 * (2 * c₀)) ^ 2))|)) ≤ A) (hA2 : 2 * A₀ ≤ A)
    (B : BulkPiece (Is (k + Sf.N₀))) (hB : BulkPieceOK (Is (k + Sf.N₀)) c₀ B)
    {q : E8} (hq : q ∈ bulkKp (Is (k + Sf.N₀)) c₀ B)
    (hA : AbrAddRead (Is (k + Sf.N₀)) c₀ A₀ (q 7) (abrPhi2 (Is (k + Sf.N₀)) c₀ (bulkCentre (Is (k + Sf.N₀)) B q) (q 7))) :
    RawChart (Sf.datum hI k) c₀ A (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) (bulkPsi (Is (k + Sf.N₀)) c₀ B q)
      (fun w => Sf.bulkMapD hI k (abrPhi2 (Is (k + Sf.N₀)) c₀ (bulkCentre (Is (k + Sf.N₀)) B q) (q 7) w)) := by
  obtain ⟨hsq, hs7⟩ := abx_kp_scale (Is (k + Sf.N₀)) c₀ B hB hq
  have hq7 : 0 < q 7 := lt_of_lt_of_le hB.2.2.1 hq.2.2.1.1
  have hρeq : (Sf.datum hI k).ρ (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) = q 7 := hq.2.2.2.symm
  set Φ₂ := abrPhi2 (Is (k + Sf.N₀)) c₀ (bulkCentre (Is (k + Sf.N₀)) B q) (q 7) with hΦ₂def
  have hΦ₂ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ₂ := abr_phi2_smooth (Is (k + Sf.N₀)) c₀ B hB q (q 7) hs7
  have hc2 : 0 < 2 * c₀ := by positivity
  have hball : ∀ p ∈ ball (0 : E7) (2 * c₀), Φ₂ p = bulkChartUp (Is (k + Sf.N₀)) (bulkCentre (Is (k + Sf.N₀)) B q) (q 7) p := fun p hp =>
    abr_phi2_eq (Is (k + Sf.N₀)) c₀ _ _ hc2 (mem_ball_zero_iff.1 hp).le
  have hv : ∀ p ∈ ball (0 : E7) (2 * c₀), ‖v16 p‖ ≤ 2 * c₀ := fun p hp =>
    (abx_v16_norm p).trans (mem_ball_zero_iff.1 hp).le
  -- the radius facts
  have hq7le : q 7 ≤ max (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D (bulkCentre (Is (k + Sf.N₀)) B q))) (Is (k + Sf.N₀)).P.gs := by
    have h1 : q 7 = rhoI (Is (k + Sf.N₀)) (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) := hq.2.2.2
    have h2 : bulkPsi (Is (k + Sf.N₀)) c₀ B q 0 = bulkMap (Is (k + Sf.N₀)) (bulkCentre (Is (k + Sf.N₀)) B q) := by
      unfold bulkPsi
      rw [acpt_sqBall_zero, abr_chartUp_zero]
    rw [h1, h2]
    unfold rhoI
    rw [bulkMap_radius]
    exact min_le_left _ _
  have hreg : ∀ p ∈ ball (0 : E7) (2 * c₀), Scales.rc (Is (k + Sf.N₀)).P ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D (Φ₂ p)) ∧
      q 7 / 2 ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D (Φ₂ p)) := by
    intro p hp
    rw [hball p hp]
    have h1 := abx_rmin_chart (Is (k + Sf.N₀)) c₀ B hB q (q 7) hs7 p (hv p hp)
    have hδ0 := hB.2.1
    refine ⟨by linarith, ?_⟩
    have h2 := abk_rmin_chart_centre (Is (k + Sf.N₀)) c₀ B hB q (q 7) hs7 p (hv p hp)
    rw [abs_of_pos hq7] at h2
    have h3 : q 7 * ‖v16 p‖ ≤ q 7 * (2 * c₀) := by gcongr; exact hv p hp
    rcases le_total (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D (bulkCentre (Is (k + Sf.N₀)) B q))) (Is (k + Sf.N₀)).P.gs with h | h
    · rw [max_eq_right h] at hq7le
      nlinarith
    · rw [max_eq_left h] at hq7le
      nlinarith
  obtain ⟨hcd, hbd, hps, hinv⟩ := abr_assemble (Is (k + Sf.N₀)) (Sf.S k) (phiAdd_smooth hI (k + Sf.N₀)) hT hg hδ herr
    (ShellBoundsAux.sba_tau_rc hI (k + Sf.N₀)) hc0 (by linarith) hq7 Φ₂ hΦ₂ hreg hA
  have hread : ∀ p, chartReading (fun w => Sf.bulkMapD hI k (Φ₂ w)) (Sf.datum hI k).φ p =
      chartReading Φ₂ (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) (Sf.S k).φ) p := by
    intro p
    rw [show (fun w => Sf.bulkMapD hI k (Φ₂ w)) = Sf.bulkMapD hI k ∘ Φ₂ from rfl,
      apa_reading_comp (Sf.datum hI k).toSevenManifold (Sf.bulkMapD hI k) (bulkMap_smooth _) Φ₂ hΦ₂ _ _]
    rfl
  have hfun : (fun p => ((Sf.datum hI k).ρ (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0))⁻¹ ^ 3 •
      chartReading (fun w => Sf.bulkMapD hI k (Φ₂ w)) (Sf.datum hI k).φ p) =
      fun p => (q 7)⁻¹ ^ 3 • chartReading Φ₂ (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) (Sf.S k).φ) p := by
    funext p; rw [hρeq, hread]
  refine ⟨fun v => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- eq
    have h1 : sqBall (2 * c₀) (sqBall c₀ v) = sqBall c₀ v :=
      acpt_sqBall_eq hc2 ((acpt_sqBall_norm_le hc0 v).trans (by linarith))
    show bulkMap (Is (k + Sf.N₀)) (bulkChartUp (Is (k + Sf.N₀)) (bulkCentre (Is (k + Sf.N₀)) B q) (sqIcc B.s₁ B.s₂ (q 7)) (sqBall c₀ v)) =
      bulkMap (Is (k + Sf.N₀)) (abrPhi2 (Is (k + Sf.N₀)) c₀ (bulkCentre (Is (k + Sf.N₀)) B q) (q 7) (sqBall c₀ v))
    unfold abrPhi2
    rw [h1, hsq]
  · -- zero
    show bulkMap (Is (k + Sf.N₀)) (abrPhi2 (Is (k + Sf.N₀)) c₀ (bulkCentre (Is (k + Sf.N₀)) B q) (q 7) 0) = bulkPsi (Is (k + Sf.N₀)) c₀ B q 0
    unfold abrPhi2 bulkPsi
    rw [acpt_sqBall_zero, acpt_sqBall_zero, hsq]
  · exact ((show ContMDiff 𝓘₇ 𝓘₇ ∞ (Sf.bulkMapD hI k) from bulkMap_smooth _).comp hΦ₂).contMDiffOn
  · intro p hp
    have hld : IsLocalDiffeomorph 𝓘₇ 𝓘₇ ∞ (Sf.bulkMapD hI k) := bulkMap_localDiffeo _
    have hf0 : ContMDiff 𝓘₇ 𝓘₇ ∞ (Sf.bulkMapD hI k) := bulkMap_smooth _
    have h1 := hld.isInvertible_mfderiv (by simp) (Φ₂ p)
    have h2 : mfderiv 𝓘₇ 𝓘₇ (fun w => Sf.bulkMapD hI k (Φ₂ w)) p =
        (mfderiv 𝓘₇ 𝓘₇ (Sf.bulkMapD hI k) (Φ₂ p)).comp (mfderiv 𝓘₇ 𝓘₇ Φ₂ p) :=
      mfderiv_comp p ((hf0.mdifferentiable (by simp)) _) ((hΦ₂.mdifferentiable (by simp)) _)
    rw [h2]
    exact abr_isInv_comp h1 (hinv p hp)
  · rw [hfun]; exact hcd
  · rw [hfun]; exact hbd.trans (ENNReal.ofReal_le_ofReal hAM)
  · intro p hp
    rw [hρeq, hread]
    refine ⟨(hps p hp).1, fun v => ?_⟩
    have hinv : A⁻¹ ≤ (2 * A₀)⁻¹ := inv_anti₀ (by positivity) hA2
    exact le_trans (by gcongr) ((hps p hp).2 v)
  · intro p hp
    rw [hρeq]
    have hρd : ∀ y, (Sf.datum hI k).ρ y = rhoI (Is (k + Sf.N₀)) y := fun y => rfl
    have hr : ∀ y, (Sf.datum hI k).ρ (Sf.bulkMapD hI k y) = min (max (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D y)) (Is (k + Sf.N₀)).P.gs) (Scales.Lb (Is (k + Sf.N₀)).P) := by
      intro y
      rw [hρd]
      unfold rhoI
      show min (max ((Is (k + Sf.N₀)).rM (bulkMap (Is (k + Sf.N₀)) y)) (Is (k + Sf.N₀)).P.gs) (Scales.Lb (Is (k + Sf.N₀)).P) = _
      rw [bulkMap_radius]
    rw [hr]
    have hq7e : q 7 = min (max (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D (bulkCentre (Is (k + Sf.N₀)) B q))) (Is (k + Sf.N₀)).P.gs) (Scales.Lb (Is (k + Sf.N₀)).P) := by
      have h1 : q 7 = rhoI (Is (k + Sf.N₀)) (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) := hq.2.2.2
      have h2 : bulkPsi (Is (k + Sf.N₀)) c₀ B q 0 = bulkMap (Is (k + Sf.N₀)) (bulkCentre (Is (k + Sf.N₀)) B q) := by
        unfold bulkPsi
        rw [acpt_sqBall_zero, abr_chartUp_zero]
      rw [h1, h2]
      unfold rhoI
      rw [bulkMap_radius]
    have hcl := abr_clamp (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D (Φ₂ p)))
      (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D (bulkCentre (Is (k + Sf.N₀)) B q))) (Is (k + Sf.N₀)).P.gs (Scales.Lb (Is (k + Sf.N₀)).P)
    rw [← hq7e] at hcl
    rw [hball p hp] at hcl ⊢
    have hlo := abk_rmin_chart_centre (Is (k + Sf.N₀)) c₀ B hB q (q 7) hs7 p (hv p hp)
    have hup := abr_rmin_chart_up (Is (k + Sf.N₀)) c₀ B hB q (q 7) hs7 p (hv p hp)
    rw [abs_of_pos hq7] at hlo hup
    have h3 : q 7 * ‖v16 p‖ ≤ q 7 * (2 * c₀) := by gcongr; exact hv p hp
    have habs : |rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D (bulkChartUp (Is (k + Sf.N₀)) (bulkCentre (Is (k + Sf.N₀)) B q) (q 7) p)) -
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D (bulkCentre (Is (k + Sf.N₀)) B q))| ≤ q 7 / 2 := by
      rw [abs_le]; constructor <;> nlinarith
    have := (abs_le.1 (hcl.trans habs))
    constructor <;> linarith [this.1, this.2]

end Approx
end EinsteinSmallDiameter
