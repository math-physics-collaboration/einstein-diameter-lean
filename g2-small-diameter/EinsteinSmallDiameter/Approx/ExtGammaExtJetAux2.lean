import EinsteinSmallDiameter.Approx.ExtGammaExtJetAux1

/-!
# `ExtGammaExtJetAux2`: `θ_lin` in the frame (item J1), framed pull-backs

* `lamHat`, `thetaHat`: `λ^i` and `θ_lin` in the frame-normalised chart as explicit forms, `nxFramed θ_lin = ofSub thetaHat`
  (`thetaFramed_eq`), and `thetaHat_JB`: `‖D^m thetaHat‖ ≤ 22·2^k m̃ L · L^{-m}` on `‖ξ‖ ≤ L`.
* `framed_pull3`, `framed_pullJ0`: the frame forms of `nxPullB (baseE3 a b c)` and `nxPullB baseJ0` as wedges of `chartCoframe`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace ExtJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX

/-- `contDiffOn_nxFramed` at smoothness `∞`. -/
theorem contDiffOn_nxFramed_inf (P : Params) (n₀ : E3) {k : ℕ} (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ) {r : ℝ}
    (hom : ContDiffOn ℝ ∞ om {p : NX | ‖p.2‖ < r}) :
    ContDiffOn ℝ ∞ (nxFramed P n₀ om) {p : NX | ‖p.2‖ < r} := by
  have hpt : ContDiff ℝ ∞ (nxPt P n₀) :=
    (contDiff_const.add (((nMulL n₀).comp (lamScale P 1)).contDiff.comp contDiff_fst)).prodMk contDiff_snd
  have h1 : ContDiffOn ℝ ∞ (fun p => om (nxPt P n₀ p)) {p : NX | ‖p.2‖ < r} :=
    hom.comp hpt.contDiffOn (fun p hp => hp)
  have h2 := (ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (nxFrameL P n₀) :
      (NX [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin k]→L[ℝ] ℝ)).contDiff.comp_contDiffOn h1
  exact h2

/-- `λ^i` of `NX` in the frame-normalised chart (independent of `n₀`). -/
noncomputable def lamHat (P : Params) (i : Fin 3) (η : NX) : NX →L[ℝ] ℝ :=
  match i with
  | 0 => JFAux.pr1 0 - (P.LT / (P.L2 * P.L3) * η.1 1) • JFAux.pr1 2
  | 1 => JFAux.pr1 1
  | 2 => JFAux.pr1 2

theorem lamHat_eq (P : Params) (n₀ : E3) (i : Fin 3) (η : NX) :
    ((lamCoef P i (nxPt P n₀ η).1).comp (ContinuousLinearMap.fst ℝ E3 E3)).comp (nxFrameL P n₀) = lamHat P i η := by
  have hL2 := P.L2_pos.ne'
  have hL3 := P.L3_pos.ne'
  have hT := P.LT_pos.ne'
  refine ContinuousLinearMap.ext (fun v => ?_)
  fin_cases i
  · simp [lamCoef, lamHat, nxPt, nxFrameL, nMulL, lamScale, JFAux.pr1_apply]
    field_simp
    ring
  · simp [lamCoef, lamHat, nxPt, nxFrameL, nMulL, lamScale, JFAux.pr1_apply]
    field_simp
  · simp [lamCoef, lamHat, nxPt, nxFrameL, nMulL, lamScale, JFAux.pr1_apply]
    field_simp

/-- `θ_lin` in the frame-normalised chart. -/
noncomputable def thetaHat (P : Params) (η : NX) : NX →L[ℝ] ℝ :=
  ((-5 * Scales.mt P) * η.2 2) • lamHat P 0 η + ((3 * Scales.mt P) * η.2 0) • lamHat P 1 η -
    ((3 * Scales.mt P) * η.2 1) • lamHat P 2 η

theorem thetaFramed_eq (P : Params) (n₀ : E3) (η : NX) :
    nxFramed P n₀ (thetaLinNX P) η =
      ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (thetaHat P η) := by
  have h : ∀ i : Fin 3, (lamNX P i (nxPt P n₀ η)).compContinuousLinearMap (nxFrameL P n₀) =
      ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (lamHat P i η) := by
    intro i
    rw [← lamHat_eq P n₀ i η]
    ext v
    simp [lamNX]
  unfold nxFramed thetaLinNX thetaHat
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  have h0 := congrArg (fun T => T v) (h 0)
  have h1 := congrArg (fun T => T v) (h 1)
  have h2 := congrArg (fun T => T v) (h 2)
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.ofSubsingleton_apply_apply] at h0 h1 h2
  simp only [nxPt] at *
  simp [h0, h1, h2]
  ring

theorem norm_pr1_le' (j : Fin 3) : ‖JFAux.pr1 j‖ ≤ 1 := JFAux.norm_pr1_le j

theorem lamHat_JB (P : Params) (k : ℕ) {U : Set NX} {ξ : NX} (hξ : ‖ξ‖ ≤ P.LT) (i : Fin 3) :
    JB k U ξ P.LT 2 (lamHat P i) := by
  have hT := P.LT_pos
  have h2 : 4 * P.LT ≤ P.L2 := P.L2_ge
  have h3 : 4 * P.LT ≤ P.L3 := P.L3_ge
  have hL2 : 0 < P.L2 := by linarith
  have hL3 : 0 < P.L3 := by linarith
  have k1 : P.LT / (P.L2 * P.L3) ≤ 1 / (16 * P.LT) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul h2 h3 (by positivity) (by positivity), P.LT_pos]
  have k1' : 0 ≤ P.LT / (P.L2 * P.L3) := by positivity
  have hq : 0 ≤ 1 / (16 * P.LT) := by positivity
  have hq2 : 1 / (16 * P.LT) ≤ 2 * P.LT⁻¹ := by
    rw [one_div, mul_inv]
    have : (0:ℝ) < P.LT⁻¹ := inv_pos.mpr hT
    nlinarith
  have hqL : 1 / (16 * P.LT) * ‖ξ‖ ≤ 1 / 16 := by
    calc 1 / (16 * P.LT) * ‖ξ‖ ≤ 1 / (16 * P.LT) * P.LT := by gcongr
      _ = 1 / 16 := by field_simp
  fin_cases i
  · -- i = 0
    let Q : NX →L[ℝ] (NX →L[ℝ] ℝ) :=
      (-(P.LT / (P.L2 * P.L3))) • (JFAux.pr1 1).smulRight (JFAux.pr1 2)
    refine JB.affine hT (JFAux.pr1 0) Q (lamHat P 0) (1 / (16 * P.LT)) 2 hq ?_ ?_ ?_ ?_
    · intro η
      have e : Q η = (-(P.LT / (P.L2 * P.L3)) * JFAux.pr1 1 η) • JFAux.pr1 2 := by
        simp only [Q, smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul, neg_mul]
      rw [e, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg k1']
      have a1 : |JFAux.pr1 1 η| ≤ ‖η‖ := by
        have := (JFAux.pr1 1).le_opNorm η
        rw [Real.norm_eq_abs] at this
        exact this.trans (by have := norm_pr1_le' 1; nlinarith [norm_nonneg η])
      have a2 := norm_pr1_le' 2
      calc P.LT / (P.L2 * P.L3) * |JFAux.pr1 1 η| * ‖JFAux.pr1 2‖ ≤ (1 / (16 * P.LT)) * ‖η‖ * 1 := by
            gcongr
        _ = _ := by ring
    · intro η
      have e : Q η = (-(P.LT / (P.L2 * P.L3)) * JFAux.pr1 1 η) • JFAux.pr1 2 := by
        simp only [Q, smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul, neg_mul]
      simp only [lamHat, e, JFAux.pr1_apply]
      refine ContinuousLinearMap.ext (fun v => ?_)
      simp [JFAux.pr1_apply]
      ring
    · have := norm_pr1_le' 0
      linarith
    · simpa using hq2
  · refine JB.affine hT (JFAux.pr1 1) 0 (lamHat P 1) 0 2 le_rfl ?_ ?_ ?_ ?_
    · intro η; simp
    · intro η; simp [lamHat]
    · have := norm_pr1_le' 1
      simp; linarith
    · simp; positivity
  · refine JB.affine hT (JFAux.pr1 2) 0 (lamHat P 2) 0 2 le_rfl ?_ ?_ ?_ ?_
    · intro η; simp
    · intro η; simp [lamHat]
    · have := norm_pr1_le' 2
      simp; linarith
    · simp; positivity

theorem scal_JB (P : Params) (k : ℕ) {U : Set NX} {ξ : NX} (hξ : ‖ξ‖ ≤ P.LT) (c : ℝ) (j : Fin 3) :
    JB k U ξ P.LT (|c| * P.LT) (fun η : NX => c * η.2 j) := by
  have hT := P.LT_pos
  refine JB.affine hT 0 (c • JFAux.pr2 j) _ |c| _ (abs_nonneg c) ?_ ?_ ?_ ?_
  · intro η
    have h1 := (JFAux.pr2 j).le_opNorm η
    have h2 : ‖(JFAux.pr2 j) η‖ ≤ ‖η‖ := h1.trans (by nlinarith [norm_nonneg η, JFAux.norm_pr2_le j])
    show ‖(c • JFAux.pr2 j) η‖ ≤ |c| * ‖η‖
    rw [smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
  · intro η; simp [JFAux.pr2_apply]
  · simp
    gcongr
  · field_simp; exact le_rfl

theorem thetaHat_JB (P : Params) (k : ℕ) {U : Set NX} {ξ : NX} (hU : IsOpen U) (hξU : ξ ∈ U) (hξ : ‖ξ‖ ≤ P.LT) :
    JB k U ξ P.LT (22 * 2 ^ k * (Scales.mt P * P.LT)) (thetaHat P) := by
  have hT := P.LT_pos
  have mt0 := BulkTorsion.mt_pos P
  have t : ∀ (c : ℝ) (j i : Fin 3), JB k U ξ P.LT (1 * (|c| * P.LT) * 2 * 2 ^ k)
      (fun η => (c * η.2 j) • lamHat P i η) := fun c j i => by
    have := JB.bil hU hξU hT (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (NX →L[ℝ] ℝ) →L[ℝ] (NX →L[ℝ] ℝ))
      (β := 1) (by norm_num) (fun a b => by simpa using norm_smul_le a b) (scal_JB P k hξ c j) (lamHat_JB P k hξ i)
    simpa only [ContinuousLinearMap.lsmul_apply] using this
  have h := (((t (-5 * Scales.mt P) 2 0).add hU hξU (t (3 * Scales.mt P) 0 1)).sub hU hξU
    (t (3 * Scales.mt P) 1 2))
  have a0 : |(-5 * Scales.mt P)| = 5 * Scales.mt P := by
    rw [abs_mul, abs_of_pos mt0]; norm_num
  have a1 : |(3 * Scales.mt P)| = 3 * Scales.mt P := by
    rw [abs_mul, abs_of_pos mt0]; norm_num
  rw [a0, a1] at h
  refine JB.mono (by unfold thetaHat; exact h) hT (le_of_eq ?_)
  ring

end ExtJet
end Approx
end EinsteinSmallDiameter
