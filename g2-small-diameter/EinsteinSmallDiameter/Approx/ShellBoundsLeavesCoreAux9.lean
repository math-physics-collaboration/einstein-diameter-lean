import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCoreAux7
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCoreAux8

/-!
# Helpers 9: `shell_torsion3` (`CoreChartSmall` of `T₁(phiC)`)
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- `τ₀ < 0`. -/
theorem sblkx_tau_neg (I : ConstructionInput) {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (N : ℕ) :
    Scales.τ₀ (Is N).P < 0 := by
  unfold Scales.τ₀ Scales.mt
  have := (Is N).P.L2_pos
  have h3 := (Is N).P.L3_pos
  have := (Is N).P.LT_pos
  have : 0 < (Is N).P.LT / (2 * (Is N).P.L2 * (Is N).P.L3) := by positivity
  linarith

/-- Lowering the order of a `CoreChartSmall` bound from `3` to `2`. -/
theorem sblkx_ccs_lower {I : ConstructionInput} {K : ℝ → ℝ} {lo hi : ℝ} {k : ℕ}
    {om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k} {e : ℝ} (he : 0 ≤ e)
    (h : CoreChartSmall I K lo hi om 3 e) : CoreChartSmall I (fun A ↦ 5 * |K A|) lo hi om 2 e := by
  intro Φ s A hs hΦ hr hA1 hA2 hP
  have h0 := h Φ s A hs hΦ hr hA1 hA2 hP
  have hM : 0 ≤ |K A| * e := mul_nonneg (abs_nonneg _) he
  have h1 : holderENormOn 3 0 (ball 0 1) (fun p ↦ s⁻¹ ^ k • chartReading Φ om p) ≤ ENNReal.ofReal (|K A| * e) :=
    h0.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) he))
  have := sblkx_hold_lower hM h1
  convert this using 2
  ring

theorem sblkx_torsion3 {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (Kt : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ Kt A) ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S → ∀ F : Fam,
      CoreChartSmall (Is N) Kt (Scales.rc (Is N).P / 2) (2 * Scales.rc (Is N).P)
        (fun q ↦ torsionOf (Scales.τ₀ (Is N).P) (phiC S F) q) 2 (|Scales.τ₀ (Is N).P| * S.err) := by
  obtain ⟨Kc, Nc, hKc0, hKc⟩ := sblkx_close3 hI hF hY K C hC
  obtain ⟨δ₂, hδ₂, Kθ, hKθ0, hθ⟩ := sblkx_theta_chart Kc hKc0
  obtain ⟨X, Nx, hX, hpw⟩ := sblkx_pos_pw hI hF hY K C hC
  obtain ⟨Ne, hNe⟩ := sblkx_err_small hI C X δ₂ hδ₂
  obtain ⟨Ne1, hNe1⟩ := sblkx_err_small hI C 1 1 one_pos
  obtain ⟨KD, ND, hKD0, hKD⟩ := sblt_dD_band hI hF hY K C hC
  obtain ⟨Kχ, Nχ, hKχ, hχ⟩ := sblc_chi_chart hI hY
  obtain ⟨c, Nm, hc, hmar⟩ := sblc_margin hI hY
  obtain ⟨Ng, hNgle⟩ := ShellBoundsAux.sba_gs_le_rc hI
  obtain ⟨Kmd, hKmd, hmd⟩ := sblkx_loc_dsmul_u
  set Kf1 : ℝ → ℝ := fun A ↦ max 1 (Kχ A) with hKf1
  set Kg : ℝ → ℝ := fun A ↦ 5 * |K A| with hKg
  refine ⟨fun A ↦ Kθ A + Kmd 2 3 Kg KD Kf1 c A,
    max (max (max (max Nc Nx) (max Ne Ne1)) (max ND Nχ)) (max Nm Ng),
    fun A ↦ add_nonneg (hKθ0 A) (hKmd _ _ _ _ _ _ _), ?_⟩
  intro N hN S hS hL F
  have hNa : Nc ≤ N := by
    refine le_trans ?_ hN; simp only [le_max_iff, le_refl, true_or, or_true]
  have hNb : Nx ≤ N := by
    refine le_trans ?_ hN; simp only [le_max_iff, le_refl, true_or, or_true]
  have hNc : Ne ≤ N := by
    refine le_trans ?_ hN; simp only [le_max_iff, le_refl, true_or, or_true]
  have hNd : Ne1 ≤ N := by
    refine le_trans ?_ hN; simp only [le_max_iff, le_refl, true_or, or_true]
  have hNe' : ND ≤ N := by
    refine le_trans ?_ hN; simp only [le_max_iff, le_refl, true_or, or_true]
  have hNf : Nχ ≤ N := by
    refine le_trans ?_ hN; simp only [le_max_iff, le_refl, true_or, or_true]
  have hNg : Nm ≤ N := by
    refine le_trans ?_ hN; simp only [le_max_iff, le_refl, true_or, or_true]
  have hNh : Ng ≤ N := by
    refine le_trans ?_ hN; simp only [le_max_iff, le_refl, true_or, or_true]
  have hrc := sr_rc_pos (Is N)
  have herr : 0 ≤ S.err := by
    rw [hS, mul_assoc]; exact mul_nonneg (by linarith) (fam_epsLog_nonneg hI N)
  have herr1 : S.err ≤ 1 := by
    have := hNe1 N hNd; rw [← hS] at this; linarith
  have hτ : Scales.τ₀ (Is N).P < 0 := sblkx_tau_neg (Is N) hI N
  set cτ : ℝ := |Scales.τ₀ (Is N).P| with hcτ
  have hcτpos : 0 < cτ := abs_pos.2 hτ.ne
  have hτc : Scales.τ₀ (Is N).P = -cτ := by rw [hcτ, abs_of_neg hτ]; ring
  have hχs := sblkx_chi_smooth (Is N)
  have hsupp : ∀ q : CoreCover (Is N).P (Is N).AH, (Is N).P.gs * (Is N).AH.r q.1.2 < Scales.rc (Is N).P →
      shellChi (Is N) q = 0 := fun q hq ↦ sblkx_chi_zero _ hq.le
  have hgs : (Is N).P.gs ≤ Scales.rc (Is N).P := hNgle N hNh
  -- positivity and closeness
  have hpwN := fun F' (q : CoreCover (Is N).P (Is N).AH) ↦ hpw N (le_trans (by
    simp only [le_max_iff, le_refl, true_or, or_true]) hN) S hS hL F' q
  have hsm := (sblkx_smooth hI N S F)
  have hposC : ∀ q, IsPositive (atPoint (phiC S F) q) := fun q ↦ (hpwN F q).2.1
  have hptC : ∀ q, formNorm (atPoint (phiProd (Is N).P (Is N).AH) q)
      (atPoint (phiC S F) q - atPoint (phiProd (Is N).P (Is N).AH) q) ≤ δ₂ := by
    intro q
    have h1 := (hpwN F q).1
    have h2 := hNe N hNc
    rw [← hS] at h2
    exact h1.trans h2
  -- the `Θ`-term
  have hcl : CoreChartSmall (Is N) Kc (Scales.rc (Is N).P / 2) (2 * Scales.rc (Is N).P)
      (fun q ↦ (atPoint (phiC S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) 3 S.err :=
    ccs_mono (hKc N hNa S hS hL F) (by linarith) le_rfl (fun A ↦ le_rfl)
  have T1 := hθ (Is N) (phiC S F) (Scales.rc (Is N).P / 2) (2 * Scales.rc (Is N).P) cτ S.err hcτpos herr herr1
    hsm.1 hposC hptC hcl
  -- the `d(χ_c D)`-term
  have hΓ' : CoreChartSmall (Is N) Kg (7 * Scales.rc (Is N).P / 8) (2 * Scales.rc (Is N).P) (S.D F) 2
      (Scales.rc (Is N).P * (cτ * S.err)) := by
    have := sblkx_ccs_lower (mul_nonneg (mul_nonneg hcτpos.le hrc.le) herr) (hL.D_small F)
    refine ccs_mono this (by linarith) le_rfl (fun A ↦ ?_)
    nlinarith [mul_nonneg hcτpos.le hrc.le]
  have hdD' := hKD N hNe' S hS hL F
  have T2 := hmd (Is N) (max_le (by linarith) (le_refl _)) (Kg := Kg) (Kd := KD) (Kf := Kf1) (c := c) (lo := Scales.rc (Is N).P)
    (lo' := 7 * Scales.rc (Is N).P / 8) (hi := 2 * Scales.rc (Is N).P) (ℓ := Scales.rc (Is N).P) (k := 3)
    (S.D F) (shellChi (Is N)) 2 (by norm_num) (e := cτ * S.err) (mul_nonneg hcτpos.le herr) hrc (S.D_smooth F) hχs
    hΓ' hdD' (fun q hq ↦ hsupp q hq) hc (hmar N hNg) (fun Φ s A hΦ p hp ↦ by
      obtain ⟨h0, h1⟩ := hχ N hNf Φ s A hΦ p hp
      refine ⟨h0.trans (le_max_left _ _), fun m hm1 hm4 ↦ (h1 m hm1 (by omega)).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hΦ.1.le hrc.le))
  have T2' : CoreChartSmall (Is N) (Kmd 2 3 Kg KD Kf1 c) (Scales.rc (Is N).P / 2) (2 * Scales.rc (Is N).P)
      (fun q ↦ atPoint (k := 4) (TauCeti.mextDeriv
        (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.D F q')) q) 2 (cτ * S.err) :=
    ccs_mono T2 (by linarith) le_rfl (fun A ↦ le_rfl)
  -- smoothness
  have s1 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ (cτ • Theta (atPoint (phiC S F) q) - cτ • Theta (atPoint (phiProd (Is N).P (Is N).AH) q) : Alt 4)) := by
    have h1 := (isSmoothForm_Theta (phiC S F) hsm.1 hposC).smul cτ
    have h2 := (isSmoothForm_Theta (phiProd (Is N).P (Is N).AH) (phiProd_smooth _ _)
      (fun q ↦ apa_phiProd_pos (Is N).P (Is N).AH q)).smul cτ
    have := h1.add h2.neg
    have e : (fun q ↦ (cτ • Theta (atPoint (phiC S F) q) - cτ • Theta (atPoint (phiProd (Is N).P (Is N).AH) q) : Alt 4)) =
        cτ • ofPt (fun x ↦ Theta (atPoint (k := 3) (phiC S F) x)) +
          -(cτ • ofPt (fun x ↦ Theta (atPoint (k := 3) (phiProd (Is N).P (Is N).AH) x))) :=
      funext fun q ↦ sub_eq_add_neg _ _
    rw [e]; exact this
  have s2 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ atPoint (k := 4) (TauCeti.mextDeriv
        (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.D F q')) q) :=
    TauCeti.isSmoothForm_mextDeriv (p := ∞) ((S.D_smooth F).fun_smul hχs) (by simp)
  refine ccs_add (K₃ := fun A ↦ Kθ A + Kmd 2 3 Kg KD Kf1 c A) (e₃ := |Scales.τ₀ (Is N).P| * S.err) T1 T2' s1 s2
    (fun q ↦ ?_) (fun A ↦ ?_)
  · -- the torsion identity
    have hψ : atPoint (k := 4) (psiProd (Is N).P (Is N).AH) q = Theta (atPoint (phiProd (Is N).P (Is N).AH) q) :=
      (theta_phiProd _ _ q).symm
    show atPoint (k := 4) (TauCeti.mextDeriv (phiC S F)) q - Scales.τ₀ (Is N).P • Theta (atPoint (phiC S F) q) = _
    rw [sblkx_dphiC hI N S F q, hψ]
    show _ = (cτ • Theta (atPoint (phiC S F) q) - cτ • Theta (atPoint (phiProd (Is N).P (Is N).AH) q)) +
      atPoint (k := 4) (TauCeti.mextDeriv
        (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.D F q')) q
    exact sblkx_alg _ _ hτc (Theta (atPoint (phiProd (Is N).P (Is N).AH) q)) (Theta (atPoint (phiC S F) q))
      (atPoint (k := 4) (TauCeti.mextDeriv
        (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.D F q')) q)
  · rw [← hcτ]
    have hK1 := hKθ0 A
    have hK2 := hKmd 2 3 Kg KD Kf1 c A
    have h1 : max (Kθ A * (cτ * S.err)) 0 = Kθ A * (cτ * S.err) :=
      max_eq_left (mul_nonneg hK1 (mul_nonneg hcτpos.le herr))
    have h2 : max (Kmd 2 3 Kg KD Kf1 c A * (cτ * S.err)) 0 = Kmd 2 3 Kg KD Kf1 c A * (cτ * S.err) :=
      max_eq_left (mul_nonneg hK2 (mul_nonneg hcτpos.le herr))
    rw [h1, h2]
    linarith

end Approx
end EinsteinSmallDiameter
