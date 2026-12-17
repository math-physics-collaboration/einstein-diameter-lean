import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCoreAux3

/-!
# Helpers 4: `close3` (`CoreChartSmall` of `phiC − φ_prod`)
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

theorem sblkx_close3 {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (Kc : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ Kc A) ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S → ∀ F : Fam,
      CoreChartSmall (Is N) Kc 0 (2 * Scales.rc (Is N).P)
        (fun q ↦ (atPoint (phiC S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) 3 S.err := by
  obtain ⟨Kχ, Nχ, hKχ, hχ⟩ := sblc_chi_chart hI hY
  obtain ⟨c, Nm, hc, hmar⟩ := sblc_margin hI hY
  obtain ⟨Ng, hNg⟩ := ShellBoundsAux.sba_gs_le_rc hI
  obtain ⟨Kms, hKms, hms⟩ := sblkx_loc_smul_u
  obtain ⟨Kmd, hKmd, hmd⟩ := sblkx_loc_dsmul_u
  set Kf1 : ℝ → ℝ := fun A ↦ max 1 (Kχ A) with hKf1
  set Kf2 : ℝ → ℝ := fun A ↦ max 1 (2 * Kχ A) with hKf2
  refine ⟨fun A ↦ |K A| + Kmd 3 2 K K Kf1 c A + Kms 3 3 K Kf2 c A, max (max Nχ Nm) Ng,
    fun A ↦ add_nonneg (add_nonneg (abs_nonneg _) (hKmd _ _ _ _ _ _ _)) (hKms _ _ _ _ _ _), ?_⟩
  intro N hN S hS hL F
  have hN1 : Nχ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : Nm ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3 : Ng ≤ N := (le_max_right _ _).trans hN
  have hgs : (Is N).P.gs ≤ Scales.rc (Is N).P := hNg N hN3
  have hrc := sr_rc_pos (Is N)
  have herr : 0 ≤ S.err := by
    rw [hS, mul_assoc]; exact mul_nonneg (by linarith) (fam_epsLog_nonneg hI N)
  have hτ := sblkx_tau_rc_le hI N
  have hχs := sblkx_chi_smooth (Is N)
  have hsupp : ∀ q : CoreCover (Is N).P (Is N).AH, (Is N).P.gs * (Is N).AH.r q.1.2 < Scales.rc (Is N).P →
      shellChi (Is N) q = 0 := fun q hq ↦ sblkx_chi_zero _ hq.le
  have hmargin := hmar N hN2
  -- the three pieces
  have T1 := S.core_small F
  have hΓ' : CoreChartSmall (Is N) K (7 * Scales.rc (Is N).P / 8) (2 * Scales.rc (Is N).P) (S.Γ F) 3
      (Scales.rc (Is N).P * S.err) :=
    ccs_mono (hL.Γ_small F) (by linarith) le_rfl (fun A ↦ le_rfl)
  have hdΓ' : CoreChartSmall (Is N) K (7 * Scales.rc (Is N).P / 8) (2 * Scales.rc (Is N).P)
      (fun q ↦ atPoint (k := 2 + 1) (TauCeti.mextDeriv (S.Γ F)) q) 3 S.err :=
    ccs_mono (hL.dΓ_small F) (by linarith) le_rfl (fun A ↦ le_rfl)
  have T2 := hmd (Is N) (max_le (by linarith) (le_refl _)) (Kg := K) (Kd := K) (Kf := Kf1) (c := c) (lo := Scales.rc (Is N).P)
    (lo' := 7 * Scales.rc (Is N).P / 8) (hi := 2 * Scales.rc (Is N).P) (ℓ := Scales.rc (Is N).P) (k := 2)
    (S.Γ F) (shellChi (Is N)) 3 (le_refl _) herr hrc (S.Γ_smooth F) hχs hΓ' hdΓ'
    (fun q hq ↦ hsupp q hq) hc hmargin (fun Φ s A hΦ p hp ↦ by
      obtain ⟨h0, h1⟩ := hχ N hN1 Φ s A hΦ p hp
      refine ⟨h0.trans (le_max_left _ _), fun m hm1 hm4 ↦ (h1 m hm1 (by omega)).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hΦ.1.le hrc.le))
  have hD' : CoreChartSmall (Is N) K (7 * Scales.rc (Is N).P / 8) (2 * Scales.rc (Is N).P) (S.D F) 3
      (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err) :=
    ccs_mono (hL.D_small F) (by linarith) le_rfl (fun A ↦ le_rfl)
  have T3 := hms (Is N) (Kg := K) (Kf := Kf2) (c := c) (lo := Scales.rc (Is N).P)
    (lo' := 7 * Scales.rc (Is N).P / 8) (hi := 2 * Scales.rc (Is N).P) (k := 3)
    (S.D F) (shellChi (Is N)) 3 (le_refl _) (e := |Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err)
    (by positivity) (S.D_smooth F) hχs hD' (fun q hq ↦ hsupp q hq) hc hmargin (fun Φ s A hΦ p hp m hm ↦ by
      obtain ⟨h0, h1⟩ := hχ N hN1 Φ s A hΦ p hp
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · rw [norm_iteratedFDeriv_zero]; exact h0.trans (le_max_left _ _)
      · refine (h1 m hm0 (by omega)).trans ?_
        have hs2 := sblkx_s_le hgs hΦ
        have : s / Scales.rc (Is N).P ≤ 2 := by rw [div_le_iff₀ hrc]; linarith
        calc Kχ A * (s / Scales.rc (Is N).P) ≤ Kχ A * 2 := mul_le_mul_of_nonneg_left this (hKχ A)
          _ ≤ Kf2 A := by rw [mul_comm]; exact le_max_right _ _)
  have T3' : CoreChartSmall (Is N) (Kms 3 3 K Kf2 c) 0 (2 * Scales.rc (Is N).P)
      (fun q ↦ shellChi (Is N) q • S.D F q) 3 S.err :=
    ccs_mono T3 le_rfl le_rfl (fun A ↦ by
      have := hKms 3 3 K Kf2 c A
      nlinarith [mul_nonneg this herr, mul_nonneg this (mul_nonneg (abs_nonneg (Scales.τ₀ (Is N).P)) hrc.le),
        mul_nonneg (mul_nonneg this herr) (sub_nonneg.2 hτ)])
  -- smoothness of the pieces
  have s1 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ (atPoint (phiCore (Is N) S.φ₁ F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) := by
    have h1 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiCore (Is N) S.φ₁ F) :=
      phiCore_smooth (Is N) F S.φ₁ S.φ₁_smooth (phiProd_smooth _ _) (aCore_smooth hI N F)
    have := h1.add (phiProd_smooth (Is N).P (Is N).AH).neg
    have e : (fun q ↦ (atPoint (phiCore (Is N) S.φ₁ F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) =
        phiCore (Is N) S.φ₁ F + -phiProd (Is N).P (Is N).AH := funext fun q ↦ sub_eq_add_neg _ _
    rw [e]; exact this
  have s2 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ atPoint (k := 2 + 1) (TauCeti.mextDeriv
        (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.Γ F q')) q) :=
    TauCeti.isSmoothForm_mextDeriv (p := ∞) ((S.Γ_smooth F).fun_smul hχs) (by simp)
  have s3 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (fun q ↦ shellChi (Is N) q • S.D F q) :=
    (S.D_smooth F).fun_smul hχs
  have hmx : ∀ x : ℝ, max (x * S.err) 0 ≤ |x| * S.err := fun x ↦
    max_le (mul_le_mul_of_nonneg_right (le_abs_self x) herr) (mul_nonneg (abs_nonneg _) herr)
  have hmx' : ∀ y : ℝ, 0 ≤ y → max (y * S.err) 0 = y * S.err := fun y hy ↦
    max_eq_left (mul_nonneg hy herr)
  have key1 := ccs_add (K₃ := fun A ↦ |K A| + Kmd 3 2 K K Kf1 c A) (e₃ := S.err) T1 T2 s1 s2
    (om₃ := fun q ↦ (atPoint (phiCore (Is N) S.φ₁ F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3) +
      atPoint (k := 2 + 1) (TauCeti.mextDeriv
        (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.Γ F q')) q) (fun q ↦ rfl)
    (fun A ↦ by
      rw [hmx' _ (hKmd _ _ _ _ _ _ _)]
      nlinarith [hmx (K A)])
  have s12 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ (atPoint (phiCore (Is N) S.φ₁ F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3) +
      atPoint (k := 2 + 1) (TauCeti.mextDeriv
        (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.Γ F q')) q) := s1.add s2
  refine ccs_add (K₃ := fun A ↦ |K A| + Kmd 3 2 K K Kf1 c A + Kms 3 3 K Kf2 c A) (e₃ := S.err) key1 T3' s12 s3
    (fun q ↦ ?_) (fun A ↦ ?_)
  · show (atPoint (phiCore (Is N) S.φ₁ F) q +
      atPoint (k := 2 + 1) (TauCeti.mextDeriv (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.Γ F q')) q +
      shellChi (Is N) q • atPoint (S.D F) q : Alt 3) - atPoint (phiProd (Is N).P (Is N).AH) q = _
    show _ = (_ - _ + _) + _
    rw [show S.D F q = atPoint (S.D F) q from rfl]
    rw [add_sub_right_comm, add_sub_right_comm]
    rfl
  · rw [hmx' _ (hKms _ _ _ _ _ _)]
    have h1 := hmx (|K A| + Kmd 3 2 K K Kf1 c A)
    have h2 : |(|K A| + Kmd 3 2 K K Kf1 c A)| = |K A| + Kmd 3 2 K K Kf1 c A :=
      abs_of_nonneg (add_nonneg (abs_nonneg _) (hKmd _ _ _ _ _ _ _))
    rw [h2] at h1
    nlinarith

end Approx
end EinsteinSmallDiameter
