import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDataAux

/-!
# Aux2 of `ShellBoundsLeavesData`: `shellData_of_pieces` with the lower band (`ShellLow`)
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- `shellData_of_pieces` with `ψ'` instead of `ψ`, and with the conclusions `1 ≤ C` and `ShellLow S`. -/
theorem sbld_pieces_low {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) (hY : ∀ N, (Is N).AH = (Is 0).AH)
    (h1 : ∀ N F, ∃ om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover (Is N).P (Is N).AH) ℝ 3,
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ om ∧
      (∀ (g : coreGroup) (q : CoreCover (Is N).P (Is N).AH),
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q') om) q =
          atPoint om q) ∧
      LiftsPhiAdd (Is N) F (Scales.rc (Is N).P / 2) om)
    (h2 : ∀ N, ∃ WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) (Is N).AH.Y ℝ 2, IsTNTriple (Is N).AH WT)
    (h3 : MatchingSpec Is) (h4 : ExtGammaSpec Is) (h5 : Phi1SmallSpec Is) (h6 : ACoreSmallSpec Is)
    (h7 : ∀ N, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiProd (Is N).P (Is N).AH))
    (h8 : ∀ N (g : coreGroup) (q : CoreCover (Is N).P (Is N).AH),
      atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q')
        (phiProd (Is N).P (Is N).AH)) q = atPoint (phiProd (Is N).P (Is N).AH) q)
    (h9 : ∀ N F, ContDiff ℝ ∞ (fun n : E3 ↦ cF (Is N).P F (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩)))
    (h10 : ∀ N F (g : coreGroup) (q : CoreCover (Is N).P (Is N).AH), aCore (Is N) F (g • q) = aCore (Is N) F q) :
    ∃ (C N₀ : ℝ) (K : ℝ → ℝ), 1 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N → ∃ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) ∧ ShellLow S := by
  obtain ⟨Nm, K3, h3'⟩ := h3
  obtain ⟨C4, N4, K4, h4'⟩ := h4
  obtain ⟨C5, K5, h5'⟩ := h5
  obtain ⟨C6, K6, h6'⟩ := h6
  obtain ⟨Nε, hNε⟩ := ss_eps_le hI (1 / (16 * (|(Is 0).AH.R₁| + 1))) (by positivity)
  refine ⟨1 + |C4| + |C5| + |C6|, max (max Nm N4) Nε, fun A ↦ |K3 A| + |K4 A| + |K5 A| + |K6 A|,
    by linarith [abs_nonneg C4, abs_nonneg C5, abs_nonneg C6], fun N hN ↦ ?_⟩
  have hNm : Nm ≤ N := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hN
  have hN4 : N4 ≤ N := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hN
  have hNε' : Nε ≤ N := (le_max_right _ _).trans hN
  obtain ⟨he0, he3, heδ⟩ := hNε N hNε'
  have hL := ss_log_ge_one he0 he3
  set P := (Is N).P with hP
  set AH := (Is N).AH with hAH
  set ε := Scales.ε P with hε
  set L := Real.log (1 / ε) with hLdef
  set Cs : ℝ := 1 + |C4| + |C5| + |C6| with hCs
  have hrc : 0 < Scales.rc P := by unfold Scales.rc; exact div_pos P.LT_pos (by norm_num)
  have hgs : P.gs = ε * P.LT := by
    rw [hε]; unfold Scales.ε; field_simp [P.LT_pos.ne']
  have hR1 : AH.R₁ = (Is 0).AH.R₁ := congrArg AtiyahHitchinData.R₁ (hY N)
  have hR : P.gs * AH.R₁ < Scales.rc P / 2 := by
    rw [hR1, hgs]
    unfold Scales.rc
    have hLT := P.LT_pos
    have h1' : ε * (|(Is 0).AH.R₁| + 1) ≤ 1 / 16 := by
      have := mul_le_mul_of_nonneg_right heδ (by positivity : (0:ℝ) ≤ 16 * (|(Is 0).AH.R₁| + 1))
      rw [one_div, inv_mul_cancel₀ (by positivity)] at this
      nlinarith
    have h2' : ε * (Is 0).AH.R₁ ≤ ε * |(Is 0).AH.R₁| := mul_le_mul_of_nonneg_left (le_abs_self _) he0.le
    have h3' : ε * (Is 0).AH.R₁ < 1 / 16 := by nlinarith
    nlinarith
  have hψ := sbldPsi_smooth P AH hrc hR
  obtain ⟨Cφ, hCφ⟩ := exists_coreCorrection_inv AH
  obtain ⟨hφs, hφi, hφe, -⟩ := hCφ P
  choose om homs hominv homl using h1 N
  obtain ⟨WT, hWT⟩ := h2 N
  have hΓex := fun F ↦ h4' N hN4 WT hWT F (om F) (homl F)
  choose Γ hΓs hΓi hΓ1 hΓd hΓ2 using hΓex
  have hmatch := h3' N hNm WT hWT
  have hτ : 0 ≤ |Scales.τ₀ P| * Scales.rc P := by positivity
  have hE0 : 0 ≤ ε * L := by positivity
  have hεE : ε ≤ ε * L := by nlinarith
  have hC4 : |C4| ≤ Cs := by rw [hCs]; linarith [abs_nonneg C5, abs_nonneg C6]
  have hC5 : |C5| ≤ Cs := by rw [hCs]; linarith [abs_nonneg C4, abs_nonneg C6]
  have hC6 : |C6| ≤ Cs := by rw [hCs]; linarith [abs_nonneg C5, abs_nonneg C4]
  have hC1 : |(1:ℝ)| ≤ Cs := by rw [abs_one, hCs]; linarith [abs_nonneg C5, abs_nonneg C4, abs_nonneg C6]
  have hKabs : ∀ A, 0 ≤ |K3 A| ∧ 0 ≤ |K4 A| ∧ 0 ≤ |K5 A| ∧ 0 ≤ |K6 A| :=
    fun A ↦ ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _⟩
  -- the shell identity, on `{g_s r_Y ≥ 3r_c/4}`
  have hsplit : ∀ F (q : CoreCover P AH) (p : BulkCover (Is N).D), 3 * Scales.rc P / 4 ≤ P.gs * AH.r q.1.2 →
      (Is N).N.ν F q = Quotient.mk _ p →
      ∃ U : Set (CoreCover P AH), IsOpen U ∧ q ∈ U ∧ ∃ ℓ : CoreCover P AH → BulkCover (Is N).D,
        ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ U ∧ ℓ q = p ∧ (∀ q' ∈ U, (Is N).N.ν F q' = Quotient.mk _ (ℓ q')) ∧
        ∀ q' ∈ U, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ (phiAdd (Is N))) q' =
          atPoint (phiCore (Is N) (phi1 AH P) F) q' + atPoint (k := 3) (TauCeti.mextDeriv (Γ F)) q' +
            atPoint (sbldD (Is N) (phi1 AH P) F (om F) (Γ F)) q' := by
    intro F q p hq hν
    obtain ⟨U, hU, hqU, ℓ, hℓ, hℓq, hν', hpb⟩ := homl F q p (by linarith) hν
    have hpi : Continuous (fun q' : CoreCover P AH ↦ AH.r q'.1.2) :=
      AH.r_continuous.comp (continuous_snd.comp continuous_subtypeVal)
    have hVopen : IsOpen {q' : CoreCover P AH | 5 * Scales.rc P / 8 < P.gs * AH.r q'.1.2} :=
      isOpen_lt continuous_const (continuous_const.mul hpi)
    have hqV : q ∈ {q' : CoreCover P AH | 5 * Scales.rc P / 8 < P.gs * AH.r q'.1.2} := by
      show 5 * Scales.rc P / 8 < P.gs * AH.r q.1.2
      linarith
    refine ⟨U ∩ {q' : CoreCover P AH | 5 * Scales.rc P / 8 < P.gs * AH.r q'.1.2}, hU.inter hVopen,
      ⟨hqU, hqV⟩, ℓ, hℓ.mono Set.inter_subset_left, hℓq, fun q' hq' ↦ hν' q' hq'.1, fun q' hq' ↦ ?_⟩
    rw [hpb q' hq'.1]
    have e : sbldD (Is N) (phi1 AH P) F (om F) (Γ F) q' = shellX (Is N) (phi1 AH P) F (om F) (Γ F) q' := by
      unfold sbldD
      rw [sbldPsi_one hrc q' hq'.2.le, one_smul]
    show om F q' = phiCore (Is N) (phi1 AH P) F q' + TauCeti.mextDeriv (Γ F) q' +
      sbldD (Is N) (phi1 AH P) F (om F) (Γ F) q'
    rw [e]
    unfold shellX
    simp only [Pi.sub_apply]
    abel
  -- the bound on `D` on `[3r_c/4, 2r_c]`
  have hDlow : ∀ F, CoreChartSmall (Is N) (fun A ↦ |K3 A| + |K4 A| + |K5 A| + |K6 A|) (3 * Scales.rc P / 4)
      (2 * Scales.rc P) (sbldD (Is N) (phi1 AH P) F (om F) (Γ F)) 3
      (|Scales.τ₀ P| * Scales.rc P * (Cs * ε * L)) := by
    intro F
    have A1 := ccs_mono (hΓ2 F) (lo' := 3 * Scales.rc P / 4) (hi' := 2 * Scales.rc P) (K' := K4)
      (e' := |Scales.τ₀ P| * Scales.rc P * (C4 * ε * L)) (by linarith) le_rfl (fun A ↦ le_rfl)
    have A2 := ccs_mono (ccs_neg hmatch
      (om' := fun q ↦ (atPoint (phiProdTN P AH WT) q - atPoint (phiProd P AH) q : Alt 3))
      (fun q ↦ by
        have key : ∀ a b : Alt 3, a - b = -(b - a) := fun a b ↦ by abel
        exact key _ _))
      (lo' := 3 * Scales.rc P / 4) (hi' := 2 * Scales.rc P) (K' := K3)
      (e' := |Scales.τ₀ P| * Scales.rc P * ε) (by linarith) le_rfl (fun A ↦ le_rfl)
    have s1 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (om F - phiCoreTN (Is N) WT F - TauCeti.mextDeriv (Γ F)) := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact ((homs F).add (phiCoreTN_smooth (Is N) WT (fun i ↦ (hWT.1 i)) F hφs (h9 N F)).neg).add
        (TauCeti.isSmoothForm_mextDeriv (p := ∞) (hΓs F) (by simp)).neg
    have s2 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiProdTN P AH WT - phiProd P AH) := by
      rw [sub_eq_add_neg]
      exact (phiProdTN_smooth P AH WT hWT.1).add (h7 N).neg
    have A3 := ccs_add (om₃ := shellX (Is N) (phi1 AH P) F (om F) (Γ F)) A1 A2 s1 s2
      (fun q ↦ by
        unfold shellX
        simp only [phiCore_eq, phiCoreTN_eq, Pi.add_apply, Pi.sub_apply, atPoint]
        have key : ∀ o p t m a d : Alt 3, o - (p + m + a) - d = o - (t + m + a) - d + (t - p) := by
          intro o p t m a d; abel
        exact key _ _ _ _ _ _)
      (K₃ := fun A ↦ |K3 A| + |K4 A| + |K5 A| + |K6 A|) (e₃ := |Scales.τ₀ P| * Scales.rc P * (Cs * ε * L))
      (fun A ↦ ss_comb2' (t := |Scales.τ₀ P| * Scales.rc P) (u₁ := ε * L) (u₂ := ε) (E := ε * L)
        hτ hE0 le_rfl he0.le hεE hC4 hC1
        (by linarith [(hKabs A).1, (hKabs A).2.2.1, (hKabs A).2.2.2, abs_nonneg (K4 A), abs_nonneg (K3 A)])
        (by ring) (by ring) (by ring))
    refine ccs_congr A3 (fun q hq ↦ ?_)
    show sbldD (Is N) (phi1 AH P) F (om F) (Γ F) q = shellX (Is N) (phi1 AH P) F (om F) (Γ F) q
    unfold sbldD
    rw [sbldPsi_one hrc q (by linarith), one_smul]
  let S : ShellData (Is N) (fun A ↦ |K3 A| + |K4 A| + |K5 A| + |K6 A|) :=
    { φ₁ := phi1 AH P
      φ₁_smooth := hφs
      φ₁_inv := hφi
      φ₁_eq := hφe
      Γ := Γ
      D := fun F ↦ sbldD (Is N) (phi1 AH P) F (om F) (Γ F)
      Γ_smooth := hΓs
      D_smooth := fun F ↦ (shellX_smooth (Is N) _ F (om F) (Γ F) (homs F)
                (phiCore_smooth (Is N) F _ hφs (h7 N) (h9 N F)) (hΓs F)).fun_smul hψ
      Γ_inv := hΓi
      D_inv := fun F g q ↦ by
        have := sbldD_inv (Is N) (phi1 AH P) F (om F) (Γ F) g (hΓs F)
          (funext fun q ↦ hominv F g q)
          (phiCore_inv (Is N) F _ hφi (h8 N) (h10 N F) g) (funext fun q ↦ hΓi F g q)
        exact congrFun this q
      split := fun F q p hq hν ↦ hsplit F q p (by linarith) hν
      err := Cs * ε * L
      core_small := fun F ↦ by
        refine ccs_add (h5' N) (h6' N F) (hφs.smul _)
          ((lam123_smooth P AH).fun_smul (aCore_smooth_mfd (Is N) F (h9 N F)))
          (fun q ↦ ?_) (fun A ↦ ?_)
        · have key : ∀ a b c : Alt 3, a + b + c - a = b + c := fun a b c ↦ by abel
          exact key _ _ _
        · exact ss_comb2' (t := 1) (u₁ := ε) (u₂ := ε * L) (E := ε * L) zero_le_one he0.le hεE hE0 le_rfl hC5 hC6
            (by linarith [(hKabs A).1, (hKabs A).2.1, abs_nonneg (K5 A), abs_nonneg (K6 A)]) (by ring) (by ring) (by ring)
      Γ_small := fun F ↦ by
        refine ccs_mono (hΓ1 F) (by linarith) le_rfl (fun A ↦ ?_)
        exact ss_one' (t := Scales.rc P) (u := ε * L) (E := ε * L) hrc.le hE0 le_rfl hC4
          (by linarith [(hKabs A).1, (hKabs A).2.2.1, (hKabs A).2.2.2]) (by ring) (by ring)
      dΓ_small := fun F ↦ by
        refine ccs_mono (hΓd F) (by linarith) le_rfl (fun A ↦ ?_)
        exact ss_one' (t := 1) (u := ε * L) (E := ε * L) zero_le_one hE0 le_rfl hC4
          (by linarith [(hKabs A).1, (hKabs A).2.2.1, (hKabs A).2.2.2]) (by ring) (by ring)
      D_small := fun F ↦ ccs_mono (hDlow F) (by linarith) le_rfl (fun A ↦ le_rfl) }
  refine ⟨S, rfl, ?_⟩
  refine ⟨fun F ↦ ?_, fun F ↦ ?_, fun F ↦ hDlow F, fun F q p hq hν ↦ ?_⟩
  · refine ccs_mono (hΓ1 F) (by linarith) le_rfl (fun A ↦ ?_)
    exact ss_one' (t := Scales.rc P) (u := ε * L) (E := ε * L) hrc.le hE0 le_rfl hC4
      (by linarith [(hKabs A).1, (hKabs A).2.2.1, (hKabs A).2.2.2]) (by ring) (by ring)
  · refine ccs_mono (hΓd F) (by linarith) le_rfl (fun A ↦ ?_)
    exact ss_one' (t := 1) (u := ε * L) (E := ε * L) zero_le_one hE0 le_rfl hC4
      (by linarith [(hKabs A).1, (hKabs A).2.2.1, (hKabs A).2.2.2]) (by ring) (by ring)
  · exact hsplit F q p hq hν

end Approx
end EinsteinSmallDiameter
