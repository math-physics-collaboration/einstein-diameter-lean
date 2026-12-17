import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux12
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux13
import EinsteinSmallDiameter.Approx.AtlasPartsAux5
import EinsteinSmallDiameter.Approx.AtlasPartsAux7
import EinsteinSmallDiameter.Approx.ShellReduceAux7
import EinsteinSmallDiameter.Existence.ThetaSmooth

/-!
# `sblt_dD_band`

`dD = T₁(ω) + τ₀(Θ(ω) − Θ(φ_prod))` (`sbltD_dD_eq`); in a core chart the first term is `sbltB_main`, the second is
`τ₀(Θ(R_ω) − Θ(R_prod))` (`apa7_read_id`) bounded by `apa5_theta_comp` and the `C²` norm of `R_ω − R_prod`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil BulkTorsion Existence.AtlasPartsAux5

local notation "𝓘₇" => 𝓘(ℝ, E7)

set_option maxHeartbeats 800000 in
theorem sbltD_main {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (KD : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ KD A) ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S → ∀ F : Fam,
      CoreChartSmall (Is N) KD (7 * Scales.rc (Is N).P / 8) (2 * Scales.rc (Is N).P)
        (fun q ↦ atPoint (k := 4) (TauCeti.mextDeriv (S.D F)) q) 2 (|Scales.τ₀ (Is N).P| * S.err) := by
  obtain ⟨KE, hKE0, hKE⟩ := sbltB_E_small hI K C hC
  obtain ⟨Kb, Nb, hKb0, hKb⟩ := sbltB_main hI hF hY K C hC
  obtain ⟨δ₀, hδ₀, hpc⟩ := sbltP_pos_close1
  obtain ⟨Nc, hNc⟩ := sbltB_close hI hY K C hC δ₀ hδ₀
  have hC0 : 0 < C := by linarith
  obtain ⟨Ne, hε⟩ := bt_eps_small hI (min (1 / C) (1 / 64)) (by positivity)
  set A' : ℝ → ℝ := fun A ↦ max (4 * A) (A + KE A) with hA'
  have hex : ∀ A : ℝ, ∃ Cθ : ℝ, 0 < Cθ ∧ ∀ {s : Set E7}, IsOpen s → ∀ {a b : E7 → Alt 3}, ContDiffOn ℝ 2 a s →
      ContDiffOn ℝ 2 b s → (∀ y ∈ s, a y ∈ apa5Adm (max (A' A) (A' A ^ 4))) →
      (∀ y ∈ s, b y ∈ apa5Adm (max (A' A) (A' A ^ 4))) →
      (∀ y ∈ s, ‖iteratedFDeriv ℝ 1 a y‖ₑ ≤ ENNReal.ofReal (max (A' A) 0) ∧
        ‖iteratedFDeriv ℝ 2 a y‖ₑ ≤ ENNReal.ofReal (max (A' A) 0)) →
      (∀ y ∈ s, ‖iteratedFDeriv ℝ 1 b y‖ₑ ≤ ENNReal.ofReal (max (A' A) 0) ∧
        ‖iteratedFDeriv ℝ 2 b y‖ₑ ≤ ENNReal.ofReal (max (A' A) 0)) →
      holderENormOn 2 0 s (fun x => Theta (a x) - Theta (b x)) ≤
        ENNReal.ofReal Cθ * holderENormOn 2 0 s (fun x => a x - b x) :=
    fun A => apa5_theta_comp (max (A' A) (A' A ^ 4)) (B := max (A' A) 0) (le_max_right _ _)
  choose Cθ hCθ0 hCθ using hex
  refine ⟨fun A ↦ Kb A + 5 * Cθ A * KE A, max (max Nb Nc) Ne, fun A ↦ by
    have := hKb0 A; have := hCθ0 A; have := hKE0 A; positivity, ?_⟩
  intro N hN S hS hL F Φ s A hs hΦ hr hA1 hA2 hP
  have hNb : Nb ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNc' : Nc ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNe : Ne ≤ N := (le_max_right _ _).trans hN
  have hrc := sr_rc_pos (Is N)
  obtain ⟨hε0, hε3, hεδ⟩ := hε N hNe
  have hεlog : 0 ≤ Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) :=
    mul_nonneg hε0.le (Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith))
  have hS' : S.err = C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) := by rw [hS]; ring
  have herr : S.err ≤ 1 := by
    rw [hS']
    calc _ ≤ C * (1 / C) := mul_le_mul_of_nonneg_left (hεδ.trans (min_le_left _ _)) hC0.le
      _ = 1 := by field_simp
  have herr0 : 0 ≤ S.err := by rw [hS']; positivity
  have hε64 : Scales.ε (Is N).P ≤ 1 / 64 :=
    (ChartNorm.cn_eps_le_log hε0 hε3).trans (hεδ.trans (min_le_right _ _))
  have hgs64 : (Is N).P.gs ≤ (Is N).P.LT / 64 := by
    have hLT := (Is N).P.LT_pos
    have h := hε64
    unfold Scales.ε at h
    rw [div_le_iff₀ hLT] at h
    linarith
  have hrcLT : Scales.rc (Is N).P = (Is N).P.LT / 8 := rfl
  have hLTpos := (Is N).P.LT_pos
  have hlev : ∀ p ∈ ball (0 : E7) 1, 7 * Scales.rc (Is N).P / 8 ≤ (Is N).P.gs * (Is N).AH.r (Φ p).1.2 ∧
      (Is N).P.gs * (Is N).AH.r (Φ p).1.2 < 2 * Scales.rc (Is N).P ∧
      s ≤ (Is N).P.gs * (Is N).AH.r (Φ p).1.2 := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hr p hp
    refine ⟨h1, sbltB_level_lt hI N _, ?_⟩
    rcases le_max_iff.1 h3 with h | h
    · rw [hrcLT] at h1; linarith
    · exact h
  have hA : 0 < A := by
    have hmem0 : (0 : E7) ∈ ball (0 : E7) 1 := mem_ball_self one_pos
    have hne := apa_pos_ne_zero (hP 0 hmem0)
    have h0 := AtlasPartsAux4.apa4_it_le 3 0 (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd (Is N).P (Is N).AH) p)
      (j := 0) (by norm_num) hmem0
    have h0' := h0.trans hA1
    rw [enorm_iteratedFDeriv_zero'] at h0'
    by_contra hneg
    push_neg at hneg
    rw [ENNReal.ofReal_of_nonpos hneg, le_zero_iff, enorm_eq_zero] at h0'
    exact hne h0'
  have hclose : ∀ p ∈ ball (0 : E7) 1, formNorm (atPoint (phiProd (Is N).P (Is N).AH) (Φ p))
      (atPoint (omegaOf S F) (Φ p) - atPoint (phiProd (Is N).P (Is N).AH) (Φ p)) ≤ δ₀ :=
    fun p hp ↦ hNc N hNc' S hS hL F (Φ p) (hlev p hp).1
  have hmet := sbltB_chart_metric (Is N) Φ s A δ₀ hs hpc (omegaOf S F) hA hA2 hP hclose
  have hA'1 : 4 * A ≤ A' A := le_max_left _ _
  have hA'2 : A + KE A ≤ A' A := le_max_right _ _
  have hA'pos : 0 < A' A := by linarith
  have hr' : ∀ p ∈ Metric.ball (0 : E7) 1, 3 * Scales.rc (Is N).P / 4 ≤ (Is N).P.gs * (Is N).AH.r (Φ p).1.2 ∧
      (Is N).P.gs * (Is N).AH.r (Φ p).1.2 ≤ 2 * Scales.rc (Is N).P ∧
      s ≤ max (Is N).P.gs ((Is N).P.gs * (Is N).AH.r (Φ p).1.2) := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hlev p hp
    refine ⟨by linarith, h2.le, le_max_of_le_right h3⟩
  have hE := hKE N S hS hL F Φ s A hs hΦ hr' hA1 hA2 hP
  have hsmE := sbltB_E_smooth hI N S F
  have hsmP := phiProd_smooth (Is N).P (Is N).AH
  have c1 : ContDiff ℝ 3 (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd (Is N).P (Is N).AH) p) :=
    ((ss_contDiff_chartReading Φ hΦ _ hsmP).const_smul _).of_le (by norm_cast)
  have c2 : ContDiff ℝ 3 (fun p ↦ s⁻¹ ^ 3 • chartReading Φ
      (fun q ↦ (atPoint (omegaOf S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) p) :=
    ((ss_contDiff_chartReading Φ hΦ _ hsmE).const_smul _).of_le (by norm_cast)
  have hsplit : (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (omegaOf S F) p) =
      (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd (Is N).P (Is N).AH) p) +
      (fun p ↦ s⁻¹ ^ 3 • chartReading Φ
        (fun q ↦ (atPoint (omegaOf S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) p) := by
    funext p
    simp only [Pi.add_apply]
    rw [← smul_add]
    congr 1
    have hcr : ∀ om : TauCeti.RoughForm 𝓘₇ (CoreCover (Is N).P (Is N).AH) ℝ 3, chartReading Φ om p =
        (atPoint om (Φ p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ p) := fun om => rfl
    rw [hcr, hcr (fun q ↦ (atPoint (omegaOf S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)), hcr]
    have hadd : atPoint (omegaOf S F) (Φ p) = atPoint (phiProd (Is N).P (Is N).AH) (Φ p) +
        atPoint (fun q ↦ (atPoint (omegaOf S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) (Φ p) := by
      show _ = _ + (_ - _)
      abel
    rw [hadd]
    exact sblo_aux_pullAlt_add (mfderiv 𝓘₇ 𝓘₇ Φ p) _ _
  have hC3 : holderENormOn 3 0 (ball (0 : E7) 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (omegaOf S F) p) ≤
      ENNReal.ofReal (A' A) := by
    rw [hsplit]
    refine (holderENormOn_add_le_of 3 0 _ _ _ (fun i hi x _ ↦ iteratedFDeriv_add_of_contDiff c1 c2 i hi x trivial)).trans ?_
    refine (add_le_add hA1 hE).trans ?_
    rw [← ENNReal.ofReal_add (by linarith) (mul_nonneg (hKE0 A) herr0)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : KE A * S.err ≤ KE A := by nlinarith [hKE0 A]
    linarith
  -- the torsion piece
  have hT := hKb N hNb S hS hL F Φ s A hs hΦ hr hA1 hA2 hP
  set R : E7 → Alt 3 := fun p ↦ s⁻¹ ^ 3 • chartReading Φ (omegaOf S F) p with hRdef
  set R0 : E7 → Alt 3 := fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd (Is N).P (Is N).AH) p with hR0def
  set fE : E7 → Alt 3 := fun p ↦ s⁻¹ ^ 3 • chartReading Φ
        (fun q ↦ (atPoint (omegaOf S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) p with hfE
  have hRs : ContDiff ℝ ∞ R :=
    (ss_contDiff_chartReading Φ hΦ _ (sbltD_omega_smooth hI N S F)).const_smul _
  have hR0s : ContDiff ℝ ∞ R0 := (ss_contDiff_chartReading Φ hΦ _ hsmP).const_smul _
  have hRpos : ∀ p ∈ ball (0 : E7) 1, IsPositive (R p) := fun p hp ↦ (hmet p hp).1
  have hA'pos' : 0 < A' A := by linarith
  have hmax0 : max (A' A) 0 = A' A := max_eq_left hA'pos'.le
  -- norms and jets
  have hjR : ∀ q ∈ ball (0 : E7) 1, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j R q‖ₑ ≤ ENNReal.ofReal (A' A) :=
    fun q hq j hj ↦ (AtlasPartsAux4.apa4_it_le 3 0 R hj hq).trans hC3
  have hjR0 : ∀ q ∈ ball (0 : E7) 1, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j R0 q‖ₑ ≤ ENNReal.ofReal A :=
    fun q hq j hj ↦ (AtlasPartsAux4.apa4_it_le 3 0 R0 hj hq).trans hA1
  have hnorm : ∀ {f : E7 → Alt 3} {B : ℝ} {q : E7}, ‖iteratedFDeriv ℝ 0 f q‖ₑ ≤ ENNReal.ofReal B → 0 ≤ B →
      ‖f q‖ ≤ B := by
    intro f B q h hB
    rw [enorm_iteratedFDeriv_zero', ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hB] at h
    exact h
  have hAdmR : ∀ y ∈ ball (0 : E7) 1, R y ∈ apa5Adm (max (A' A) (A' A ^ 4)) := by
    intro y hy
    have hn1 : ‖R y‖ ≤ A' A := hnorm (f := R) (B := A' A) (q := y) (hjR y hy 0 (by norm_num)) hA'pos'.le
    have hl1 : ∀ v : E7, (A' A)⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (R y) v‖ ^ 2 := by
      intro v
      refine le_trans ?_ ((hmet y hy).2 v)
      have : (A' A)⁻¹ ≤ (4 * A)⁻¹ := inv_anti₀ (by linarith) hA'1
      gcongr
    exact apa5_adm_of_lower (w := R y) (A := A' A) (hRpos y hy) hA'pos' hn1 hl1
  have hAdmR0 : ∀ y ∈ ball (0 : E7) 1, R0 y ∈ apa5Adm (max (A' A) (A' A ^ 4)) := by
    intro y hy
    have hn0 : ‖R0 y‖ ≤ A := hnorm (f := R0) (B := A) (q := y) (hjR0 y hy 0 (by norm_num)) hA.le
    have hl0 : ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (R0 y) v‖ ^ 2 := hA2 y hy
    have h1 : R0 y ∈ apa5Adm (max A (A ^ 4)) :=
      apa5_adm_of_lower (w := R0 y) (A := A) (hP y hy) hA hn0 hl0
    refine apa5_adm_mono (lt_of_lt_of_le hA (le_max_left _ _)) ?_ h1
    have hAA : A ≤ A' A := by linarith
    exact max_le_max hAA (pow_le_pow_left₀ hA.le hAA 4)
  have hBR : ∀ y ∈ ball (0 : E7) 1, ‖iteratedFDeriv ℝ 1 R y‖ₑ ≤ ENNReal.ofReal (max (A' A) 0) ∧
      ‖iteratedFDeriv ℝ 2 R y‖ₑ ≤ ENNReal.ofReal (max (A' A) 0) := fun y hy ↦ by
    rw [hmax0]; exact ⟨hjR y hy 1 (by norm_num), hjR y hy 2 (by norm_num)⟩
  have hBR0 : ∀ y ∈ ball (0 : E7) 1, ‖iteratedFDeriv ℝ 1 R0 y‖ₑ ≤ ENNReal.ofReal (max (A' A) 0) ∧
      ‖iteratedFDeriv ℝ 2 R0 y‖ₑ ≤ ENNReal.ofReal (max (A' A) 0) := fun y hy ↦ by
    have hAA : A ≤ A' A := by linarith
    rw [hmax0]
    exact ⟨(hjR0 y hy 1 (by norm_num)).trans (ENNReal.ofReal_le_ofReal hAA),
      (hjR0 y hy 2 (by norm_num)).trans (ENNReal.ofReal_le_ofReal hAA)⟩
  have hΘ := hCθ A isOpen_ball (hRs.contDiffOn.of_le (by norm_cast)) (hR0s.contDiffOn.of_le (by norm_cast))
    hAdmR hAdmR0 hBR hBR0
  have hRR0 : (fun x => R x - R0 x) = fE := by
    funext x
    have := congrFun hsplit x
    simp only [Pi.add_apply] at this
    rw [this]; simp [hfE]
  rw [hRR0] at hΘ
  have hjE : ∀ i ≤ 2, ∀ x ∈ ball (0 : E7) 1, ‖iteratedFDeriv ℝ i fE x‖ ≤ KE A * S.err := by
    intro i hi x hx
    have h := (AtlasPartsAux4.apa4_it_le 3 0 fE (by omega : i ≤ 3) hx).trans hE
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hKE0 A) herr0)] at h
    exact h
  have hholE := ShellReduceAux7.holder_of_jets (s := ball (0 : E7) 1) (f := fE) (j := 2)
    (mul_nonneg (hKE0 A) herr0) hjE
  -- the identity on the ball
  set fΘ : E7 → Alt 4 := fun p ↦ Theta (R p) - Theta (R0 p) with hfΘ
  set fT : E7 → Alt 4 := fun p ↦ s⁻¹ ^ 4 • chartReading Φ
    (fun q ↦ torsionOf (Scales.τ₀ (Is N).P) (omegaOf S F) q) p with hfT
  set fdD : E7 → Alt 4 := fun p ↦ s⁻¹ ^ 4 • chartReading Φ
    (fun q ↦ atPoint (k := 4) (TauCeti.mextDeriv (S.D F)) q) p with hfdD
  set τ := Scales.τ₀ (Is N).P with hτ
  have hid : ∀ p ∈ ball (0 : E7) 1, fdD p = fT p + τ • fΘ p := by
    intro p hp
    have hDinv : (mfderiv 𝓘₇ 𝓘₇ Φ p : E7 →L[ℝ] E7).IsInvertible :=
      Existence.be_inv_of_pos (s := s) (phiProd (Is N).P (Is N).AH) (hP p hp)
    have h1 : IsPositive (atPoint (omegaOf S F) (Φ p)) := sbltB_pos_of_reading Φ (omegaOf S F) hs (hRpos p hp)
    have h2 : IsPositive (atPoint (phiProd (Is N).P (Is N).AH) (Φ p)) := apa_phiProd_pos _ _ _
    have hread := AtlasPartsAux7b.apa7_read_id (mfderiv 𝓘₇ 𝓘₇ Φ p : E7 →L[ℝ] E7) hDinv h1 h2 τ hs
    have hq := sbltD_dD_eq hI N S F (Φ p)
    set T : E7 →L[ℝ] E7 := mfderiv 𝓘₇ 𝓘₇ Φ p with hTdef
    have hadd : ∀ (a b : Alt 4), (a + b).compContinuousLinearMap T =
        a.compContinuousLinearMap T + b.compContinuousLinearMap T :=
      fun a b ↦ sblo_aux_pullAlt_add _ a b
    have hdD : chartReading Φ (fun q ↦ atPoint (k := 4) (TauCeti.mextDeriv (S.D F)) q) p =
        (torsionOf τ (omegaOf S F) (Φ p) + τ • (Theta (atPoint (omegaOf S F) (Φ p)) -
          Theta (atPoint (phiProd (Is N).P (Is N).AH) (Φ p)))).compContinuousLinearMap T := by
      exact congrArg (fun w : Alt 4 => w.compContinuousLinearMap T) hq
    show s⁻¹ ^ 4 • chartReading Φ (fun q ↦ atPoint (k := 4) (TauCeti.mextDeriv (S.D F)) q) p =
      s⁻¹ ^ 4 • chartReading Φ (fun q ↦ torsionOf τ (omegaOf S F) q) p + τ • fΘ p
    rw [hdD, hadd, smul_add]
    congr 1
    have e5 : ∀ (a b : Alt 4), τ • (a - b) = τ • a - τ • b := fun a b => smul_sub _ _ _
    have e5' : ∀ (a b : Alt 4), τ • (a - b) = τ • a - τ • b := e5
    rw [e5]
    have hcr : ∀ om : TauCeti.RoughForm 𝓘₇ (CoreCover (Is N).P (Is N).AH) ℝ 3, chartReading Φ om p =
        (atPoint om (Φ p)).compContinuousLinearMap T := fun om => rfl
    have hRp : R p = s⁻¹ ^ 3 • (atPoint (omegaOf S F) (Φ p)).compContinuousLinearMap T := by
      show s⁻¹ ^ 3 • chartReading Φ (omegaOf S F) p = _
      rw [hcr]
    have hR0p : R0 p = s⁻¹ ^ 3 • (atPoint (phiProd (Is N).P (Is N).AH) (Φ p)).compContinuousLinearMap T := by
      show s⁻¹ ^ 3 • chartReading Φ (phiProd (Is N).P (Is N).AH) p = _
      rw [hcr]
    have hfΘp : fΘ p = Theta (R p) - Theta (R0 p) := rfl
    rw [hfΘp, hRp, hR0p]
    exact hread
  have cfΘ : ∀ x ∈ ball (0 : E7) 1, ContDiffAt ℝ 2 fΘ x := by
    intro x hx
    have hΘ2 : ∀ w : Alt 3, IsPositive w → ContDiffAt ℝ 2 Theta w := fun w hw ↦
      (contDiffOn_Theta.contDiffAt (isOpen_setOf_isPositive.mem_nhds hw)).of_le (by norm_cast)
    have hR2 : ∀ y, ContDiffAt ℝ 2 R y := fun y ↦ hRs.contDiffAt.of_le (by norm_cast)
    have hR02 : ∀ y, ContDiffAt ℝ 2 R0 y := fun y ↦ hR0s.contDiffAt.of_le (by norm_cast)
    have hT3 : ∀ y ∈ ball (0 : E7) 1, ContDiffAt ℝ 2 (fun p ↦ Theta (R p)) y := fun y hy ↦
      ContDiffAt.comp (g := Theta) (f := R) y (hΘ2 _ (hRpos y hy)) (hR2 y)
    have hT0 : ∀ y ∈ ball (0 : E7) 1, ContDiffAt ℝ 2 (fun p ↦ Theta (R0 p)) y := fun y hy ↦
      ContDiffAt.comp (g := Theta) (f := R0) y (hΘ2 _ (hP y hy)) (hR02 y)
    exact (hT3 x hx).sub (hT0 x hx)
  have cfdD : ContDiff ℝ ∞ fdD :=
    (ss_contDiff_chartReading Φ hΦ _ (TauCeti.isSmoothForm_mextDeriv (p := ∞) (S.D_smooth F) (by simp))).const_smul _
  have cfT : ∀ x ∈ ball (0 : E7) 1, ContDiffAt ℝ 2 fT x := by
    intro x hx
    have hev : fT =ᶠ[𝓝 x] fun p ↦ fdD p - τ • fΘ p := by
      filter_upwards [isOpen_ball.mem_nhds hx] with p hp
      rw [hid p hp]; abel
    exact ((cfdD.contDiffAt.of_le (by norm_cast)).sub ((cfΘ x hx).const_smul τ)).congr_of_eventuallyEq hev
  rw [holderENormOn_congr_open 2 0 isOpen_ball (g := fT + τ • fΘ) (fun p hp ↦ hid p hp)]
  refine (holderENormOn_add_le_of 2 0 _ fT (τ • fΘ) (fun i hi x hx ↦
    iteratedFDeriv_add_apply ((cfT x hx).of_le (by exact_mod_cast hi))
      (((cfΘ x hx).const_smul τ).of_le (by exact_mod_cast hi)))).trans ?_
  rw [holderENormOn_smul_of 2 0 _ τ fΘ (fun i hi x hx ↦
    iteratedFDeriv_const_smul_apply ((cfΘ x hx).of_le (by exact_mod_cast hi)))]
  have e1 : ‖τ‖ₑ = ENNReal.ofReal |τ| := by rw [← ofReal_norm, Real.norm_eq_abs]
  have hΘ' : holderENormOn 2 0 (ball (0 : E7) 1) fΘ ≤
      ENNReal.ofReal (Cθ A) * ENNReal.ofReal (((2 : ℕ) + 3) * (KE A * S.err)) :=
    hΘ.trans (mul_le_mul' (le_refl _) hholE)
  calc holderENormOn 2 0 (ball (0 : E7) 1) fT + ‖τ‖ₑ * holderENormOn 2 0 (ball (0 : E7) 1) fΘ
      ≤ ENNReal.ofReal (Kb A * (|τ| * S.err)) +
        ENNReal.ofReal |τ| * (ENNReal.ofReal (Cθ A) * ENNReal.ofReal (((2 : ℕ) + 3) * (KE A * S.err))) := by
        rw [e1]; exact add_le_add hT (mul_le_mul' (le_refl _) hΘ')
    _ = ENNReal.ofReal ((Kb A + 5 * Cθ A * KE A) * (|τ| * S.err)) := by
        have hKb' := hKb0 A
        have hCθ' := (hCθ0 A).le
        have hKE' := hKE0 A
        rw [← ENNReal.ofReal_mul (hCθ'), ← ENNReal.ofReal_mul (abs_nonneg _),
          ← ENNReal.ofReal_add (mul_nonneg hKb' (mul_nonneg (abs_nonneg _) herr0))
            (mul_nonneg (abs_nonneg _) (mul_nonneg hCθ' (mul_nonneg (by positivity) (mul_nonneg hKE' herr0))))]
        congr 1
        push_cast
        ring

end Approx
end EinsteinSmallDiameter
