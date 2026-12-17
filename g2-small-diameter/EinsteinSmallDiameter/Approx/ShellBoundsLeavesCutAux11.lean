import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCutAux10
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCutAux3
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs
import EinsteinSmallDiameter.Approx.PointRefLeaves
import EinsteinSmallDiameter.Approx.CoreCorrectionAuxB
import EinsteinSmallDiameter.Approx.ShellSplit

/-!
# `sblcx_main`: the radius `g_s r_Y` in admissible charts

Everything `sblc_rY_chart`, `sblc_chi_chart` and `sblc_margin` need about `f = g_s r_Y ∘ Φ` for a `CoreAdmB` chart.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace SblcAux

open Construction Existence Nil AHEndModel Models
open ShellReduceAux Phi1RR2

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem sblcx_main {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (Kr : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ Kr A) ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (Φ : E7 → CoreCover (Is N).P (Is N).AH) (s A : ℝ),
      CoreAdmB (Is N) 0 (2 * Scales.rc (Is N).P) Φ s A →
      0 < s ∧ s ≤ 2 * Scales.rc (Is N).P ∧
      (∀ p ∈ ball (0 : E7) 1, (Is N).P.gs * (Is N).AH.r (Φ p).1.2 ≤ 2 * Scales.rc (Is N).P) ∧
      ContinuousOn (fun v ↦ (Is N).P.gs * (Is N).AH.r (Φ v).1.2) (ball 0 1) ∧
      (∀ p ∈ ball (0 : E7) 1, Scales.rc (Is N).P / 2 ≤ (Is N).P.gs * (Is N).AH.r (Φ p).1.2 →
        ContDiffAt ℝ 4 (fun v ↦ (Is N).P.gs * (Is N).AH.r (Φ v).1.2) p) ∧
      (∀ p ∈ ball (0 : E7) 1, Scales.rc (Is N).P / 2 ≤ (Is N).P.gs * (Is N).AH.r (Φ p).1.2 →
        ∀ m : ℕ, 1 ≤ m → m ≤ 4 →
        ‖iteratedFDeriv ℝ m (fun v ↦ (Is N).P.gs * (Is N).AH.r (Φ v).1.2) p‖ ≤ Kr A * s) := by
  obtain ⟨C₁, A₀, hC₁, hphi⟩ := phi1_refReading hI hY
  obtain ⟨e₀, he₀, hend⟩ := sblcx_end_reading
  obtain ⟨R, hR⟩ := sblcx_cpt_bound (Is 0).AH
  have hRN : ∀ N : ℕ, ∀ (P : Params) (q : E3 × (Is N).AH.Y) (s : ℝ), 0 < s → ¬ (2 * (Is N).AH.R₁ < (Is N).AH.r q.2) →
      s ≤ P.gs * max 1 ((Is N).AH.r q.2) → ∀ v ∈ ball (0 : E7) 1, (Is N).AH.r (refChart' P (Is N).AH q s v).2 ≤ R := by
    intro N
    suffices H : ∀ AH' : AtiyahHitchinData, AH' = (Is 0).AH → ∀ (P : Params) (q : E3 × AH'.Y) (s : ℝ), 0 < s →
        ¬ (2 * AH'.R₁ < AH'.r q.2) → s ≤ P.gs * max 1 (AH'.r q.2) →
        ∀ v ∈ ball (0 : E7) 1, AH'.r (refChart' P AH' q s v).2 ≤ R from H _ (hY N)
    intro AH' h
    subst h
    exact hR
  set Rb : ℝ := |(Is 0).AH.R₁| + |R| with hRb
  have hRb0 : 0 ≤ Rb := by positivity
  obtain ⟨Nε, hNε⟩ := ss_eps_le hI (1 / (128 * (Rb + 1))) (by positivity)
  choose Kc hKc using fun A : ℝ ↦ ccs_of_pointRef A A₀ 1 3 (le_refl 3)
  set e : ℝ := ((3 : ℕ) + 3 : ℝ) * e₀ with he
  have he0 : 0 ≤ e := by positivity
  refine ⟨fun A ↦ Kc A * e, Nε, fun A ↦ mul_nonneg (hKc A).1 he0, fun N hN Φ s A hadm ↦ ?_⟩
  obtain ⟨hεpos, hε3, hεδ⟩ := hNε N hN
  obtain ⟨hs, hΦ, hreg, hA1, hA2, hA3⟩ := hadm
  have hrc := sr_rc_pos (Is N)
  set ρ := Scales.rc (Is N).P with hρ
  have hgsP := (Is N).P.gs_pos
  have hLT : (Is N).P.LT = 8 * ρ := by simp only [hρ, Scales.rc]; ring
  have hgs : (Is N).P.gs = Scales.ε (Is N).P * (8 * ρ) := by
    unfold Scales.ε; rw [← hLT]; field_simp [(Is N).P.LT_pos.ne']
  have hR1 : (Is N).AH.R₁ = (Is 0).AH.R₁ := by rw [hY N]
  have hRb1 : (Is N).AH.R₁ ≤ Rb := by
    rw [hR1]; exact (le_abs_self _).trans (by simp only [hRb]; linarith [abs_nonneg R])
  have hRb2 : R ≤ Rb := (le_abs_self _).trans (by simp only [hRb]; linarith [abs_nonneg (Is 0).AH.R₁])
  have hgsle : (Is N).P.gs ≤ ρ / (16 * (Rb + 1)) := by
    rw [hgs]
    calc Scales.ε (Is N).P * (8 * ρ) ≤ (1 / (128 * (Rb + 1))) * (8 * ρ) := by gcongr
      _ = ρ / (16 * (Rb + 1)) := by field_simp; ring
  have hgs16 : (Is N).P.gs ≤ ρ / 16 := by
    refine hgsle.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hgsRb : (Is N).P.gs * Rb ≤ ρ / 16 := by
    calc (Is N).P.gs * Rb ≤ ρ / (16 * (Rb + 1)) * Rb := by gcongr
      _ ≤ ρ / 16 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  have hs2 : s ≤ 2 * ρ := by
    obtain ⟨-, h2, h3⟩ := hreg 0 (mem_ball_self one_pos)
    exact h3.trans (max_le (by linarith) h2)
  -- the real function
  set f : E7 → ℝ := fun v ↦ (Is N).P.gs * (Is N).AH.r (Φ v).1.2 with hf
  have hcontf : ContinuousOn f (ball 0 1) :=
    continuous_const.continuousOn.mul
      (((Is N).AH.r_continuous.comp (continuous_snd.comp continuous_subtype_val)).comp_continuousOn hΦ.continuousOn)
  have hR1' : ∀ p ∈ ball (0 : E7) 1, ρ / 4 < f p → (Is N).AH.R₁ < (Is N).AH.r (Φ p).1.2 := by
    intro p hp hfp
    by_contra hc
    push Not at hc
    have : f p ≤ (Is N).P.gs * (Is N).AH.R₁ := mul_le_mul_of_nonneg_left hc hgsP.le
    have : (Is N).P.gs * (Is N).AH.R₁ ≤ (Is N).P.gs * Rb := mul_le_mul_of_nonneg_left hRb1 hgsP.le
    linarith
  have hsm : ∀ p ∈ ball (0 : E7) 1, ρ / 2 ≤ f p → ContDiffAt ℝ 4 f p := by
    intro p hp hfp
    have hr1 := hR1' p hp (by linarith)
    have h1 : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) ∞ (Is N).AH.r (Φ p).1.2 :=
      (AHEndFacts.r_smooth_of_end (Is N).AH).contMDiffAt
        (IsOpen.mem_nhds (isOpen_lt continuous_const (Is N).AH.r_continuous) hr1)
    have h2 : ContMDiffAt 𝓘₇ 𝓘(ℝ, E4) ∞ (fun v ↦ (Φ v).1.2) p :=
      (cc_contMDiff_pi2 (Is N).P (Is N).AH).contMDiffAt.comp p (hΦ.contMDiffAt (isOpen_ball.mem_nhds hp))
    have h3 : ContMDiffAt 𝓘₇ 𝓘(ℝ, ℝ) ∞ f p := contMDiffAt_const.mul (h1.comp p h2)
    exact (contMDiffAt_iff_contDiffAt.1 h3).of_le (by exact_mod_cast (show ((4 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.2 (by exact_mod_cast le_top)))
  refine ⟨hs, hs2, fun p hp ↦ (hreg p hp).2.1, hcontf, hsm, ?_⟩
  -- PointRef
  obtain ⟨φh, omh₁, hφh, hom₁, hread⟩ := hphi N
  have hpr : PointRef (phiProd (Is N).P (Is N).AH) (fun q : CoreCover (Is N).P (Is N).AH ↦ sbcOmh (Is N).P (Is N).AH ρ q.1) Φ s A₀ e 3 := by
    refine pointRef_of_chart_ext_ball (coreCoverOpens (Is N).P (Is N).AH) φh (sbcOmh (Is N).P (Is N).AH ρ) (phiProd (Is N).P (Is N).AH) _
      (fun q ↦ (hφh q).symm) (fun q ↦ rfl) Φ s A₀ e 3 hΦ ?_
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hreg p hp
    obtain ⟨hz, hsm', hinv⟩ := refChart'_props (Is N).P (Is N).AH (Φ p).1 hs h3
    obtain ⟨r1, -, r3, r4, -⟩ := hread (Φ p) s hs h2 h3
    have hom : OmGood (Is N).P (Is N).AH ρ (refChart' (Is N).P (Is N).AH (Φ p).1 s) s e := by
      by_cases hc2 : 2 * (Is N).AH.R₁ < (Is N).AH.r (Φ p).1.2
      · exact omGood_end e₀ he₀ hend (Is N).P (Is N).AH hrc (Φ p).1 hs hc2 h3 h2
      · refine omGood_cpt e₀ he₀ (Is N).P (Is N).AH hrc (Φ p).1 R (hRN N (Is N).P (Φ p).1 s hs hc2 ?_) ?_
        · rwa [mul_max_of_nonneg _ _ hgsP.le, mul_one]
        · have : (Is N).P.gs * R ≤ (Is N).P.gs * Rb := mul_le_mul_of_nonneg_left hRb2 hgsP.le
          linarith
    exact ⟨refChart' (Is N).P (Is N).AH (Φ p).1 s, hsm', hz, hinv, r1, hom.1, r3, r4, hom.2⟩
  have hccs := (hKc A).2 (CoreCover (Is N).P (Is N).AH) (phiProd (Is N).P (Is N).AH) (fun q : CoreCover (Is N).P (Is N).AH ↦ sbcOmh (Is N).P (Is N).AH ρ q.1) Φ s e hs
    he0 hA1 hA2 hA3 hpr
  intro p hp hfp m hm1 hm4
  show ‖iteratedFDeriv ℝ m f p‖ ≤ Kc A * e * s
  set W : Set E7 := ball (0 : E7) 1 ∩ {v | ρ / 4 < f v} with hW
  have hWo : IsOpen W := hcontf.isOpen_inter_preimage isOpen_ball isOpen_Ioi
  have hpW : p ∈ W := ⟨hp, by show ρ / 4 < f p; linarith⟩
  set L := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E7) (F := ℝ) (0 : Fin 1) with hL
  have hFeq : ∀ v ∈ W, s⁻¹ ^ 1 • chartReading Φ (fun q : CoreCover (Is N).P (Is N).AH ↦ sbcOmh (Is N).P (Is N).AH ρ q.1) v =
      L (s⁻¹ • fderiv ℝ f v) := by
    intro v hv
    have hvb := hv.1
    have hΦd : MDifferentiableAt 𝓘₇ 𝓘₇ Φ v :=
      (hΦ.contMDiffAt (isOpen_ball.mem_nhds hvb)).mdifferentiableAt (by simp)
    have hr1 := hR1' v hvb hv.2
    have hΨd : MDifferentiableAt 𝓘₇ 𝓘₇ (Subtype.val ∘ Φ) v :=
      ((contMDiff_subtypeVal (I := 𝓘₇) (n := ∞) (U := coreCoverOpens (Is N).P (Is N).AH)).mdifferentiableAt (by simp)).comp
        v hΦd
    have hfd := sbcx_fS_mdiff (Is N).P (Is N).AH (x := (Subtype.val ∘ Φ) v) hr1
    rw [← chartReading_val_at (coreCoverOpens (Is N).P (Is N).AH) (sbcOmh (Is N).P (Is N).AH ρ) Φ v hΦd,
      sbcx_reading (Is N).P (Is N).AH ρ (Subtype.val ∘ Φ) v hΨd hfd]
    have hT : 1 / 4 ≤ sbcFS (Is N).P (Is N).AH ((Subtype.val ∘ Φ) v) / ρ := by
      show 1 / 4 ≤ f v / ρ
      have hv2 : ρ / 4 < f v := hv.2
      rw [le_div_iff₀ hrc]; linarith
    rw [T_one hT, one_smul, pow_one]
    ext m
    show s⁻¹ • (fderiv ℝ (fun v' ↦ sbcFS (Is N).P (Is N).AH ((Subtype.val ∘ Φ) v')) v) (m 0) = s⁻¹ * (fderiv ℝ f v) (m 0)
    rfl
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk3 : k ≤ 3 := by omega
  have hb : ‖iteratedFDeriv ℝ k (fun v ↦ s⁻¹ ^ 1 •
      chartReading Φ (fun q : CoreCover (Is N).P (Is N).AH ↦ sbcOmh (Is N).P (Is N).AH ρ q.1) v) p‖ ≤ Kc A * e := by
    have h1 := (AtlasPartsAux4.apa4_it_le 3 0 (s := ball (0 : E7) 1) (fun v ↦ s⁻¹ ^ 1 •
      chartReading Φ (fun q : CoreCover (Is N).P (Is N).AH ↦ sbcOmh (Is N).P (Is N).AH ρ q.1) v) (j := k) hk3 hp).trans hccs
    rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hKc A).1 he0)] at h1
    exact h1
  have hev : (fun v ↦ s⁻¹ ^ 1 • chartReading Φ (fun q : CoreCover (Is N).P (Is N).AH ↦ sbcOmh (Is N).P (Is N).AH ρ q.1) v) =ᶠ[nhds p]
      fun v ↦ L (s⁻¹ • fderiv ℝ f v) := by
    filter_upwards [hWo.mem_nhds hpW] with v hv using hFeq v hv
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds] at hb
  have hcd : ContDiffAt ℝ k (fderiv ℝ f) p :=
    (hsm p hp hfp).fderiv_right (m := k) (by exact_mod_cast (by omega : k + 1 ≤ 4))
  have hn := LinearIsometryEquiv.norm_iteratedFDeriv_comp_left L (fun v ↦ s⁻¹ • fderiv ℝ f v) p k
  have hn2 : iteratedFDeriv ℝ k (fun v ↦ s⁻¹ • fderiv ℝ f v) p = s⁻¹ • iteratedFDeriv ℝ k (fderiv ℝ f) p :=
    iteratedFDeriv_const_smul_apply' (a := s⁻¹) hcd
  have hb' : ‖iteratedFDeriv ℝ k (fun v ↦ L (s⁻¹ • fderiv ℝ f v)) p‖ =
      s⁻¹ * ‖iteratedFDeriv ℝ (k + 1) f p‖ := by
    have : ‖iteratedFDeriv ℝ k (⇑L ∘ fun v ↦ s⁻¹ • fderiv ℝ f v) p‖ = _ := hn
    rw [Function.comp_def] at this
    rw [this, hn2, norm_smul, Real.norm_of_nonneg (inv_pos.2 hs).le, norm_iteratedFDeriv_fderiv]
  rw [hb'] at hb
  have := mul_le_mul_of_nonneg_left hb hs.le
  rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at this
  linarith

end SblcAux
end Approx
end EinsteinSmallDiameter
