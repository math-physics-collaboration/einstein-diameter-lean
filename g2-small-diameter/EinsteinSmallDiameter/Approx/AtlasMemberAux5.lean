import EinsteinSmallDiameter.Approx.AtlasEndRawAux17
import EinsteinSmallDiameter.Approx.AtlasCptAux29
import EinsteinSmallDiameter.Approx.AtlasMemberAux1
import EinsteinSmallDiameter.Approx.AtlasFamilyDefs

/-!
# AtlasMemberAux5: the lemma `coreEnd_raw_member` (one early member of the core end family)

`coreEnd_raw_member'` has the statement of the lemma. For fixed `k`: the `φ_prod` reading constant `A₀` comes from the
end reading of the single package (`CoreY` from `coreYOfEnd`), the comparison constant `cm` from `member_metric_compare`
(minimum over the four families, region `g_s r_Y ≤ 63 r_c/32 < r₁`), and `AtlasCpt29.appRaw_member` gives the `φ_app` reading.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem atlasEnd_refPhi_single (I : ConstructionInput) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ),
      AEndPt I north x₀ s →
      RefPhi (phiProdX I.P I.AH) (endChartU I.P I.AH n₀ north x₀ ψ₀ s) s A₀ := by
  obtain ⟨A₀, hA, hmain⟩ := Phi1RR2.phiProdX_end_mainG (Construction.AHEndFacts.coreYOfEnd I.AH).ah
  exact ⟨A₀, hA, fun n₀ north x₀ ψ₀ s h ↦ hmain I.P n₀ north x₀ ψ₀ s (aend_ghpt h)⟩

theorem coreEnd_raw_member' {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (Sf : SolFamily Is) :
    ∃ cE > 0, ∀ c₀ ∈ Set.Ioc 0 cE, ∀ k, ∃ A, 0 < A ∧ ∀ B : CoreEndPiece (Is (k + Sf.N₀)),
      CoreEndPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ coreEndKp (Is (k + Sf.N₀)) c₀ B,
        ∃ raw, RawChart (Sf.datum hI k) c₀ A (coreEndPsi (Is (k + Sf.N₀)) c₀ B q 0)
          (coreEndPsi (Is (k + Sf.N₀)) c₀ B q) raw := by
  refine ⟨1 / 16, by norm_num, fun c₀ hc₀ k => ?_⟩
  have hc0 : 0 < c₀ := hc₀.1
  have hc16 : c₀ ≤ 1 / 16 := hc₀.2
  obtain ⟨A₀, hA₀, hRef⟩ := atlasEnd_refPhi_single (IK Sf k)
  have hrc : 0 < Scales.rc (IK Sf k).P := by unfold Scales.rc; exact div_pos (IK Sf k).P.LT_pos (by norm_num)
  have hb : 63 * Scales.rc (IK Sf k).P / 32 < (IK Sf k).P.r1 := by
    have := hI.r1_eq (k + Sf.N₀)
    unfold Scales.rc at hrc ⊢
    rw [this]; linarith [(IK Sf k).P.LT_pos]
  have hcF : ∀ F : Fam, ∃ c : ℝ, 0 < c ∧ ∀ y : CoreCover (IK Sf k).P (IK Sf k).AH,
      (IK Sf k).P.gs * (IK Sf k).AH.r y.1.2 ≤ 63 * Scales.rc (IK Sf k).P / 32 → ∀ v : E7,
      c * formInner (phiProd (IK Sf k).P (IK Sf k).AH y) v v ≤
        formInner (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (IK Sf k) F) (Sf.S k).φ y) v v :=
    fun F => member_metric_compare (IK Sf k) F (Sf.S k).φ (Sf.S k).smooth (Sf.S k).positive _ hb
  choose cF hcF0 hcF1 using hcF
  set cm : ℝ := min (min (cF .F0) (cF .F3)) (min (cF .F1) (cF .F2)) with hcm
  have hcm0 : 0 < cm := lt_min (lt_min (hcF0 _) (hcF0 _)) (lt_min (hcF0 _) (hcF0 _))
  have hcmF : ∀ F, cm ≤ cF F := by
    intro F; cases F <;> simp [hcm]
  have hcmp : ∀ (F : Fam) (y : CoreCover (IK Sf k).P (IK Sf k).AH),
      (IK Sf k).P.gs * (IK Sf k).AH.r y.1.2 ≤ 63 * Scales.rc (IK Sf k).P / 32 → ∀ v : E7,
      cm * formInner (phiProd (IK Sf k).P (IK Sf k).AH y) v v ≤
        formInner (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (IK Sf k) F) (Sf.S k).φ y) v v := by
    intro F y hy v
    refine le_trans ?_ (hcF1 F y hy v)
    refine mul_le_mul_of_nonneg_right (hcmF F) ?_
    exact real_inner_self_nonneg (x := frame (phiProd (IK Sf k).P (IK Sf k).AH y) v)
  set lam : ℝ := (2 * c₀)⁻¹ with hlam
  set Bd : ℝ := A₀ + (2 * c₀)⁻¹ ^ 3 * (|Sf.K A₀| * |(Sf.S k).err|) with hBd
  have hBd0 : 0 < Bd := by positivity
  refine ⟨Bd + A₀ / cm, by positivity, fun B hB q hq => ?_⟩
  have hc4 : c₀ ≤ 1 / 4 := by linarith
  have hAE := endRaw_AEnd hB hq
  have hΦ := endRaw_smooth hB hq hc4
  have hq7 : 0 < q 7 := hAE.1
  obtain ⟨hC1, hH1, hP1⟩ := hRef (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7) hAE
  have hsub : ball (0 : E7) (2 * c₀) ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have hread : ∀ p ∈ ball (0 : E7) (2 * c₀),
      chartReading (endRawΦ (IK Sf k) B c₀ q) (phiProd (IK Sf k).P (IK Sf k).AH) p =
        chartReading (endChartU (IK Sf k).P (IK Sf k).AH (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7))
          (phiProdX (IK Sf k).P (IK Sf k).AH) p :=
    fun p hp => endRaw_read hB hq hc4 (mem_ball_zero_iff.1 hp)
  have hreg : ∀ p ∈ ball (0 : E7) (2 * c₀),
      (IK Sf k).P.gs * (IK Sf k).AH.r (endRawΦ (IK Sf k) B c₀ q p).1.2 ≤ 2 * Scales.rc (IK Sf k).P ∧
      2 * c₀ * q 7 ≤ max (IK Sf k).P.gs ((IK Sf k).P.gs * (IK Sf k).AH.r (endRawΦ (IK Sf k) B c₀ q p).1.2) := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := endRaw_rad hB hq hc4 (mem_ball_zero_iff.1 hp)
    refine ⟨h4, ?_⟩
    have hs := aend_Kp_s_le hB hq
    have hg0' := (IK Sf k).P.gs_pos
    have e1 : (IK Sf k).P.gs * (7 / 8 * ‖B.xc + q36 q‖) ≤
        (IK Sf k).P.gs * (IK Sf k).AH.r (endRawΦ (IK Sf k) B c₀ q p).1.2 :=
      mul_le_mul_of_nonneg_left h1 hg0'.le
    have e2 := le_max_right (IK Sf k).P.gs
      ((IK Sf k).P.gs * (IK Sf k).AH.r (endRawΦ (IK Sf k) B c₀ q p).1.2)
    nlinarith
  have hreg' : ∀ p ∈ ball (0 : E7) (2 * c₀),
      (IK Sf k).P.gs * (IK Sf k).AH.r (endRawΦ (IK Sf k) B c₀ q p).1.2 ≤ 63 * Scales.rc (IK Sf k).P / 32 ∧
      2 * c₀ * q 7 ≤ max (IK Sf k).P.gs ((IK Sf k).P.gs * (IK Sf k).AH.r (endRawΦ (IK Sf k) B c₀ q p).1.2) := by
    intro p hp
    refine ⟨?_, (hreg p hp).2⟩
    obtain ⟨a1, a2, -, -⟩ := endRaw_rad hB hq hc4 (mem_ball_zero_iff.1 hp)
    have hg0' := (IK Sf k).P.gs_pos
    have m2 : (IK Sf k).P.gs * (IK Sf k).AH.r (endRawΦ (IK Sf k) B c₀ q p).1.2 ≤ (IK Sf k).P.gs * (9 / 8 * ‖B.xc + q36 q‖) :=
      mul_le_mul_of_nonneg_left a2 hg0'.le
    have hs := hAE.2.2.2.1
    nlinarith
  have hC : ContDiffOn ℝ 3 (fun p => (q 7)⁻¹ ^ 3 • chartReading (endRawΦ (IK Sf k) B c₀ q)
      (phiProd (IK Sf k).P (IK Sf k).AH) p) (ball 0 (2 * c₀)) :=
    (hC1.mono hsub).congr (fun p hp => by simp only [hread p hp])
  have hH : holderENormOn 3 0 (ball 0 (2 * c₀)) (fun p => (q 7)⁻¹ ^ 3 • chartReading (endRawΦ (IK Sf k) B c₀ q)
      (phiProd (IK Sf k).P (IK Sf k).AH) p) ≤ ENNReal.ofReal A₀ := by
    rw [holderENormOn_congr_open 3 0 (g := fun y => (q 7)⁻¹ ^ 3 • chartReading
      (endChartU (IK Sf k).P (IK Sf k).AH (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7))
      (phiProdX (IK Sf k).P (IK Sf k).AH) y) isOpen_ball (fun p hp => by simp only [hread p hp])]
    exact (holderENormOn_mono 3 0 hsub _).trans hH1
  have hM : ∀ p ∈ ball (0 : E7) (2 * c₀), ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
      ‖frame ((q 7)⁻¹ ^ 3 • chartReading (endRawΦ (IK Sf k) B c₀ q)
        (phiProd (IK Sf k).P (IK Sf k).AH) p) v‖ ^ 2 := by
    intro p hp v
    simp only [hread p hp]
    exact (hP1 p (hsub hp)).2 v
  have hP : ∀ p ∈ ball (0 : E7) (2 * c₀), IsPositive ((q 7)⁻¹ ^ 3 • chartReading (endRawΦ (IK Sf k) B c₀ q)
      (phiProd (IK Sf k).P (IK Sf k).AH) p) := by
    intro p hp
    simp only [hread p hp]
    exact (hP1 p (hsub hp)).1
  obtain ⟨hcd, hhd, hpm, hinv⟩ := AtlasCpt29.appRaw_member Sf k hc0 (by linarith : c₀ ≤ 1 / 2) hA₀ hq7 hcm0
    (b := 63 * Scales.rc (IK Sf k).P / 32) (by linarith) hcmp B.F
    (endRawΦ (IK Sf k) B c₀ q) hΦ hreg' hC hH hM hP
    (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (IK Sf k) B.F) (Sf.S k).φ) rfl
  have hf0 : ContMDiff 𝓘₇ 𝓘₇ ∞ (Sf.coreMapD hI k B.F) := coreMap_smooth _ B.F
  have hld : IsLocalDiffeomorph 𝓘₇ 𝓘₇ ∞ (Sf.coreMapD hI k B.F) := coreMap_localDiffeo _ B.F
  have hρ0 : (Sf.datum hI k).ρ (coreEndPsi (IK Sf k) c₀ B q 0) = q 7 := hq.2.2.2.2.symm
  have hx0 : coreEndPsi (IK Sf k) c₀ B q 0 = Sf.coreMapD hI k B.F (endRawΦ (IK Sf k) B c₀ q 0) := by
    rw [endRaw_psi_eq hB hq hc4, aend_sqBall_zero]; rfl
  have hread_app : ∀ p, (q 7)⁻¹ ^ 3 • chartReading (fun w => Sf.coreMapD hI k B.F (endRawΦ (IK Sf k) B c₀ q w))
      (Sf.datum hI k).φ p = (q 7)⁻¹ ^ 3 • chartReading (endRawΦ (IK Sf k) B c₀ q)
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (IK Sf k) B.F) (Sf.S k).φ) p := by
    intro p
    have := apa_reading_comp (Sf.datum hI k).toSevenManifold (Sf.coreMapD hI k B.F) hf0
      (endRawΦ (IK Sf k) B c₀ q) hΦ (Sf.datum hI k).φ p
    exact congrArg (fun z => (q 7)⁻¹ ^ 3 • z) this
  -- radius function
  have hrho : ∀ p ∈ ball (0 : E7) (2 * c₀), (Sf.datum hI k).ρ (Sf.coreMapD hI k B.F (endRawΦ (IK Sf k) B c₀ q p)) =
      (IK Sf k).P.gs * (IK Sf k).AH.r (endRawΦ (IK Sf k) B c₀ q p).1.2 := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := endRaw_rad hB hq hc4 (mem_ball_zero_iff.1 hp)
    exact endRaw_rho_gen hI Sf k (F := B.F) h3 h4
  refine ⟨fun w => Sf.coreMapD hI k B.F (endRawΦ (IK Sf k) B c₀ q w), ?_⟩
  refine ⟨fun v => endRaw_psi_eq hB hq hc4 v, hx0.symm, (hf0.comp hΦ).contMDiffOn, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hd1 : MDifferentiableAt 𝓘₇ 𝓘₇ (Sf.coreMapD hI k B.F) (endRawΦ (IK Sf k) B c₀ q p) :=
      (hf0.mdifferentiable (by simp)) _
    have hd2 : MDifferentiableAt 𝓘₇ 𝓘₇ (endRawΦ (IK Sf k) B c₀ q) p := (hΦ.mdifferentiable (by simp)) _
    have := mfderiv_comp p hd1 hd2
    show (mfderiv 𝓘₇ 𝓘₇ (Sf.coreMapD hI k B.F ∘ endRawΦ (IK Sf k) B c₀ q) p).IsInvertible
    rw [this]
    exact (hld.isInvertible_mfderiv (by simp) _).comp (hinv p hp)
  · rw [hρ0]
    simp only [hread_app]
    exact hcd
  · rw [hρ0]
    have e : (fun p => (q 7)⁻¹ ^ 3 • chartReading (fun w => Sf.coreMapD hI k B.F (endRawΦ (IK Sf k) B c₀ q w))
        (Sf.datum hI k).φ p) = fun p => (q 7)⁻¹ ^ 3 • chartReading (endRawΦ (IK Sf k) B c₀ q)
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (IK Sf k) B.F) (Sf.S k).φ) p := funext hread_app
    rw [e]
    exact hhd.trans (ENNReal.ofReal_le_ofReal (by linarith [show 0 < A₀ / cm by positivity]))
  · intro p hp
    rw [hρ0]
    simp only [hread_app]
    obtain ⟨hpos, hmet⟩ := hpm p hp
    refine ⟨hpos, fun v => (le_trans ?_ (hmet v))⟩
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : (Bd + A₀ / cm)⁻¹ ≤ cm * A₀⁻¹ := by
      have : cm * A₀⁻¹ = (A₀ / cm)⁻¹ := by field_simp
      rw [this]
      exact inv_anti₀ (by positivity) (by linarith)
    exact h1
  · intro p hp
    rw [hρ0, hrho p hp]
    have h0 : (0 : E7) ∈ ball (0 : E7) (2 * c₀) := mem_ball_self (by positivity)
    have hq0 : q 7 = (IK Sf k).P.gs * (IK Sf k).AH.r (endRawΦ (IK Sf k) B c₀ q 0).1.2 := by
      rw [← hρ0, hx0, hrho 0 h0]
    obtain ⟨a1, a2, -, -⟩ := endRaw_rad hB hq hc4 (mem_ball_zero_iff.1 hp)
    obtain ⟨b1, b2, -, -⟩ := endRaw_rad hB hq hc4 (show ‖(0 : E7)‖ < 2 * c₀ by simpa using h0)
    have hg0' := (IK Sf k).P.gs_pos
    rw [hq0]
    have m1 : (IK Sf k).P.gs * (7 / 8 * ‖B.xc + q36 q‖) ≤ (IK Sf k).P.gs * (IK Sf k).AH.r (endRawΦ (IK Sf k) B c₀ q p).1.2 :=
      mul_le_mul_of_nonneg_left a1 hg0'.le
    have m2 : (IK Sf k).P.gs * (IK Sf k).AH.r (endRawΦ (IK Sf k) B c₀ q p).1.2 ≤ (IK Sf k).P.gs * (9 / 8 * ‖B.xc + q36 q‖) :=
      mul_le_mul_of_nonneg_left a2 hg0'.le
    have n1 : (IK Sf k).P.gs * (7 / 8 * ‖B.xc + q36 q‖) ≤ (IK Sf k).P.gs * (IK Sf k).AH.r (endRawΦ (IK Sf k) B c₀ q 0).1.2 :=
      mul_le_mul_of_nonneg_left b1 hg0'.le
    have n2 : (IK Sf k).P.gs * (IK Sf k).AH.r (endRawΦ (IK Sf k) B c₀ q 0).1.2 ≤ (IK Sf k).P.gs * (9 / 8 * ‖B.xc + q36 q‖) :=
      mul_le_mul_of_nonneg_left b2 hg0'.le
    constructor <;> nlinarith

end Approx
end EinsteinSmallDiameter
