import EinsteinSmallDiameter.Approx.AtlasEndKernelAux1
import EinsteinSmallDiameter.Approx.AtlasEndKernelAux3
import EinsteinSmallDiameter.Approx.ExtGammaAssemblyAux1
import EinsteinSmallDiameter.Approx.Gauge8ExtSkel
import EinsteinSmallDiameter.Approx.ExtGammaExtJetAux2

/-!
# Core end kernel clause, auxiliary 1: readings in the unwrapped end chart

* `aek_basicPull_read`: copy of `basicPull_read_X1` with the open region of smoothness of `om` of radius `s/7` instead of `s/4`
  around the image of the chart (the atlas end centres have `g_s|x₀| ≤ 7r_c/4`, so `|X| < (8/7)(7r_c/4) = 2r_c = r₁`, whereas the
  radius `s/4` would give `35r_c/16 > r₁`).
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models
open EndDefs
open EGM9 ShellReduceAux Phi1RR2

theorem aek_read_eq (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (hs : 0 < s)
    (AH : AtiyahHitchinData) (hi : ℝ) (hG : GHPtG P AH north x₀ s hi) {k : ℕ} (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ)
    (hZ : ∀ v ∈ ball (0 : E7) 1, ghX0 (ghF P north x₀ ψ₀ s (wProj v)) = x₀ + ghκ P s • ghX3 (wProj v))
    (v : E7) (hv : v ∈ ball (0 : E7) 1) :
    ghReadW P n₀ north x₀ ψ₀ s (basicPull P om) v =
      (nxFramed P n₀ om (affB_X1 P x₀ s v)).compContinuousLinearMap linB_X1 := by
  have hdiff := aek_ghChartW_diffAt P AH n₀ north x₀ ψ₀ s hi hG v hv
  have hdE : DifferentiableAt ℝ (endXmap P) (ghChartW P n₀ north x₀ ψ₀ s v) :=
    ((contDiff_endXmap_X1 P).differentiable (by simp)) _
  have hchain := hdE.hasFDerivAt.comp v hdiff.hasFDerivAt
  have hev : (endXmap P ∘ ghChartW P n₀ north x₀ ψ₀ s) =ᶠ[nhds v] fun v => nxPt P n₀ (affB_X1 P x₀ s v) := by
    filter_upwards [isOpen_ball.mem_nhds hv] with u hu
    exact endXmap_chart_X1 P n₀ north x₀ ψ₀ s u (hZ u hu)
  have hD : (fderiv ℝ (endXmap P) (ghChartW P n₀ north x₀ ψ₀ s v)).comp (fderiv ℝ (ghChartW P n₀ north x₀ ψ₀ s) v) =
      (nxFrameL P n₀).comp (s • linB_X1) :=
    (hchain.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_nxPt_comp_aff_X1 P n₀ x₀ s v)
  have hpt := endXmap_chart_X1 P n₀ north x₀ ψ₀ s v (hZ v hv)
  unfold ghReadW basicPull nxFramed
  rw [hpt, compCLM_comp_X1, hD]
  have e1 : (nxFrameL P n₀).comp (s • linB_X1) = s • (nxFrameL P n₀).comp linB_X1 := by
    ext w <;> simp
  rw [e1, compCLM_smul_X1, ← compCLM_comp_X1, smul_smul]
  have : s⁻¹ ^ k * s ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hs.ne']; simp
  rw [this, one_smul]

theorem aek_basicPull_read (j k : ℕ) : ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3)
    (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ) (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (B : ℝ),
    GHPtG P AH north x₀ s hi →
    (∀ v ∈ ball (0 : E7) 1, ghX0 (ghF P north x₀ ψ₀ s (wProj v)) = x₀ + ghκ P s • ghX3 (wProj v)) →
    ContDiffOn ℝ j (nxFramed P n₀ om) {p : NX | ‖p.1‖ < 2 * s ∧ ‖p.2 - P.gs • xtOf (fun i ↦ x₀ i)‖ < s / 7} →
    (∀ i ≤ j, ∀ p : NX, ‖p.1‖ ≤ s → ‖p.2 - P.gs • xtOf (fun i ↦ x₀ i)‖ ≤ s / 8 →
      s ^ i * ‖iteratedFDeriv ℝ i (nxFramed P n₀ om) p‖ ≤ B) →
    EndReadU P n₀ north x₀ ψ₀ s (basicPull P om) j (Cj * B) := by
  refine ⟨j + 3, by positivity, ?_⟩
  intro P AH n₀ north x₀ ψ₀ s hi om B hG hZ hC hB
  have hs : 0 < s := hG.1
  set om' := nxFramed P n₀ om with hom'
  set cB : NX := ((0 : E3), P.gs • xtL_X1 x₀) with hcB
  have hc2 : P.gs • xtOf (fun i ↦ x₀ i) = P.gs • xtL_X1 x₀ := rfl
  simp only [hc2] at hC hB
  set U : Set NX := {p : NX | ‖p.1‖ < 2 * s ∧ ‖p.2 - P.gs • xtL_X1 x₀‖ < s / 7} with hU
  have hUo : IsOpen U := by
    have h1 : IsOpen {p : NX | ‖p.1‖ < 2 * s} :=
      isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
    have h2 : IsOpen {p : NX | ‖p.2 - P.gs • xtL_X1 x₀‖ < s / 7} :=
      isOpen_lt (continuous_norm.comp (continuous_snd.sub continuous_const)) continuous_const
    exact h1.inter h2
  have haff : ContDiff ℝ ∞ (affB_X1 P x₀ s) := by
    unfold affB_X1
    exact contDiff_const.add ((s • linB_X1 : E7 →L[ℝ] NX).contDiff)
  have hfst : ∀ v : E7, (affB_X1 P x₀ s v).1 = s • (linB_X1 v).1 := by
    intro v; simp [affB_X1]
  have hsnd : ∀ v : E7, (affB_X1 P x₀ s v).2 - P.gs • xtL_X1 x₀ = s • (linB_X1 v).2 := by
    intro v; simp [affB_X1]
  have hbox : ∀ v ∈ ball (0 : E7) 1, ‖(affB_X1 P x₀ s v).1‖ ≤ s ∧
      ‖(affB_X1 P x₀ s v).2 - P.gs • xtL_X1 x₀‖ ≤ s / 8 := by
    intro v hv
    have hv1 : ‖v‖ < 1 := by simpa using hv
    constructor
    · rw [hfst, norm_smul, Real.norm_of_nonneg hs.le]
      nlinarith [norm_linB_fst_le_X1 v, norm_nonneg (linB_X1 v).1]
    · rw [hsnd, norm_smul, Real.norm_of_nonneg hs.le]
      nlinarith [norm_linB_snd_le_X1 v, norm_nonneg (linB_X1 v).2]
  have hmapU : ∀ v ∈ ball (0 : E7) 1, affB_X1 P x₀ s v ∈ U := by
    intro v hv
    obtain ⟨h1, h2⟩ := hbox v hv
    exact ⟨by linarith, by linarith⟩
  have hF : ContDiffOn ℝ j (fun v => om' (affB_X1 P x₀ s v)) (ball (0 : E7) 1) :=
    hC.comp (haff.of_le (by simp)).contDiffOn hmapU
  have hRc : ContDiffOn ℝ j (fun v => (Lc_X1 k) (om' (affB_X1 P x₀ s v))) (ball (0 : E7) 1) :=
    (Lc_X1 k).contDiff.comp_contDiffOn hF
  have hread : ∀ v ∈ ball (0 : E7) 1, ghReadW P n₀ north x₀ ψ₀ s (basicPull P om) v =
      (Lc_X1 k) (om' (affB_X1 P x₀ s v)) := fun v hv =>
    aek_read_eq P n₀ north x₀ ψ₀ s hs AH hi hG om hZ v hv
  have hB0 : 0 ≤ B := by
    have := hB 0 (Nat.zero_le _) cB (by simp [hcB]; exact hs.le) (by simp [hcB]; positivity)
    simpa using (le_trans (by positivity) this)
  have hjets : ∀ i ≤ j, ∀ v ∈ ball (0 : E7) 1,
      ‖iteratedFDeriv ℝ i (fun v => (Lc_X1 k) (om' (affB_X1 P x₀ s v))) v‖ ≤ B := by
    intro i hi v hv
    have hFat : ContDiffAt ℝ j (fun v => om' (affB_X1 P x₀ s v)) v :=
      hF.contDiffAt (isOpen_ball.mem_nhds hv)
    have h1 := (Lc_X1 k).norm_iteratedFDeriv_comp_left hFat (by exact_mod_cast hi)
    set g' : E7 →L[ℝ] NX := s • linB_X1 with hg'
    set S : Set NX := {y | y + cB ∈ U} with hS
    have hSo : IsOpen S := hUo.preimage (continuous_id.add continuous_const)
    have hgo : IsOpen (g' ⁻¹' S) := hSo.preimage g'.continuous
    have hfS : ContDiffOn ℝ j (fun y => om' (y + cB)) S :=
      hC.comp (contDiff_id.add contDiff_const).contDiffOn (fun y hy => hy)
    have hvS : g' v ∈ S := by
      show g' v + cB ∈ U
      have : g' v + cB = affB_X1 P x₀ s v := by simp [affB_X1, hg', hcB, add_comm]
      rw [this]; exact hmapU v hv
    have hFeq : (fun v => om' (affB_X1 P x₀ s v)) = (fun y => om' (y + cB)) ∘ g' := by
      funext v; simp [affB_X1, hg', hcB, add_comm]
    have key := g'.iteratedFDerivWithin_comp_right hfS hSo.uniqueDiffOn hgo.uniqueDiffOn hvS
      (by exact_mod_cast hi : i ≤ (j : ℕ∞ω))
    rw [iteratedFDerivWithin_of_isOpen _ hgo (show v ∈ g' ⁻¹' S from hvS),
      iteratedFDerivWithin_of_isOpen _ hSo hvS, iteratedFDeriv_comp_add_right, ← hFeq] at key
    have hpt : g' v + cB = affB_X1 P x₀ s v := by simp [affB_X1, hg', hcB, add_comm]
    rw [hpt] at key
    have hg's : ‖g'‖ ≤ s := by
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_of_nonneg hs.le]
      calc s * ‖linB_X1‖ ≤ s * 1 := by gcongr; exact norm_linB_le_X1
        _ = s := mul_one _
    have h2 : ‖iteratedFDeriv ℝ i (fun v => om' (affB_X1 P x₀ s v)) v‖ ≤
        ‖iteratedFDeriv ℝ i om' (affB_X1 P x₀ s v)‖ * s ^ i := by
      rw [key]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
    obtain ⟨hb1, hb2⟩ := hbox v hv
    have h3 := hB i hi _ hb1 hb2
    calc _ ≤ ‖Lc_X1 k‖ * ‖iteratedFDeriv ℝ i (fun v => om' (affB_X1 P x₀ s v)) v‖ := h1
      _ ≤ 1 * (‖iteratedFDeriv ℝ i om' (affB_X1 P x₀ s v)‖ * s ^ i) :=
          mul_le_mul (norm_Lc_le_X1 k) h2 (norm_nonneg _) zero_le_one
      _ ≤ B := by rw [one_mul, mul_comm]; exact h3
  refine ⟨hRc.congr hread, ?_⟩
  have hj : ∀ i ≤ j, ∀ v ∈ ball (0 : E7) 1,
      ‖iteratedFDeriv ℝ i (ghReadW P n₀ north x₀ ψ₀ s (basicPull P om)) v‖ ≤ B := by
    intro i hi v hv
    rw [iteratedFDeriv_congr_open_X1 _ isOpen_ball _ _ hread i v hv]
    exact hjets i hi v hv
  exact holder_of_jets_X1 hB0 hj

/-! ### `g_s θ_model` in the unwrapped chart -/

theorem aek_read_gsTheta (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    (P.gs • endTheta (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap
      ((chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v)) = s • oc (fun k ↦ (1 / 8 : ℝ) * ThC P north x₀ s v k) := by
  unfold endTheta
  rw [cclW_smul, ExtGammaMatch.thetaCLM_eq, sndForm_read, aek_al7_thL P AH north x₀ ψ₀ s hi h hv, oc_smul]
  have e : P.gs * ghκ P s = (1 / 8) * s := ghκ_rho P s
  rw [smul_smul, smul_smul, e, mul_comm]

theorem aek_readU_gsTheta : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtG P AH north x₀ s hi →
    EndReadU P n₀ north x₀ ψ₀ s (k := 1) (fun w ↦ P.gs • endTheta w.2) 3 C := by
  obtain ⟨Cth, hCth0, hCth⟩ := aek_jb_ThC
  obtain ⟨K, hK0, hK⟩ := jb_oc
  refine ⟨6 * (K * (1 / 8 * Cth)), by positivity, fun P AH n₀ north x₀ ψ₀ s hi h ↦ ?_⟩
  have hs := h.1
  refine endReadU_of_JB P n₀ north x₀ ψ₀ s (fun w ↦ P.gs • endTheta w.2)
    (fun v ↦ oc (fun k ↦ (1 / 8 : ℝ) * ThC P north x₀ s v k)) (K * (1 / 8 * Cth)) (6 * (K * (1 / 8 * Cth))) (by positivity)
    le_rfl (fun v hv ↦ ?_) ?_
  · -- the reading
    have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
    unfold ghReadW
    rw [aek_fderiv_ghChartW P AH n₀ north x₀ ψ₀ s hi h hv]
    show s⁻¹ ^ 1 • (P.gs • endTheta (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap _ = _
    rw [aek_read_gsTheta P AH n₀ north x₀ ψ₀ s hi h hv, smul_smul, pow_one, inv_mul_cancel₀ hs.ne', one_smul]
  · have := hK isOpen_ball (fun j v ↦ (1 / 8 : ℝ) * ThC P north x₀ s v j) (1 / 8 * Cth) (by positivity)
      (fun j ↦ by
        have := (hCth P AH north x₀ ψ₀ s hi h j).smul_const isOpen_ball (1 / 8 : ℝ)
        simpa [abs_of_pos (by norm_num : (0:ℝ) < 1 / 8)] using this)
    exact this

/-! ### the coframe `e^a` in the unwrapped chart -/

theorem aek_DXC_le (a : Fin 3) (k : Fin 7) : ‖DXC a k‖ ≤ 1 := by
  fin_cases a <;> fin_cases k <;> simp [DXC, cz, dxs] <;> norm_num

theorem aek_readU_endE : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtG P AH north x₀ s hi → Scales.mt P * (P.gs * ‖x₀‖) ≤ 1 → ∀ a : Fin 6,
    EndReadU P n₀ north x₀ ψ₀ s (k := 1) (fun w ↦ endE P a w.1 w.2) 3 C := by
  obtain ⟨CX, hCX0, hCX⟩ := aek_jb_Xa
  obtain ⟨K, hK0, hK⟩ := jb_oc
  set Lb : ℝ := 1 + 2 * ‖(E7.coord 2 : E7 →L[ℝ] ℝ)‖ with hLb
  have hLb0 : 0 ≤ Lb := by positivity
  set Cc : ℝ := Lb + 12 * CX + 1 + 192 * CX * Lb with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  refine ⟨6 * (K * Cc), by positivity, fun P AH n₀ north x₀ ψ₀ s hi h hm a ↦ ?_⟩
  have hs := h.1
  have hsg : s ≤ P.gs * ‖x₀‖ := h.2.2.1
  have hmt := mt_nonneg' P
  have hg := P.gs_pos
  have hc2 := c_le_two P s x₀ hsg hs hm
  have hLam : ∀ (j : Fin 3) (k : Fin 7), JB 3 (ball (0 : E7) 1) (fun v ↦ EGM9.LamC (s * P.LT / (P.L2 * P.L3)) j v k) Lb :=
    fun j k ↦ jb_LamC _ hc2 j k
  have h6 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  -- `2 m̃ X_a`
  have hX : ∀ a : Fin 3, JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (2 * Scales.mt P) * Xa P x₀ s (wProj v) a) (12 * CX) := by
    intro a
    have h1 := jb_wProj (by positivity) (hCX P AH north x₀ ψ₀ s hi h a)
    rw [h6] at h1
    have h2 := h1.smul_const isOpen_ball (2 * Scales.mt P)
    refine (h2.congr isOpen_ball (fun v _ ↦ by simp)).mono le_rfl ?_
    rw [abs_of_nonneg (by positivity)]
    have : 2 * Scales.mt P * (6 * (CX * (P.gs * ‖x₀‖))) = 12 * CX * (Scales.mt P * (P.gs * ‖x₀‖)) := by ring
    rw [this]
    nlinarith
  have hD : ∀ (a : Fin 3) (k : Fin 7), JB 3 (ball (0 : E7) 1) (fun _ : E7 ↦ DXC a k) 1 := fun a k ↦
    (JB.const (n := 3) (ball (0 : E7) 1) (DXC a k)).mono le_rfl (aek_DXC_le a k)
  have hcomp : ∀ k : Fin 7, JB 3 (ball (0 : E7) 1) (fun v ↦ cE P x₀ s a v k) Cc := by
    intro k
    have hmul : ∀ (a' : Fin 3) (b : Fin 3), JB 3 (ball (0 : E7) 1)
        (fun v : E7 ↦ (2 * Scales.mt P) * Xa P x₀ s (wProj v) a' * DXC b k) (12 * CX) := by
      intro a' b
      have h2 := (hX a').smul_const isOpen_ball (DXC b k)
      refine (h2.congr isOpen_ball (fun v _ ↦ by simp [mul_comm])).mono le_rfl ?_
      have := aek_DXC_le b k
      rw [Real.norm_eq_abs] at this
      nlinarith [mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ 12 * CX)]
    have hbil : ∀ (a' : Fin 3) (j : Fin 3), JB 3 (ball (0 : E7) 1)
        (fun v : E7 ↦ (2 * Scales.mt P) * Xa P x₀ s (wProj v) a' * EGM9.LamC (s * P.LT / (P.L2 * P.L3)) j v k)
        (96 * CX * Lb) := by
      intro a' j
      have h2 := JB.bilin (n := 3) isOpen_ball (by positivity) hLb0 (ContinuousLinearMap.mul ℝ ℝ) (hX a') (hLam j k)
      refine h2.mono le_rfl ?_
      have hn : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
        simp [abs_mul]
      have : ‖ContinuousLinearMap.mul ℝ ℝ‖ * 2 ^ 3 * (12 * CX) * Lb ≤ 1 * 2 ^ 3 * (12 * CX) * Lb := by gcongr
      nlinarith
    fin_cases a
    · have := (hLam 0 k).sub isOpen_ball (hmul 0 1)
      refine (this.congr isOpen_ball (fun v _ ↦ by simp [cE, mul_assoc])).mono le_rfl ?_
      rw [hCc]; nlinarith [mul_nonneg hCX0 hLb0]
    · refine ((hLam 1 k).congr isOpen_ball (fun v _ ↦ by simp [cE])).mono le_rfl ?_
      rw [hCc]; nlinarith [mul_nonneg hCX0 hLb0]
    · refine ((hLam 2 k).congr isOpen_ball (fun v _ ↦ by simp [cE])).mono le_rfl ?_
      rw [hCc]; nlinarith [mul_nonneg hCX0 hLb0]
    · refine ((hD 0 k).congr isOpen_ball (fun v _ ↦ by simp [cE])).mono le_rfl ?_
      rw [hCc]; nlinarith [mul_nonneg hCX0 hLb0]
    · refine ((hD 1 k).congr isOpen_ball (fun v _ ↦ by simp [cE])).mono le_rfl ?_
      rw [hCc]; nlinarith [mul_nonneg hCX0 hLb0]
    · have := ((hD 2 k).add isOpen_ball (hbil 1 1)).add isOpen_ball (hbil 0 2)
      refine (this.congr isOpen_ball (fun v _ ↦ by simp [cE])).mono le_rfl ?_
      rw [hCc]; nlinarith [mul_nonneg hCX0 hLb0]
  refine endReadU_of_JB P n₀ north x₀ ψ₀ s _ (fun v ↦ oc (cE P x₀ s a v)) (K * Cc) (6 * (K * Cc)) (by positivity)
    le_rfl (fun v hv ↦ ?_) ?_
  · unfold ghReadW
    rw [aek_fderiv_ghChartW P AH n₀ north x₀ ψ₀ s hi h hv]
    show s⁻¹ ^ 1 • (endE P a (n₀ + chartT P n₀ s v) (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap _ = _
    rw [aek_read_endE P AH n₀ north x₀ ψ₀ s hi h hv a, smul_smul, pow_one, inv_mul_cancel₀ hs.ne', one_smul]
  · exact hK isOpen_ball (fun j v ↦ cE P x₀ s a v j) Cc hCc0 hcomp

/-! ### assembling the readings of `θ̃` and `eⁱ` -/

theorem aek_endReadU_mono (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) {k : ℕ} (fo : EndRough k)
    (j : ℕ) (e e' : ℝ) (h : EndReadU P n₀ north x₀ ψ₀ s fo j e) (hee : e ≤ e') :
    EndReadU P n₀ north x₀ ψ₀ s fo j e' :=
  ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal hee)⟩

theorem aek_mt_LT_le (P : Params) : Scales.mt P * P.LT ≤ 1 / 32 := by
  have h1 := P.LT_pos
  have h2 := P.L2_ge
  have h3 := P.L3_ge
  have h4 : 16 * P.LT ^ 2 ≤ P.L2 * P.L3 := by nlinarith
  have h5 : 0 < 2 * P.L2 * P.L3 := by have := P.L2_pos; have := P.L3_pos; positivity
  unfold Scales.mt
  rw [div_mul_eq_mul_div, div_le_iff₀ h5]
  nlinarith

theorem aek_readU_theta {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ),
      AEndPt (Is N) north x₀ s →
      EndReadU (Is N).P n₀ north x₀ ψ₀ s (k := 1) (aekThetaFo (Is N) Fm) 3 C := by
  obtain ⟨Cg, N₀, hCg0, hjets⟩ := GaugeExtX.gaugeA_jets hI hF
  obtain ⟨Cth, hCth0, hth⟩ := aek_readU_gsTheta
  obtain ⟨Cj, hCj0, hCj⟩ := aek_basicPull_read 3 1
  refine ⟨Cth + Cj * (Cg * (1 / 32)), N₀, by positivity, fun N hN Fm n₀ north x₀ ψ₀ s hAE => ?_⟩
  have hG := aend_ghpt' hAE
  obtain ⟨hs, hsle, -, hhi, -, -⟩ := hAE
  set I := Is N with hIdef
  have hr1 := hI.r1_eq N
  have hLT := I.P.LT_pos
  have hg := I.P.gs_pos
  have hrc : Scales.rc I.P = I.P.LT / 8 := rfl
  set om : NX → NX [⋀^Fin 1]→L[ℝ] ℝ :=
    fun q => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (I.N.A Fm q) with hom
  set B : ℝ := Cg * Scales.mt I.P * I.P.LT with hB
  have hX0 : ‖I.P.gs • xtL_X1 x₀‖ = I.P.gs * ‖x₀‖ := by
    rw [norm_smul, norm_xtL_X1, Real.norm_of_nonneg hg.le]
  have hmt0 : 0 ≤ Scales.mt I.P := by unfold Scales.mt; have := I.P.L2_pos; have := I.P.L3_pos; positivity
  have hB0 : 0 ≤ B := by positivity
  have hZ : ∀ v ∈ ball (0 : E7) 1, ghX0 (ghF I.P north x₀ ψ₀ s (wProj v)) = x₀ + ghκ I.P s • ghX3 (wProj v) := fun v hv =>
    aek_ghX0_ghF I.P I.AH north x₀ ψ₀ s _ hG ((prc_wProj_norm_le v).trans_lt (by simpa using hv))
  -- smoothness of `om` on the tube `|X| < r₁`
  have hAs : ContDiffOn ℝ ∞ om {p : NX | ‖p.2‖ < I.P.r1} := by
    have h := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) :
      (NX →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (NX [⋀^Fin 1]→L[ℝ] ℝ)).toContinuousLinearEquiv.contDiff.comp_contDiffOn (I.N.A_smooth Fm)
    exact h
  have hC : ContDiffOn ℝ 3 (nxFramed I.P n₀ om)
      {p : NX | ‖p.1‖ < 2 * s ∧ ‖p.2 - I.P.gs • xtOf (fun i ↦ x₀ i)‖ < s / 7} := by
    refine ((ExtJet.contDiffOn_nxFramed_inf I.P n₀ om hAs).of_le (by simp)).mono ?_
    intro p hp
    have h2 : ‖p.2‖ ≤ ‖I.P.gs • xtL_X1 x₀‖ + ‖p.2 - I.P.gs • xtOf (fun i ↦ x₀ i)‖ := by
      have := norm_add_le (I.P.gs • xtL_X1 x₀) (p.2 - I.P.gs • xtOf (fun i ↦ x₀ i))
      have e : I.P.gs • xtL_X1 x₀ + (p.2 - I.P.gs • xtOf (fun i ↦ x₀ i)) = p.2 := by
        have : I.P.gs • xtOf (fun i ↦ x₀ i) = I.P.gs • xtL_X1 x₀ := rfl
        rw [this]; abel
      rwa [e] at this
    show ‖p.2‖ < I.P.r1
    have := hp.2
    rw [hX0] at h2
    rw [hr1]
    rw [hrc] at hhi
    nlinarith
  have hJ : ∀ i ≤ 3, ∀ p : NX, ‖p.1‖ ≤ s → ‖p.2 - I.P.gs • xtOf (fun i ↦ x₀ i)‖ ≤ s / 8 →
      s ^ i * ‖iteratedFDeriv ℝ i (nxFramed I.P n₀ om) p‖ ≤ B := by
    intro i hi p h1 h2
    have h2' : ‖p.2‖ ≤ ‖I.P.gs • xtL_X1 x₀‖ + ‖p.2 - I.P.gs • xtOf (fun i ↦ x₀ i)‖ := by
      have := norm_add_le (I.P.gs • xtL_X1 x₀) (p.2 - I.P.gs • xtOf (fun i ↦ x₀ i))
      have e : I.P.gs • xtL_X1 x₀ + (p.2 - I.P.gs • xtOf (fun i ↦ x₀ i)) = p.2 := by
        have : I.P.gs • xtOf (fun i ↦ x₀ i) = I.P.gs • xtL_X1 x₀ := rfl
        rw [this]; abel
      rwa [e] at this
    rw [hX0] at h2'
    rw [hrc] at hhi
    have hsLT : s ≤ I.P.LT := by linarith
    have hp2 : ‖p.2‖ < I.P.r1 := by rw [hr1]; linarith
    have hj := hjets N hN Fm n₀ i (by omega) p (by linarith) hp2
    have e : I.P.LT ^ (1 - (i : ℤ)) = I.P.LT * (I.P.LT ^ i)⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hLT.ne', zpow_one, zpow_neg, zpow_natCast]
    rw [e] at hj
    have hpow : s ^ i ≤ I.P.LT ^ i := pow_le_pow_left₀ hs.le hsLT i
    have hLi : 0 < I.P.LT ^ i := pow_pos hLT i
    calc s ^ i * ‖iteratedFDeriv ℝ i (nxFramed I.P n₀ om) p‖
        ≤ I.P.LT ^ i * (Cg * Scales.mt I.P * (I.P.LT * (I.P.LT ^ i)⁻¹)) :=
          mul_le_mul hpow hj (norm_nonneg _) hLi.le
      _ = B := by rw [hB]; field_simp
  have h2 := hCj I.P I.AH n₀ north x₀ ψ₀ s (I.P.gs * ‖x₀‖) om B hG hZ hC hJ
  have h1 := hth I.P I.AH n₀ north x₀ ψ₀ s (I.P.gs * ‖x₀‖) hG
  have h3 := endReadU_add'_X1 I.P n₀ north x₀ ψ₀ s (fun w ↦ I.P.gs • endTheta w.2) (basicPull I.P om) 3 Cth (Cj * B)
    hCth0 (by positivity) h1 h2
  refine aek_endReadU_mono I.P n₀ north x₀ ψ₀ s _ 3 _ _ h3 ?_
  have hBle : B ≤ Cg * (1 / 32) := by
    rw [hB, mul_assoc]
    exact mul_le_mul_of_nonneg_left (aek_mt_LT_le I.P) hCg0
  have := mul_le_mul_of_nonneg_left hBle hCj0
  linarith

theorem aek_psiSign_cases (Fm : Fam) (i : Fin 6) : BulkTorsion.psiSign Fm i = 1 ∨ BulkTorsion.psiSign Fm i = -1 := by
  cases Fm <;> fin_cases i <;> simp [BulkTorsion.psiSign]

theorem aek_readU_coframe : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : ConstructionInput) (Fm : Fam) (i : Fin 6) (n₀ : E3) (north : Bool)
    (x₀ : E3) (ψ₀ s : ℝ), AEndPt I north x₀ s →
    EndReadU I.P n₀ north x₀ ψ₀ s (k := 1) (aekCoFo I Fm i) 3 C := by
  obtain ⟨C, hC0, hC⟩ := aek_readU_endE
  refine ⟨C, hC0, fun I Fm i n₀ north x₀ ψ₀ s hAE => ?_⟩
  have hG := aend_ghpt' hAE
  obtain ⟨hs, hsle, -, hhi, -, -⟩ := hAE
  have hLT := I.P.LT_pos
  have hmt0 : 0 ≤ Scales.mt I.P := by unfold Scales.mt; have := I.P.L2_pos; have := I.P.L3_pos; positivity
  have hrc : Scales.rc I.P = I.P.LT / 8 := rfl
  have hm : Scales.mt I.P * (I.P.gs * ‖x₀‖) ≤ 1 := by
    have h1 := aek_mt_LT_le I.P
    have h2 : I.P.gs * ‖x₀‖ ≤ 7 / 32 * I.P.LT := by rw [hrc] at hhi; linarith
    calc Scales.mt I.P * (I.P.gs * ‖x₀‖) ≤ Scales.mt I.P * (7 / 32 * I.P.LT) := by gcongr
      _ = 7 / 32 * (Scales.mt I.P * I.P.LT) := by ring
      _ ≤ 1 := by nlinarith
  have h := hC I.P I.AH n₀ north x₀ ψ₀ s (I.P.gs * ‖x₀‖) hG hm (BulkTorsion.psiPerm Fm i)
  rcases aek_psiSign_cases Fm i with h1 | h1
  · have e : aekCoFo I Fm i = fun w ↦ endE I.P (BulkTorsion.psiPerm Fm i) w.1 w.2 := by
      funext q; simp [aekCoFo, h1]
    rw [e]; exact h
  · have e : aekCoFo I Fm i = fun w ↦ -(endE I.P (BulkTorsion.psiPerm Fm i) w.1 w.2) := by
      funext q; simp only [aekCoFo, h1]; exact neg_one_smul ℝ (endE I.P (BulkTorsion.psiPerm Fm i) q.1 q.2)
    rw [e]; exact X6.endReadU_neg_X6 _ _ _ _ _ _ _ _ _ h

end Approx
end EinsteinSmallDiameter
