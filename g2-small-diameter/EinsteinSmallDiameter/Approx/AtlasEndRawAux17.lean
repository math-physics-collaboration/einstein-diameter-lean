import EinsteinSmallDiameter.Approx.AtlasEndRawAux15
import EinsteinSmallDiameter.Approx.AtlasEndRawAux16
import EinsteinSmallDiameter.Approx.AtlasEndAux2

/-!
# AtlasEndRawAux17: the raw core end chart as a globally smooth map, and its `φ_prod` reading

For a centre `(x₀, s)` with `AEndPt`: `endRawΦ = toCoreCover ∘ endChartU ∘ sqBall(2c₀)` is smooth on `ℝ⁷`, equal to
`endChartU` on `B(0, 2c₀)` (inside the core cover), and its reading of `φ_prod` is the reading of `phiProdX` in `endChartU`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem aend_ghpt' {I : ConstructionInput} {north : Bool} {x₀ : E3} {s : ℝ} (h : AEndPt I north x₀ s) :
    GHPtG I.P I.AH north x₀ s (I.P.gs * ‖x₀‖) := by
  obtain ⟨hs, hsle, hlow, hhi, hR1, hdir⟩ := h
  have hg := I.P.gs_pos
  have hR := I.hR
  refine ⟨hs, ?_, hsle, le_refl _, hdir⟩
  have h1 : I.P.gs * (5 / 4 * I.AH.R₁) < I.P.gs * ‖x₀‖ := by nlinarith
  exact lt_of_mul_lt_mul_left h1 hg.le

/-- `AEndPt` at the centre of a parameter of a valid piece. -/
theorem endRaw_AEnd {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) {q : E8}
    (hq : q ∈ coreEndKp I c₀ B) : AEndPt I B.north (B.xc + q36 q) (q 7) := by
  have hrc : 0 < Scales.rc I.P := by unfold Scales.rc; exact div_pos I.P.LT_pos (by norm_num)
  have hB' := hB
  obtain ⟨hc, hδn, hδx, hs1, hlt, hs12, hr2, hx, hreg⟩ := hB'
  have hx0 := hx _ (aend_X_mem hB (q, 0))
  rw [aend_X_zero, acpt_sqBall_eq hδx hq.2.1] at hx0
  have hmem0 := aend_X_mem hB (q, 0)
  rw [aend_X_zero, acpt_sqBall_eq hδx hq.2.1] at hmem0
  refine ⟨lt_of_lt_of_le hs1 hq.2.2.2.1.1, aend_Kp_s_le hB hq, hx0.2.1, ?_, hx0.1, hx0.2.2⟩
  rcases hreg with h | h
  · linarith [h _ hmem0]
  · linarith [(h _ hmem0).2]

/-- The radius of the end chart on the unit ball and the region of its centre. -/
theorem endRaw_region {I : ConstructionInput} {north : Bool} {x₀ : E3} {s : ℝ} (h : AEndPt I north x₀ s)
    (hr1 : 2 * Scales.rc I.P ≤ I.P.r1) (n₀ : E3) (ψ₀ : ℝ) {w : E7} (hw : w ∈ ball (0 : E7) 1) :
    I.AH.R₁ < sqNorm (ghF I.P north x₀ ψ₀ s (wProj w)) ∧
    I.AH.r (endChartU I.P I.AH n₀ north x₀ ψ₀ s w).2 = sqNorm (ghF I.P north x₀ ψ₀ s (wProj w)) ∧
    7 / 8 * ‖x₀‖ ≤ sqNorm (ghF I.P north x₀ ψ₀ s (wProj w)) ∧
    sqNorm (ghF I.P north x₀ ψ₀ s (wProj w)) ≤ 9 / 8 * ‖x₀‖ ∧
    I.P.gs * I.AH.r (endChartU I.P I.AH n₀ north x₀ ψ₀ s w).2 < I.P.r1 := by
  have hG := aend_ghpt' h
  have hR1 := u1_end_R1G I.P I.AH north x₀ ψ₀ s _ hG w hw
  obtain ⟨hb1, hb2⟩ := u1_gh_ballG I.P I.AH north x₀ ψ₀ s _ hG w hw
  have hrad : I.AH.r (endChartU I.P I.AH n₀ north x₀ ψ₀ s w).2 = sqNorm (ghF I.P north x₀ ψ₀ s (wProj w)) :=
    I.AH.r_endMap _ hR1
  refine ⟨hR1, hrad, hb1, hb2, ?_⟩
  obtain ⟨hs0, hsle, hlow, hhi, hR1', hdir⟩ := h
  have hg := I.P.gs_pos
  have hrc : 0 < Scales.rc I.P := by unfold Scales.rc; exact div_pos I.P.LT_pos (by norm_num)
  rw [hrad]
  have : I.P.gs * sqNorm (ghF I.P north x₀ ψ₀ s (wProj w)) ≤ I.P.gs * (9 / 8 * ‖x₀‖) :=
    mul_le_mul_of_nonneg_left hb2 hg.le
  nlinarith

/-- The raw chart, squashed on `ℝ⁷` (identity on `B(0, 2c₀)`), as a map to the core cover. -/
noncomputable def endRawΦ (I : ConstructionInput) (B : CoreEndPiece I) (c₀ : ℝ) (q : E8) (w : E7) :
    CoreCover I.P I.AH :=
  toCoreCover I B.d (endChartU I.P I.AH (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7) (sqBall (2 * c₀) w))

theorem endRaw_mem {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) {q : E8}
    (hq : q ∈ coreEndKp I c₀ B) (hc3 : c₀ ≤ 1 / 4) (w : E7) :
    endChartU I.P I.AH (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7) (sqBall (2 * c₀) w) ∈
      coreCoverOpens I.P I.AH := by
  have hc0 : 0 < c₀ := hB.1
  have hn := acpt_sqBall_norm_le (r := 2 * c₀) (by positivity) w
  have hm : sqBall (2 * c₀) w ∈ ball (0 : E7) 1 := by
    rw [mem_ball_zero_iff]; linarith
  exact (endRaw_region (endRaw_AEnd hB hq) hB.2.2.2.2.2.2.1 _ _ hm).2.2.2.2

theorem endRaw_val {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) {q : E8}
    (hq : q ∈ coreEndKp I c₀ B) (hc3 : c₀ ≤ 1 / 4) (w : E7) :
    (endRawΦ I B c₀ q w).1 =
      endChartU I.P I.AH (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7) (sqBall (2 * c₀) w) := by
  unfold endRawΦ toCoreCover
  rw [dif_pos (endRaw_mem hB hq hc3 w)]

theorem endRaw_smooth {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) {q : E8}
    (hq : q ∈ coreEndKp I c₀ B) (hc3 : c₀ ≤ 1 / 4) :
    ContMDiff 𝓘₇ 𝓘₇ ∞ (endRawΦ I B c₀ q) := by
  have hc0 : 0 < c₀ := hB.1
  have hG := aend_ghpt' (endRaw_AEnd hB hq)
  obtain ⟨-, hE, -⟩ := endChartU_propsG I.P I.AH (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) hG
  have hσ : ContMDiff 𝓘₇ 𝓘₇ ∞ (fun w : E7 => sqBall (2 * c₀) w) :=
    (acpt_sqBall_contDiff (E := E7) (2 * c₀)).contMDiff
  have hy : ContMDiff 𝓘₇ 𝓘₇ ∞ (fun w : E7 =>
      endChartU I.P I.AH (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7) (sqBall (2 * c₀) w)) := by
    intro w
    have hm : sqBall (2 * c₀) w ∈ ball (0 : E7) 1 := by
      have hn := acpt_sqBall_norm_le (r := 2 * c₀) (by positivity) w
      rw [mem_ball_zero_iff]; linarith
    exact ((hE.contMDiffAt (isOpen_ball.mem_nhds hm)).comp w (hσ w))
  have hf : ContMDiff 𝓘₇ 𝓘₇ ∞ (fun w : E7 => (⟨endChartU I.P I.AH (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7)
      (sqBall (2 * c₀) w), endRaw_mem hB hq hc3 w⟩ : CoreCover I.P I.AH)) :=
    (ContMDiff.subtypeVal_comp_iff (coreCoverOpens I.P I.AH) _).1 hy
  have : endRawΦ I B c₀ q = fun w : E7 => (⟨endChartU I.P I.AH (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7)
      (sqBall (2 * c₀) w), endRaw_mem hB hq hc3 w⟩ : CoreCover I.P I.AH) := by
    funext w
    exact Subtype.ext (endRaw_val hB hq hc3 w)
  rw [this]; exact hf

/-- On `B(0, 2c₀)` the squashed chart is the raw chart. -/
theorem endRaw_eq_ball {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) {q : E8}
    (hq : q ∈ coreEndKp I c₀ B) (hc3 : c₀ ≤ 1 / 4) {w : E7} (hw : ‖w‖ ≤ 2 * c₀) :
    (endRawΦ I B c₀ q w).1 = endChartU I.P I.AH (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7) w := by
  rw [endRaw_val hB hq hc3, acpt_sqBall_eq (by linarith [hB.1]) hw]

/-- The reading of `φ_prod` in the squashed chart is the reading of `phiProdX` in the raw chart. -/
theorem endRaw_read {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) {q : E8}
    (hq : q ∈ coreEndKp I c₀ B) (hc3 : c₀ ≤ 1 / 4) {p : E7} (hp : ‖p‖ < 2 * c₀) :
    chartReading (endRawΦ I B c₀ q) (phiProd I.P I.AH) p =
      chartReading (endChartU I.P I.AH (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7)) (phiProdX I.P I.AH) p := by
  have hΦ := endRaw_smooth hB hq hc3
  have h1 : phiProd I.P I.AH = fun q : CoreCover I.P I.AH => phiProdX I.P I.AH q.1 := funext (phiProd_eq_X _ _)
  rw [h1, ← chartReading_val (coreCoverOpens I.P I.AH) _ _ hΦ p]
  have hev : (Subtype.val ∘ endRawΦ I B c₀ q) =ᶠ[nhds p]
      endChartU I.P I.AH (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7) := by
    filter_upwards [isOpen_ball.mem_nhds (show p ∈ ball (0 : E7) (2 * c₀) by simpa using hp)] with y hy
    exact endRaw_eq_ball hB hq hc3 (mem_ball_zero_iff.1 hy).le
  unfold chartReading
  rw [hev.mfderiv_eq]
  have hp' := hev.eq_of_nhds
  rw [hp']
  rfl

/-! ### The radius function on the raw chart -/

theorem endRaw_rho_gen {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ)
    {F : Fam} {y : CoreCover (IK Sf k).P (IK Sf k).AH}
    (hlo : (IK Sf k).P.gs < (IK Sf k).P.gs * (IK Sf k).AH.r y.1.2)
    (hhi : (IK Sf k).P.gs * (IK Sf k).AH.r y.1.2 ≤ 2 * Scales.rc (IK Sf k).P) :
    (Sf.datum hI k).ρ (coreMap (IK Sf k) F y) = (IK Sf k).P.gs * (IK Sf k).AH.r y.1.2 := by
  have hLT := (Sf.datum hI k).LT_lt
  have hrc : Scales.rc (IK Sf k).P = (IK Sf k).P.LT / 8 := rfl
  have hrad : (IK Sf k).rM (coreMap (IK Sf k) F y) = (IK Sf k).P.gs * (IK Sf k).AH.r y.1.2 :=
    coreMap_radius (IK Sf k) F y
  show min (max ((IK Sf k).rM (coreMap (IK Sf k) F y)) (IK Sf k).P.gs) (Scales.Lb (IK Sf k).P) = _
  rw [hrad, max_eq_left hlo.le]
  refine min_eq_left ?_
  have hLT' : (IK Sf k).P.LT < Scales.Lb (IK Sf k).P := hLT
  have := (IK Sf k).P.LT_pos
  linarith

theorem endRaw_rad {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) {q : E8}
    (hq : q ∈ coreEndKp I c₀ B) (hc3 : c₀ ≤ 1 / 4) {p : E7} (hp : ‖p‖ < 2 * c₀) :
    7 / 8 * ‖B.xc + q36 q‖ ≤ I.AH.r (endRawΦ I B c₀ q p).1.2 ∧
    I.AH.r (endRawΦ I B c₀ q p).1.2 ≤ 9 / 8 * ‖B.xc + q36 q‖ ∧
    I.P.gs < I.P.gs * I.AH.r (endRawΦ I B c₀ q p).1.2 ∧
    I.P.gs * I.AH.r (endRawΦ I B c₀ q p).1.2 ≤ 2 * Scales.rc I.P := by
  have hAE := endRaw_AEnd hB hq
  have hc0 : 0 < c₀ := hB.1
  have hm : p ∈ ball (0 : E7) 1 := by rw [mem_ball_zero_iff]; linarith
  obtain ⟨hR1, hrad, hb1, hb2, -⟩ := endRaw_region hAE hB.2.2.2.2.2.2.1 (B.nc + q03 q) (q 6) hm
  have he : (endRawΦ I B c₀ q p).1 =
      endChartU I.P I.AH (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7) p := endRaw_eq_ball hB hq hc3 hp.le
  rw [he, hrad]
  obtain ⟨hs0, hsle, hlow, hhi, hR1', hdir⟩ := hAE
  have hg := I.P.gs_pos
  have hR := I.hR
  have h2 := I.AH.two_lt_R₁
  have hrc : 0 < Scales.rc I.P := by unfold Scales.rc; exact div_pos I.P.LT_pos (by norm_num)
  have e1 : I.P.gs * (7 / 8 * ‖B.xc + q36 q‖) ≤ I.P.gs * sqNorm (ghF I.P B.north (B.xc + q36 q) (q 6) (q 7) (wProj p)) :=
    mul_le_mul_of_nonneg_left hb1 hg.le
  have e2 : I.P.gs * sqNorm (ghF I.P B.north (B.xc + q36 q) (q 6) (q 7) (wProj p)) ≤ I.P.gs * (9 / 8 * ‖B.xc + q36 q‖) :=
    mul_le_mul_of_nonneg_left hb2 hg.le
  refine ⟨hb1, hb2, ?_, ?_⟩
  · nlinarith [mul_lt_mul_of_pos_left h2 hg]
  · nlinarith

theorem endRaw_xlog_tendsto (C : ℝ) {ε : ℕ → ℝ} (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ C * ε k * Real.log (1 / ε k)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun k ↦ -C * (ε k * Real.log (ε k))) Filter.atTop
      (nhds (-C * (0 * Real.log 0))) :=
    (((Real.continuous_mul_log.tendsto 0).comp hε).const_mul (-C))
  simp only [zero_mul, mul_zero] at h1
  refine h1.congr (fun k ↦ ?_)
  rw [one_div, Real.log_inv]
  ring

/-- Parameters of a valid piece: the squashes are the identity. -/
theorem endRaw_psi_eq {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) {q : E8}
    (hq : q ∈ coreEndKp I c₀ B) (hc3 : c₀ ≤ 1 / 4) (v : E7) :
    coreEndPsi I c₀ B q v = coreMap I B.F (endRawΦ I B c₀ q (sqBall c₀ v)) := by
  obtain ⟨hc, hδn, hδx, hs1, hlt, hs12, -⟩ := hB
  obtain ⟨a, b, c, d, -⟩ := hq
  have e2 : sqBall B.δn (q03 q) = q03 q := acpt_sqBall_eq hδn a
  have e3 : sqBall B.δx (q36 q) = q36 q := acpt_sqBall_eq hδx b
  have e4 : sqIcc 0 (2 * Real.pi) (q 6) = q 6 := acpt_sqIcc_eq (by positivity) c
  have e5 : sqIcc B.s₁ B.s₂ (q 7) = q 7 := acpt_sqIcc_eq hlt d
  have hn := acpt_sqBall_norm_le hc v
  have e1 : sqBall (2 * c₀) (sqBall c₀ v) = sqBall c₀ v := acpt_sqBall_eq (by positivity) (by linarith)
  unfold coreEndPsi endRawΦ
  simp only [e1, e2, e3, e4, e5]

theorem coreEnd_raw_late' {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ cE > 0, ∀ c₀ ∈ Set.Ioc 0 cE, ∃ A K₀, 0 < A ∧ ∀ k, K₀ ≤ k → ∀ B : CoreEndPiece (Is (k + Sf.N₀)),
      CoreEndPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ coreEndKp (Is (k + Sf.N₀)) c₀ B,
        ∃ raw, RawChart (Sf.datum hI k) c₀ A (coreEndPsi (Is (k + Sf.N₀)) c₀ B q 0)
          (coreEndPsi (Is (k + Sf.N₀)) c₀ B q) raw := by
  obtain ⟨A₀, hA₀, hRef⟩ := atlasEnd_refPhi' hI Yc hY
  obtain ⟨δ, hδ0, hg0⟩ := ShellBoundsDiamAux.exists_formInner_add_two_sided
  have hg : ∀ w η : Alt 3, IsPositive w → formNorm w η ≤ δ → IsPositive (w + η) ∧ ∀ v : E7,
      (1 / 2) * formInner w v v ≤ formInner (w + η) v v :=
    fun w η hw hη => ⟨(hg0 w η hw hη).1, fun v => ((hg0 w η hw hη).2 v).1⟩
  refine ⟨1 / 16, by norm_num, fun c₀ hc₀ => ?_⟩
  have hc0 : 0 < c₀ := hc₀.1
  have hc16 : c₀ ≤ 1 / 16 := hc₀.2
  have hε : Filter.Tendsto (fun k ↦ Scales.ε (Is (k + Sf.N₀)).P) Filter.atTop (nhds 0) :=
    (fam_scales hI Sf).gs_LT
  have htend : Filter.Tendsto (fun k => (Sf.S k).err) Filter.atTop (nhds 0) :=
    (endRaw_xlog_tendsto Sf.C hε).congr (fun k => (Sf.err_eq k).symm)
  set Mc : ℝ := |Sf.K A₀| * (2 * c₀)⁻¹ ^ 3 + 1 with hMc
  have hMc0 : 0 < Mc := by positivity
  have hthr : 0 < min δ (1 / Mc) := lt_min hδ0 (by positivity)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1
    ((Metric.tendsto_nhds.1 htend) (min δ (1 / Mc)) hthr)
  refine ⟨2 * A₀ + 1, K₀, by positivity, fun k hk B hB q hq => ?_⟩
  have herr : |(Sf.S k).err| < min δ (1 / Mc) := by
    have := hK₀ k hk
    rwa [Real.dist_eq, sub_zero] at this
  have hδ' : (Sf.S k).err ≤ δ := (le_abs_self _).trans (herr.le.trans (min_le_left _ _))
  have hlate : Sf.K A₀ * (Sf.S k).err * (2 * c₀)⁻¹ ^ 3 ≤ 1 := by
    have h1 : |(Sf.S k).err| ≤ 1 / Mc := herr.le.trans (min_le_right _ _)
    have h2 : Sf.K A₀ * (Sf.S k).err * (2 * c₀)⁻¹ ^ 3 ≤ |Sf.K A₀| * |(Sf.S k).err| * (2 * c₀)⁻¹ ^ 3 := by
      have := (le_abs_self (Sf.K A₀ * (Sf.S k).err))
      rw [abs_mul] at this
      exact mul_le_mul_of_nonneg_right this (by positivity)
    refine h2.trans ?_
    have h3 : |Sf.K A₀| * |(Sf.S k).err| * (2 * c₀)⁻¹ ^ 3 = (|Sf.K A₀| * (2 * c₀)⁻¹ ^ 3) * |(Sf.S k).err| := by ring
    rw [h3]
    calc (|Sf.K A₀| * (2 * c₀)⁻¹ ^ 3) * |(Sf.S k).err| ≤ Mc * (1 / Mc) := by
          gcongr
          · linarith [hMc]
      _ = 1 := by field_simp
  have hc4 : c₀ ≤ 1 / 4 := by linarith
  have hAE := endRaw_AEnd hB hq
  have hΦ := endRaw_smooth hB hq hc4
  have hq7 : 0 < q 7 := hAE.1
  obtain ⟨hC1, hH1, hP1⟩ := hRef (k + Sf.N₀) (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7) hAE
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
  obtain ⟨hcd, hhd, hpm, hinv⟩ := appRaw_generic Sf k hc0 (by linarith : c₀ ≤ 1 / 2) hA₀ hq7 hg hδ' hlate B.F
    (endRawΦ (IK Sf k) B c₀ q) hΦ hreg hC hH hM hP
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
    exact hhd.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · intro p hp
    rw [hρ0]
    simp only [hread_app]
    obtain ⟨hpos, hmet⟩ := hpm p hp
    refine ⟨hpos, fun v => (le_trans ?_ (hmet v))⟩
    gcongr
    linarith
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
