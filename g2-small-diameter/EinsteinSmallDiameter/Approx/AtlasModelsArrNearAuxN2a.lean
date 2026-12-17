import EinsteinSmallDiameter.Approx.AtlasModelsArrNear1
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrAlg
import EinsteinSmallDiameter.Approx.ExtGammaDefsU
import EinsteinSmallDiameter.Approx.AtlasEndKernelAux3

/-!
# Near-plane frame, part a: the end chart `Φ` with overshoot `ε` and its lift `Λ`

* `NfPt I north x₀ s ε`: centre data of a near-plane end chart (`2s ≤ g_s|x₀|`, `2R < g_s|x₀|`, Dirac side, overshoot
  `0 < ε ≤ 1` with `g_s(|x₀| + (1+ε)κ) < r₁`, `κ = s/(8g_s)`).
* `nfPhi`: `w ↦ toCoreCover d (endChartU … (arrNSq ε w))`; `nfPhi_smooth`, `nfPhi_val` (equal to `endChartU` on `B(0,1)`).
* `nf_lift_exists`: the lift `Λ` through `aek_Phi_exists` with `coreMap Fm (Φ w) = bulkMap (Λ w)` for all `w`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear
namespace N2a

open Construction Existence Nil Models AHEndModel EndDefs

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Centre data of a near-plane end chart. -/
def NfPt (I : ConstructionInput) (north : Bool) (x₀ : E3) (s ε : ℝ) : Prop :=
  0 < s ∧ 2 * s ≤ I.P.gs * ‖x₀‖ ∧ 2 * I.P.R < I.P.gs * ‖x₀‖ ∧ (if north then 0 ≤ x₀ 2 else x₀ 2 ≤ 0) ∧
    0 < ε ∧ ε ≤ 1 ∧ I.P.gs * (‖x₀‖ + (1 + ε) * ghκ I.P s) < I.P.r1

theorem nf_x0_pos {I : ConstructionInput} {north : Bool} {x₀ : E3} {s ε : ℝ} (h : NfPt I north x₀ s ε) :
    2 * I.AH.R₁ < ‖x₀‖ := by
  obtain ⟨-, -, hR, -⟩ := h
  have hg := I.P.gs_pos
  have h1 := I.hR
  by_contra hc
  push Not at hc
  nlinarith

theorem nf_kappa_le {I : ConstructionInput} {north : Bool} {x₀ : E3} {s ε : ℝ} (h : NfPt I north x₀ s ε) :
    ghκ I.P s ≤ ‖x₀‖ / 16 := by
  obtain ⟨hs, h2, -⟩ := h
  have hg := I.P.gs_pos
  unfold ghκ
  rw [div_le_iff₀ (by positivity)]
  have : ‖x₀‖ / 16 * (8 * I.P.gs) = I.P.gs * ‖x₀‖ / 2 := by ring
  rw [this]; linarith

theorem nf_kappa_nonneg {I : ConstructionInput} {north : Bool} {x₀ : E3} {s ε : ℝ} (h : NfPt I north x₀ s ε) :
    0 ≤ ghκ I.P s := by
  have hg := I.P.gs_pos
  have := h.1
  unfold ghκ; positivity

theorem nf_ghpt {I : ConstructionInput} {north : Bool} {x₀ : E3} {s ε : ℝ} (h : NfPt I north x₀ s ε) :
    GHPt I.P I.AH north x₀ s (I.P.gs * ‖x₀‖) := by
  have hx := nf_x0_pos h
  obtain ⟨hs, h2, -, hd, -⟩ := h
  refine ⟨hs, hx, by linarith, le_rfl, hd⟩

theorem nf_ball_pt {I : ConstructionInput} {north : Bool} {x₀ : E3} {s ε : ℝ} (h : NfPt I north x₀ s ε)
    (w : E4) (hw : ‖w‖ ≤ 2) : ‖(x₀ + ghκ I.P s • ghX3 w) - x₀‖ ≤ ‖x₀‖ / 8 := by
  have hκ := nf_kappa_le h
  have hκ0 := nf_kappa_nonneg h
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hκ0]
  calc ghκ I.P s * ‖ghX3 w‖ ≤ ghκ I.P s * 2 :=
        mul_le_mul_of_nonneg_left ((u1_ghX3_norm_leG w).trans hw) hκ0
    _ ≤ ‖x₀‖ / 8 := by linarith

theorem nf_dirac0 {north : Bool} {x₀ : E3} (hd : if north then 0 ≤ x₀ 2 else x₀ 2 ≤ 0) :
    ‖x₀‖ / 2 ≤ ‖x₀‖ + (if north then x₀ 2 else -x₀ 2) := by
  have := norm_nonneg x₀
  split_ifs at hd ⊢ <;> linarith

theorem nf_hc {I : ConstructionInput} {north : Bool} {x₀ : E3} {s ε : ℝ} (h : NfPt I north x₀ s ε)
    (w : E4) (hw : ‖w‖ ≤ 2) :
    if north then 0 < ‖x₀ + ghκ I.P s • ghX3 w‖ + (x₀ + ghκ I.P s • ghX3 w) 2
      else 0 < ‖x₀ + ghκ I.P s • ghX3 w‖ - (x₀ + ghκ I.P s • ghX3 w) 2 := by
  obtain ⟨r1, r2, r3⟩ := u1_regionG north x₀ _ (nf_dirac0 h.2.2.2.1) (nf_ball_pt h w hw)
  have : 0 < ‖x₀‖ := by have := nf_x0_pos h; have := I.AH.two_lt_R₁; linarith
  split_ifs at r3 ⊢ <;> linarith

theorem nf_sqNorm {I : ConstructionInput} {north : Bool} {x₀ : E3} {s ε : ℝ} (h : NfPt I north x₀ s ε) (ψ₀ : ℝ)
    (w : E4) (hw : ‖w‖ ≤ 2) :
    sqNorm (ghF I.P north x₀ ψ₀ s w) = ‖x₀ + ghκ I.P s • ghX3 w‖ := by
  unfold ghF
  exact (u1_ghZ_specG north _ _ (nf_hc h w hw)).1

theorem nf_sqNorm_bounds {I : ConstructionInput} {north : Bool} {x₀ : E3} {s ε : ℝ} (h : NfPt I north x₀ s ε)
    (ψ₀ : ℝ) (w : E4) (hw : ‖w‖ ≤ 2) :
    7 / 8 * ‖x₀‖ ≤ sqNorm (ghF I.P north x₀ ψ₀ s w) ∧ sqNorm (ghF I.P north x₀ ψ₀ s w) ≤ 9 / 8 * ‖x₀‖ := by
  rw [nf_sqNorm h ψ₀ w hw]
  obtain ⟨r1, r2, -⟩ := u1_regionG north x₀ _ (nf_dirac0 h.2.2.2.1) (nf_ball_pt h w hw)
  exact ⟨r1, r2⟩

theorem nf_sqNorm_le {I : ConstructionInput} {north : Bool} {x₀ : E3} {s ε : ℝ} (h : NfPt I north x₀ s ε)
    (ψ₀ : ℝ) (w : E4) (hw : ‖w‖ ≤ 2) :
    sqNorm (ghF I.P north x₀ ψ₀ s w) ≤ ‖x₀‖ + ghκ I.P s * ‖w‖ := by
  rw [nf_sqNorm h ψ₀ w hw]
  have hκ0 := nf_kappa_nonneg h
  calc ‖x₀ + ghκ I.P s • ghX3 w‖ ≤ ‖x₀‖ + ‖ghκ I.P s • ghX3 w‖ := norm_add_le _ _
    _ ≤ ‖x₀‖ + ghκ I.P s * ‖w‖ := by
        rw [norm_smul, Real.norm_of_nonneg hκ0]
        gcongr
        exact u1_ghX3_norm_leG w

theorem nf_ghF_contDiffAt {I : ConstructionInput} {north : Bool} {x₀ : E3} {s ε : ℝ} (h : NfPt I north x₀ s ε)
    (ψ₀ : ℝ) (w : E4) (hw : ‖w‖ ≤ 2) : ContDiffAt ℝ ∞ (ghF I.P north x₀ ψ₀ s) w := by
  have hc := nf_hc h w hw
  have hH : ContDiffAt ℝ ∞ (fun w : E4 => ghHopf north (x₀ + ghκ I.P s • ghX3 w)) w :=
    (u1_contDiffAt_hopfG north _ hc).comp w
      ((contDiffAt_const.add ((ghX3.contDiff.const_smul (ghκ I.P s)).contDiffAt)))
  have hp : ContDiff ℝ ∞ (fun w : E4 => Complex.exp (Complex.I * (((ψ₀ + ghκ I.P s * w.ofLp 0) / 4 : ℝ) : ℂ))) := by
    apply Complex.contDiff_exp.comp
    apply contDiff_const.mul
    apply Complex.ofRealCLM.contDiff.comp
    exact (contDiff_const.add (contDiff_const.mul (u1_contDiff_coord4G 0))).div_const 4
  exact hp.contDiffAt.smul hH

/-- The overshoot chart image has norm `< 1 + ε` hence `≤ 2`. -/
theorem nf_sq_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (v : E7) : ‖arrNSq ε v‖ ≤ 2 := by
  have := arrNSq_norm_lt hε v
  linarith

/-- The squashed end chart lies in the core cover. -/
theorem nf_mem {I : ConstructionInput} {north : Bool} {x₀ : E3} {s ε : ℝ} (h : NfPt I north x₀ s ε)
    (n₀ : E3) (ψ₀ : ℝ) (v : E7) :
    endChartU I.P I.AH n₀ north x₀ ψ₀ s (arrNSq ε v) ∈ coreCoverOpens I.P I.AH := by
  have hε := h.2.2.2.2.1
  have hε1 := h.2.2.2.2.2.1
  have hlt := arrNSq_norm_lt hε v
  have hw : ‖wProj (arrNSq ε v)‖ ≤ 2 := (prc_wProj_norm_le _).trans (nf_sq_le hε hε1 v)
  have hz := (nf_sqNorm_bounds h ψ₀ _ hw).1
  have hx := nf_x0_pos h
  have hR := I.AH.two_lt_R₁
  have hrad : I.AH.r (endChartU I.P I.AH n₀ north x₀ ψ₀ s (arrNSq ε v)).2 =
      sqNorm (ghF I.P north x₀ ψ₀ s (wProj (arrNSq ε v))) :=
    I.AH.r_endMap _ (by linarith)
  show I.P.gs * I.AH.r (endChartU I.P I.AH n₀ north x₀ ψ₀ s (arrNSq ε v)).2 < I.P.r1
  rw [hrad]
  have h1 := nf_sqNorm_le h ψ₀ _ hw
  have hκ0 := nf_kappa_nonneg h
  have hn : ‖wProj (arrNSq ε v)‖ < 1 + ε := lt_of_le_of_lt (prc_wProj_norm_le _) hlt
  have h2 : sqNorm (ghF I.P north x₀ ψ₀ s (wProj (arrNSq ε v))) < ‖x₀‖ + (1 + ε) * ghκ I.P s := by
    have : ghκ I.P s * ‖wProj (arrNSq ε v)‖ ≤ ghκ I.P s * (1 + ε) :=
      mul_le_mul_of_nonneg_left hn.le hκ0
    have hκp : 0 < ghκ I.P s := by
      have hg := I.P.gs_pos
      have := h.1
      unfold ghκ; positivity
    have : ghκ I.P s * ‖wProj (arrNSq ε v)‖ < ghκ I.P s * (1 + ε) := mul_lt_mul_of_pos_left hn hκp
    linarith
  have hg := I.P.gs_pos
  calc I.P.gs * sqNorm (ghF I.P north x₀ ψ₀ s (wProj (arrNSq ε v)))
      < I.P.gs * (‖x₀‖ + (1 + ε) * ghκ I.P s) := mul_lt_mul_of_pos_left h2 hg
    _ < I.P.r1 := h.2.2.2.2.2.2

theorem nf_endChartU_at {I : ConstructionInput} {north : Bool} {x₀ : E3} {s ε : ℝ} (h : NfPt I north x₀ s ε)
    (n₀ : E3) (ψ₀ : ℝ) (v : E7) (hv : ‖v‖ ≤ 2) :
    ContMDiffAt 𝓘₇ 𝓘₇ ∞ (endChartU I.P I.AH n₀ north x₀ ψ₀ s) v := by
  have hw : ‖wProj v‖ ≤ 2 := (prc_wProj_norm_le v).trans hv
  have hz := (nf_sqNorm_bounds h ψ₀ _ hw).1
  have hx := nf_x0_pos h
  have hR := I.AH.two_lt_R₁
  exact rawChart_contMDiffAt I.AH n₀ (chartT I.P n₀ s) _ v
    ((endMap_contMDiffAt' I.AH (by linarith)).comp (wProj v) (nf_ghF_contDiffAt h ψ₀ _ hw).contMDiffAt)

/-- **The near-plane end chart** (globally smooth, into the core cover). -/
noncomputable def nfPhi (I : ConstructionInput) (d : CoreCover I.P I.AH) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s ε : ℝ) : E7 → CoreCover I.P I.AH :=
  fun v ↦ toCoreCover I d (endChartU I.P I.AH n₀ north x₀ ψ₀ s (arrNSq ε v))

theorem nfPhi_val {I : ConstructionInput} (d : CoreCover I.P I.AH) {north : Bool} {x₀ : E3} {s ε : ℝ}
    (h : NfPt I north x₀ s ε) (n₀ : E3) (ψ₀ : ℝ) (v : E7) :
    (nfPhi I d n₀ north x₀ ψ₀ s ε v).1 = endChartU I.P I.AH n₀ north x₀ ψ₀ s (arrNSq ε v) := by
  unfold nfPhi toCoreCover
  rw [dif_pos (nf_mem h n₀ ψ₀ v)]

theorem nfPhi_val_ball {I : ConstructionInput} (d : CoreCover I.P I.AH) {north : Bool} {x₀ : E3} {s ε : ℝ}
    (h : NfPt I north x₀ s ε) (n₀ : E3) (ψ₀ : ℝ) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    (nfPhi I d n₀ north x₀ ψ₀ s ε v).1 = endChartU I.P I.AH n₀ north x₀ ψ₀ s v := by
  rw [nfPhi_val d h n₀ ψ₀ v, arrNSq_eq ε (mem_ball_zero_iff.1 hv).le]

theorem nfPhi_smooth {I : ConstructionInput} (d : CoreCover I.P I.AH) {north : Bool} {x₀ : E3} {s ε : ℝ}
    (h : NfPt I north x₀ s ε) (n₀ : E3) (ψ₀ : ℝ) :
    ContMDiff 𝓘₇ 𝓘₇ ∞ (nfPhi I d n₀ north x₀ ψ₀ s ε) := by
  have hε := h.2.2.2.2.1
  have hε1 := h.2.2.2.2.2.1
  have hσ : ContMDiff 𝓘₇ 𝓘₇ ∞ (fun w : E7 => arrNSq ε w) := (arrNSq_contDiff ε).contMDiff
  have hy : ContMDiff 𝓘₇ 𝓘₇ ∞ (fun w : E7 => endChartU I.P I.AH n₀ north x₀ ψ₀ s (arrNSq ε w)) := by
    intro w
    exact (nf_endChartU_at h n₀ ψ₀ _ (nf_sq_le hε hε1 w)).comp w (hσ w)
  have hf : ContMDiff 𝓘₇ 𝓘₇ ∞ (fun w : E7 => (⟨endChartU I.P I.AH n₀ north x₀ ψ₀ s (arrNSq ε w),
      nf_mem h n₀ ψ₀ w⟩ : CoreCover I.P I.AH)) :=
    (ContMDiff.subtypeVal_comp_iff (coreCoverOpens I.P I.AH) _).1 hy
  have : nfPhi I d n₀ north x₀ ψ₀ s ε = fun w : E7 => (⟨endChartU I.P I.AH n₀ north x₀ ψ₀ s (arrNSq ε w),
      nf_mem h n₀ ψ₀ w⟩ : CoreCover I.P I.AH) := by
    funext w
    exact Subtype.ext (nfPhi_val d h n₀ ψ₀ w)
  rw [this]; exact hf

/-- Region facts of the chart in the end coordinate: `R < g_s |z|²` and `R₁ < |z|²` for `‖w‖ ≤ 2`. -/
theorem nf_region {I : ConstructionInput} {north : Bool} {x₀ : E3} {s ε : ℝ} (h : NfPt I north x₀ s ε)
    (ψ₀ : ℝ) (w : E4) (hw : ‖w‖ ≤ 2) :
    I.AH.R₁ < sqNorm (ghF I.P north x₀ ψ₀ s w) ∧ I.P.R < I.P.gs * sqNorm (ghF I.P north x₀ ψ₀ s w) := by
  have hz := (nf_sqNorm_bounds h ψ₀ w hw).1
  have hg := I.P.gs_pos
  have hR := h.2.2.1
  have h1 := I.hR
  have hx := nf_x0_pos h
  have hxp : 0 < ‖x₀‖ := by have := I.AH.two_lt_R₁; linarith
  refine ⟨by linarith, ?_⟩
  have : I.P.gs * (7 / 8 * ‖x₀‖) ≤ I.P.gs * sqNorm (ghF I.P north x₀ ψ₀ s w) :=
    mul_le_mul_of_nonneg_left hz hg.le
  nlinarith

/-- **The lift `Λ`** of the squashed end chart to the bulk cover. -/
theorem nf_lift_exists {I : ConstructionInput} (d : CoreCover I.P I.AH) (Fm : Fam) {north : Bool} {x₀ : E3}
    {s ε : ℝ} (h : NfPt I north x₀ s ε) (n₀ : E3) (ψ₀ : ℝ) :
    ∃ Λ : E7 → BulkCover I.D, ContMDiff 𝓘₇ 𝓘₇ ∞ Λ ∧
      (∀ w ∈ ball (0 : E7) 1, (Λ w).1 = I.N.lift Fm (ghChartW I.P n₀ north x₀ ψ₀ s w)) ∧
      ∀ w, coreMap I Fm (nfPhi I d n₀ north x₀ ψ₀ s ε w) = bulkMap I (Λ w) := by
  have hε := h.2.2.2.2.1
  have hε1 := h.2.2.2.2.2.1
  set wm : E7 → E3 × C2 := fun v => ghChartW I.P n₀ north x₀ ψ₀ s (arrNSq ε v) with hwm
  have hwn : ∀ v, ‖wProj (arrNSq ε v)‖ ≤ 2 := fun v => (prc_wProj_norm_le _).trans (nf_sq_le hε hε1 v)
  have hwd : ContDiff ℝ ∞ wm := by
    rw [contDiff_iff_contDiffAt]
    intro v
    have hσ : ContDiffAt ℝ ∞ (fun w : E7 => arrNSq ε w) v := (arrNSq_contDiff ε).contDiffAt
    have h1 : ContDiffAt ℝ ∞ (fun w : E7 => ghF I.P north x₀ ψ₀ s (wProj (arrNSq ε w))) v :=
      ContDiffAt.comp (g := ghF I.P north x₀ ψ₀ s) (f := fun w : E7 => wProj (arrNSq ε w)) v
        (nf_ghF_contDiffAt h ψ₀ _ (hwn v)) (wProj.contDiff.contDiffAt.comp v hσ)
    have h0 : ContDiffAt ℝ ∞ (fun w : E7 => n₀ + chartT I.P n₀ s (arrNSq ε w)) v :=
      contDiffAt_const.add ((chartT I.P n₀ s).contDiff.contDiffAt.comp v hσ)
    exact h0.prodMk h1
  have hmem : ∀ v, wm v ∈ tubeDom I.P := by
    intro v
    have hz := nf_sqNorm_bounds h ψ₀ _ (hwn v)
    have hz2 := nf_sqNorm_le h ψ₀ _ (hwn v)
    have hx := nf_x0_pos h
    have hxp : 0 < ‖x₀‖ := by have := I.AH.two_lt_R₁; linarith
    have hn : ‖wProj (arrNSq ε v)‖ < 1 + ε :=
      lt_of_le_of_lt (prc_wProj_norm_le _) (arrNSq_norm_lt hε v)
    have hκp : 0 < ghκ I.P s := by
      have hg := I.P.gs_pos
      have := h.1
      unfold ghκ; positivity
    have hg := I.P.gs_pos
    refine ⟨by show 0 < sqNorm (ghF I.P north x₀ ψ₀ s (wProj (arrNSq ε v))); linarith, ?_⟩
    show I.P.gs * sqNorm (ghF I.P north x₀ ψ₀ s (wProj (arrNSq ε v))) < I.P.r1
    have h2 : sqNorm (ghF I.P north x₀ ψ₀ s (wProj (arrNSq ε v))) < ‖x₀‖ + (1 + ε) * ghκ I.P s := by
      have : ghκ I.P s * ‖wProj (arrNSq ε v)‖ < ghκ I.P s * (1 + ε) := mul_lt_mul_of_pos_left hn hκp
      linarith
    calc I.P.gs * sqNorm (ghF I.P north x₀ ψ₀ s (wProj (arrNSq ε v)))
        < I.P.gs * (‖x₀‖ + (1 + ε) * ghκ I.P s) := mul_lt_mul_of_pos_left h2 hg
      _ < I.P.r1 := h.2.2.2.2.2.2
  obtain ⟨Λ, hΛs, hΛv, hΛc⟩ := aek_Phi_exists I Fm (nfPhi I d n₀ north x₀ ψ₀ s ε) wm hwd
    (fun v => by rw [nfPhi_val d h n₀ ψ₀ v]; rfl)
    (fun v => by rw [nfPhi_val d h n₀ ψ₀ v]; rfl) hmem
    (fun v => (nf_region h ψ₀ _ (hwn v)).1) (fun v => (nf_region h ψ₀ _ (hwn v)).2)
  refine ⟨Λ, hΛs, fun w hw => ?_, hΛc⟩
  rw [hΛv w]
  simp only [hwm]
  rw [arrNSq_eq ε (mem_ball_zero_iff.1 hw).le]

end N2a
end ArrNear
end Approx
end EinsteinSmallDiameter
