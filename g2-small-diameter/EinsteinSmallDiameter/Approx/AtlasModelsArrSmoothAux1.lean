import EinsteinSmallDiameter.Approx.AtlasModelsArrWeightAux2
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighWeightAux4

/-!
# Array lemmas A1 `arr_smooth` and A4 `arr_base`: follows from the geometry lemmas

* `arr_smooth'` (statement of `arr_smooth`): from `arrG_chart` (flow domain at time `1` for the squashed offset, whose norm is
  `≤ 37/20 · rad v` by `arrG_sqBall_norm`), `abx_chart_smoothAt`, `bulkMap_smooth`; non-admissible `v`: constant chart.
* `arr_base'` (statement of `arr_base`): `rmin(y₀) = s` (`s < L_b` and `s ≥ 100 R > g_s`), `arrG_rmin` at `w = 0` gives
  `dist(0, L) ≥ 1/(1 + δ) ≥ 1/2 ≥ 1/Rm`; `Ψ_0 0 = bulkMap p₀` by unfolding (`abr_chartUp_zero`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem arrS_afVec_add (F : Fam) (y z : E7) : afVec F (y + z) = afVec F y + afVec F z := by
  ext i
  fin_cases i <;> cases F <;> simp [afVec] <;> ring

theorem arrS_afVec_smul (F : Fam) (c : ℝ) (y : E7) : afVec F (c • y) = c • afVec F y := by
  ext i
  fin_cases i <;> cases F <;> simp [afVec] <;> ring

/-- `afVec F` as a continuous linear map (copy of `traAfL`, kept local to avoid a dependency on that file). -/
noncomputable def arrAfL (F : Fam) : E7 →L[ℝ] E7 :=
  LinearMap.toContinuousLinearMap
    { toFun := afVec F
      map_add' := arrS_afVec_add F
      map_smul' := arrS_afVec_smul F }

theorem arrS_afL_apply (F : Fam) (y : E7) : arrAfL F y = afVec F y := rfl

/-- `afVec F` is smooth (it is the linear map `arrAfL F`). -/
theorem arrS_afVec_contDiff (F : Fam) : ContDiff ℝ ∞ (afVec F) := by
  have : afVec F = fun y => arrAfL F y := funext fun y => (arrS_afL_apply F y).symm
  rw [this]; exact (arrAfL F).contDiff

theorem arrS_afVec_zero (F : Fam) : afVec F 0 = 0 := by
  rw [← arrS_afL_apply]; exact map_zero _

/-- Positivity of the chart radius at an admissible centre. -/
theorem arrS_rad_pos (m : FlatModel) {R : ℝ} (hR : 0 < R) {v : E7} (hv : v ∈ m.Adm R) : 0 < m.rad v := by
  have hd : 0 < infDist v m.L := lt_of_lt_of_le (one_div_pos.2 hR) hv.2
  unfold FlatModel.rad; exact lt_min one_pos (by linarith)

/-- **A1 `arr_smooth`** (same statement), follows from `arrG_chart`. -/
theorem arr_smooth' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
        ∀ v, ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) := by
  obtain ⟨N₁, Cg, -, hch⟩ := arrG_chart hI C K Kt Cp
  refine ⟨N₁, fun Sf hT k p₀ fr Rm hA v => ?_⟩
  set s := hiS hI Sf k p₀ with hs
  set m := arrM hI Sf k p₀ fr with hm
  by_cases hv : v ∈ m.Adm Rm
  · have hRm : (0 : ℝ) < Rm := by linarith [hA.2.1]
    have hrad := arrS_rad_pos m hRm hv
    have hfun : arrP hI Sf k p₀ fr m Rm v = fun p => bulkMap (Is (k + Sf.N₀)) (bulkChartUp (Is (k + Sf.N₀)) (arrCentre (Is (k + Sf.N₀)) p₀ fr s v) s
        (afVec fr.F (sqBall (13 / 10 * m.rad v) (p - v)))) :=
      funext fun p => arrPsi_eq_up (Is (k + Sf.N₀)) p₀ fr s m Rm hv p
    rw [hfun]
    intro p
    have hu : ‖sqBall (13 / 10 * m.rad v) (p - v)‖ ≤ 37 / 20 * m.rad v :=
      (arrG_sqBall_norm (by positivity) _).trans (by linarith)
    have hdom := (((hch Sf hT k p₀ fr Rm hA).2 v hv).2 _ hu).1 1 ⟨zero_le_one, le_rfl⟩
    have hw : ContDiff ℝ ∞ (fun q : E7 => afVec fr.F (sqBall (13 / 10 * m.rad v) (q - v))) :=
      (arrS_afVec_contDiff fr.F).comp ((acpt_sqBall_contDiff _).comp (contDiff_id.sub contDiff_const))
    exact ((bulkMap_smooth (I := Is (k + Sf.N₀))).contMDiffAt).comp p (abx_chart_smoothAt (Is (k + Sf.N₀)) _ s hw hdom)
  · have hfun : arrP hI Sf k p₀ fr m Rm v = fun _ => bulkMap (Is (k + Sf.N₀)) p₀ := by
      funext q; unfold arrP arrPsi; rw [if_neg hv]
    rw [hfun]
    exact contMDiff_const

/-- The frame point is the base point of `p₀`: `arrPt 0 = π(p₀)`. -/
theorem arrS_arrPt_zero (I : ConstructionInput) (p₀ : BulkCover I.D) (fr : ArrFrame) (s : ℝ)
    (hfr : ArrFrameAt I.P (bulkProj I.D p₀) fr) : arrPt I.P fr s 0 = bulkProj I.D p₀ := by
  have h := hfr.2.2.2.2.2.1
  unfold arrPt
  have hv : v16 (0 : E7) = 0 := by ext j; simp [v16]
  rw [hv, smul_zero, add_zero]
  exact h

theorem arrS_two_gs_lt_R (I : ConstructionInput) : 2 * I.P.gs < I.P.R := by
  have h1 := I.hR
  have h2 := I.AH.two_lt_R₁
  have h3 := I.P.gs_pos
  nlinarith

/-- `s = rmin(π p₀)` under the array hypotheses (`g_s < s < L_b`). -/
theorem arrS_s_eq_rmin (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (fr : ArrFrame) (Rm : ℝ) (hA : ArrHyp hI Sf k p₀ fr Rm) :
    rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p₀) =
      hiS hI Sf k p₀ := by
  obtain ⟨-, hR2, -, hmar, hfar⟩ := hA
  have hs0 := whn_s_pos hI Sf k p₀
  have hlt : hiS hI Sf k p₀ < Scales.Lb (Is (k + Sf.N₀)).P := by nlinarith
  have h1 := whn_rmin_le_s hI Sf k p₀ hlt
  have hgR := arrS_two_gs_lt_R (Is (k + Sf.N₀))
  have hg := (Is (k + Sf.N₀)).P.gs_pos
  have hRpos := (Is (k + Sf.N₀)).P.R_pos
  have e := whn_rho_bulk hI Sf k p₀
  have hmin : hiS hI Sf k p₀ ≤ max (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (bulkProj (Is (k + Sf.N₀)).D p₀)) (Is (k + Sf.N₀)).P.gs := by
    show (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) ≤ _
    rw [e]; exact min_le_left _ _
  rcases le_total (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (bulkProj (Is (k + Sf.N₀)).D p₀)) (Is (k + Sf.N₀)).P.gs with h | h
  · rw [max_eq_right h] at hmin
    nlinarith
  · rw [max_eq_left h] at hmin
    exact le_antisymm h1 hmin

/-- **A4 `arr_base`** (same statement), follows from `arrG_rmin`. -/
theorem arr_base' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
        (0 : E7) ∈ (arrM hI Sf k p₀ fr).Adm Rm ∧ (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) 0 0 = (Sf.bulkMapD hI k p₀) := by
  obtain ⟨N₁, Cg, hCg, hr⟩ := arrG_rmin hI C K Kt Cp
  refine ⟨N₁, fun Sf hT k p₀ fr Rm hA => ?_⟩
  set s := hiS hI Sf k p₀ with hs
  set m := arrM hI Sf k p₀ fr with hm
  obtain ⟨hδ, hw⟩ := hr Sf hT k p₀ fr Rm hA
  have hR2 : 2 ≤ Rm := hA.2.1
  have hs0 : 0 < s := whn_s_pos hI Sf k p₀
  have h0 := (hw 0 (by simp; linarith)).2
  rw [arrS_arrPt_zero (Is (k + Sf.N₀)) p₀ fr s hA.1, arrS_s_eq_rmin hI Sf k p₀ fr Rm hA] at h0
  have hfr0 : 0 ≤ famRatio Sf k ^ (1 / 2 : ℝ) := by
    unfold famRatio
    exact Real.rpow_nonneg (div_nonneg (Is (k + Sf.N₀)).P.LT_pos.le (by
      have := whn_4LT hI (k + Sf.N₀); linarith [(Is (k + Sf.N₀)).P.LT_pos])) _
  set δ := Cg * famRatio Sf k ^ (1 / 2 : ℝ) with hδdef
  have hδ0 : 0 ≤ δ := mul_nonneg hCg hfr0
  have hd0 : 0 ≤ infDist (0 : E7) m.L := infDist_nonneg
  -- `s ≤ (1 + δ) s d` gives `d ≥ 1/(1+δ) ≥ 2/3`
  have hd : 1 / 2 ≤ infDist (0 : E7) m.L := by
    have h1 : s * 1 ≤ s * ((1 + δ) * infDist (0 : E7) m.L) := by nlinarith
    have h2 : 1 ≤ (1 + δ) * infDist (0 : E7) m.L := le_of_mul_le_mul_left h1 hs0
    nlinarith
  have hmem : (0 : E7) ∈ m.Adm Rm := by
    refine ⟨by simp; linarith, ?_⟩
    have : 1 / Rm ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hR2
    linarith
  refine ⟨hmem, ?_⟩
  unfold arrP arrPsi
  rw [if_pos hmem, sub_self]
  have hsq : sqBall (13 / 10 * m.rad 0) (0 : E7) = 0 := by unfold sqBall; simp
  have hc : arrCentre (Is (k + Sf.N₀)) p₀ fr s 0 = p₀ := by unfold arrCentre; rw [if_pos rfl]
  rw [hsq, arrS_afVec_zero, hc, abr_chartUp_zero]
  rfl

end Approx
end EinsteinSmallDiameter
