import EinsteinSmallDiameter.Approx.AtlasModelsArrFarAux5
import EinsteinSmallDiameter.Approx.ShellBoundsDiamAux

/-!
# `arrN_far_metric`: positivity and metric of the array reading at far points
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 3

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models Curv RminLip BulkTorsion ChartNorm

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

set_option maxHeartbeats 1600000 in
/-- **The far reading at a point (value only):** `‖s⁻³Ψ_v^*φ_app(p) − φ₀‖ ≤ 36Kφ hiErr` if `rmin(arrUp v p) ≥ 2r_c`. -/
theorem n7_far_value (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Kf : ℝ), 0 ≤ Kf ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v),
        2 * Scales.rc (Is (k + Sf.N₀)).P ≤
          rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D
            (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v p)) →
        ‖(hiS hI Sf k p₀)⁻¹ ^ 3 • chartReading ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v)
            (Sf.datum hI k).φ p - stdPhi‖ ≤ Kf * hiErr Sf k := by
  obtain ⟨Na, Cg1, hCg1, hrmn⟩ := arrG_rmin hI C K Kt Cp
  obtain ⟨Nb, Cg2, hCg2, hch⟩ := arrG_chart hI C K Kt Cp
  obtain ⟨Kφ, K₂, N₀, hKφ, hK₂, hphi⟩ := arrF_phiAdd_jets3 hI hF
  obtain ⟨Nn, hnum⟩ := hiC_num hI K₂ hK₂
  obtain ⟨Nx, hNx⟩ := whn_hiRX_ge hI (4 * (Cg1 + Cg2) + 1)
  refine ⟨max (max (max Na Nb) (max Nn Nx)) ⌈N₀⌉₊, 36 * Kφ, by positivity, ?_⟩
  intro Sf hT k p₀ fr Rm hA v hv p hp hfar
  have hTa : TailHyp C K Kt Cp Na Sf := arrF_tail_mono hT (by omega)
  have hTb : TailHyp C K Kt Cp Nb Sf := arrF_tail_mono hT (by omega)
  have hNN : max (max (max Na Nb) (max Nn Nx)) ⌈N₀⌉₊ ≤ Sf.N₀ := hT.2.2.2
  have hNn : Nn ≤ Sf.N₀ := by omega
  have hNx' : Nx ≤ Sf.N₀ := by omega
  have hNreal : N₀ ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil N₀
    have h2 : (⌈N₀⌉₊ : ℝ) ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
      exact_mod_cast (show ⌈N₀⌉₊ ≤ k + Sf.N₀ by omega)
    linarith
  have hX := hNx Sf hNx' k
  obtain ⟨hδ1, -⟩ := arrF_tail Sf k hCg1 (by linarith)
  obtain ⟨-, hδ2⟩ := arrF_tail Sf k hCg2 (by linarith)
  have hs0 := whn_s_pos hI Sf k p₀
  have hsLb := whn_s_le_Lb hI Sf k p₀
  have hRm2 : 2 ≤ Rm := hA.2.1
  have hRmX : Rm ≤ hiRX Sf k := hA.2.2.1
  have hRm0 : 0 < Rm := by linarith
  have hLT := (Is (k + Sf.N₀)).P.LT_pos
  set m := arrM hI Sf k p₀ fr with hm
  set s := hiS hI Sf k p₀ with hsdef
  have hrad := arrS_rad_pos m hRm0 hv
  have hrad1 : m.rad v ≤ 1 := min_le_left _ _
  have hradd : m.rad v ≤ infDist v m.L / 2 := min_le_right _ _
  have hdv : 1 / Rm ≤ infDist v m.L := hv.2
  have hvn : ‖v‖ ≤ Rm := hv.1
  obtain ⟨-, hallc⟩ := hch Sf hTb k p₀ fr Rm hA
  obtain ⟨hproj, hu⟩ := hallc v hv
  obtain ⟨-, hwin⟩ := hrmn Sf hTa k p₀ fr Rm hA
  set c := arrCentre (Is (k + Sf.N₀)) p₀ fr s v with hcdef
  set Φ0 := bulkChartUp (Is (k + Sf.N₀)) c s with hΦ0def
  -- surjectivity of `afVec`
  have hsurj : ∀ y : E7, ∃ u, afVec fr.F u = y ∧ ‖u‖ = ‖y‖ := fun y =>
    ⟨(arrF_afEq fr.F).symm y, by rw [← arrF_afEq_apply]; simp, by simp⟩
  have hu37 : ∀ u : E7, ‖u‖ ≤ m.rad v → ‖u‖ ≤ 37 / 20 * m.rad v := fun u hu' => by linarith
  have hdom : ∀ y ∈ ball (0 : E7) (m.rad v), ∀ τ ∈ Icc (0 : ℝ) 1,
      (τ, c) ∈ TauCeti.flowDomain (hVec (Is (k + Sf.N₀)) (s • v16 y)) := by
    intro y hy τ hτ
    obtain ⟨u, hu1, hu2⟩ := hsurj y
    have := ((hu u (hu37 u (by rw [hu2]; exact (mem_ball_zero_iff.1 hy).le))).1 τ hτ)
    rwa [hu1] at this
  have hG : ∀ y ∈ ball (0 : E7) (m.rad v), toE6 (bulkProj (Is (k + Sf.N₀)).D (Φ0 y)) =
      abxBase (Is (k + Sf.N₀)).P s (toE6 (bulkProj (Is (k + Sf.N₀)).D c)) y := fun y hy =>
    abx_chartUp_base (Is (k + Sf.N₀)) c s y (hdom y hy 1 ⟨zero_le_one, le_rfl⟩)
  have hΦM : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Φ0 (ball 0 (m.rad v)) := by
    intro y hy
    have := abx_chart_smoothAt (Is (k + Sf.N₀)) c s (w := fun x => x) contDiff_id (v₀ := y)
      (hdom y hy 1 ⟨zero_le_one, le_rfl⟩)
    exact this.contMDiffWithinAt
  have hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ (arrUp (Is (k + Sf.N₀)) p₀ fr s m v) := by
    intro q
    have hw : ContDiff ℝ ∞ (fun x : E7 => afVec fr.F (sqBall (13 / 10 * m.rad v) (x - v))) :=
      (arrS_afVec_contDiff fr.F).comp ((acpt_sqBall_contDiff _).comp (contDiff_id.sub contDiff_const))
    have hu' : ‖sqBall (13 / 10 * m.rad v) (q - v)‖ ≤ 37 / 20 * m.rad v :=
      (arrG_sqBall_norm (by positivity) _).trans (by linarith)
    have hd := (hu _ hu').1 1 ⟨zero_le_one, le_rfl⟩
    exact abx_chart_smoothAt (Is (k + Sf.N₀)) c s hw hd
  -- the far point `p` and the whole ball
  have hrc : Scales.rc (Is (k + Sf.N₀)).P = (Is (k + Sf.N₀)).P.LT / 8 := rfl
  have hsqr : ∀ x : E7, ‖x‖ < m.rad v → sqBall (13 / 10 * m.rad v) x = x := fun x hx =>
    acpt_sqBall_eq (by positivity) (by linarith)
  have hpm : ‖p - v‖ < m.rad v := by rw [← dist_eq_norm]; exact mem_ball.1 hp
  have hfp : (Is (k + Sf.N₀)).P.LT / 4 ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (bulkProj (Is (k + Sf.N₀)).D (Φ0 (afVec fr.F (p - v)))) := by
    have h := hfar
    have e : arrUp (Is (k + Sf.N₀)) p₀ fr s m v p = Φ0 (afVec fr.F (p - v)) := by
      show Φ0 (afVec fr.F (sqBall (13 / 10 * m.rad v) (p - v))) = _
      rw [hsqr _ hpm]
    rw [e, hrc] at h
    linarith
  -- window, rmin of arrPt
  have hδ0 : 0 ≤ Cg1 * famRatio Sf k ^ (1 / 2 : ℝ) := by
    have : 0 ≤ famRatio Sf k := div_nonneg hLT.le (Real.sqrt_nonneg _)
    positivity
  have hallfar : ∀ u : E7, ‖u‖ < m.rad v →
      (Is (k + Sf.N₀)).P.LT / 64 ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (Φ0 (afVec fr.F u))) ∧
      s / (4 * Rm) ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (Φ0 (afVec fr.F u))) := by
    intro u hun
    have hfr0 : 0 ≤ famRatio Sf k := div_nonneg hLT.le (Real.sqrt_nonneg _)
    obtain ⟨e, he, hb⟩ := (hu u (hu37 u hun.le)).2.2
    obtain ⟨ep, hep, hpb⟩ := (hu (p - v) (hu37 _ hpm.le)).2.2
    have he' : ‖e‖ ≤ 1 / 4 * ‖u‖ := he.trans (by
      have := mul_le_mul_of_nonneg_right hδ2 (norm_nonneg u); linarith)
    have hep' : ‖ep‖ ≤ 1 / 4 * ‖p - v‖ := hep.trans (by
      have := mul_le_mul_of_nonneg_right hδ2 (norm_nonneg (p - v)); linarith)
    have hwu : ‖v + u + e‖ ≤ Rm + 3 := by
      calc ‖v + u + e‖ ≤ ‖v‖ + ‖u‖ + ‖e‖ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ Rm + 3 := by linarith
    have hwp : ‖v + (p - v) + ep‖ ≤ Rm + 3 := by
      calc ‖v + (p - v) + ep‖ ≤ ‖v‖ + ‖p - v‖ + ‖ep‖ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ Rm + 3 := by linarith
    obtain ⟨h1, -⟩ := hwin _ hwu
    obtain ⟨-, h2⟩ := hwin _ hwp
    -- distances
    have hd1 : infDist v m.L ≤ infDist (v + u + e) m.L + ‖u + e‖ := by
      have := Metric.infDist_le_infDist_add_dist (x := v) (y := v + u + e) (s := m.L)
      rw [dist_eq_norm] at this
      have e2 : v - (v + u + e) = -(u + e) := by abel
      rw [e2, norm_neg] at this
      exact this
    have hd2 : infDist (v + (p - v) + ep) m.L ≤ infDist v m.L + ‖(p - v) + ep‖ := by
      have := Metric.infDist_le_infDist_add_dist (x := v + (p - v) + ep) (y := v) (s := m.L)
      rw [dist_eq_norm] at this
      have e2 : v + (p - v) + ep - v = (p - v) + ep := by abel
      rw [e2] at this
      exact this
    have hn1 : ‖u + e‖ ≤ 5 / 4 * ‖u‖ := (norm_add_le _ _).trans (by linarith)
    have hn2 : ‖(p - v) + ep‖ ≤ 5 / 4 * ‖p - v‖ := (norm_add_le _ _).trans (by linarith)
    have hdv0 : 0 ≤ infDist v m.L := infDist_nonneg
    have hw' : 3 / 8 * infDist v m.L ≤ infDist (v + u + e) m.L := by nlinarith
    have hw : infDist (v + (p - v) + ep) m.L ≤ 13 / 8 * infDist v m.L := by nlinarith
    have hnum' := arrF_num (s := s) (LT := (Is (k + Sf.N₀)).P.LT) (Rm := Rm) (dv := infDist v m.L)
      (dw := infDist (v + (p - v) + ep) m.L) (dw' := infDist (v + u + e) m.L)
      (rm := rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (arrPt (Is (k + Sf.N₀)).P fr s (v + (p - v) + ep)))
      (rm' := rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (arrPt (Is (k + Sf.N₀)).P fr s (v + u + e)))
      (δ := Cg1 * famRatio Sf k ^ (1 / 2 : ℝ)) hs0 hLT hRm0 hdv hδ0 hδ1 hw' hw infDist_nonneg h1 h2
      (by rw [← hpb]; exact hfp)
    rw [hb]
    exact hnum'
  -- the hypotheses of `arrF_phiAdd_jets3`
  have hR1 : 1 ≤ 2 * Rm := by linarith
  have hRX : 2 * Rm ≤ 2 * hiRX Sf k := by linarith
  obtain ⟨hmρ, hB, hK2⟩ := hnum Sf hNn k s (2 * Rm) hs0 hsLb hR1 hRX
  have hbase : ∀ y ∈ ball (0 : E7) (m.rad v), toE6.symm (abxBase (Is (k + Sf.N₀)).P s
      (toE6 (bulkProj (Is (k + Sf.N₀)).D c)) y) = bulkProj (Is (k + Sf.N₀)).D (Φ0 y) := fun y hy => by
    rw [← hG y hy, Equiv.symm_apply_apply]
  have hall' : ∀ y ∈ ball (0 : E7) (m.rad v),
      (Is (k + Sf.N₀)).P.LT / 64 ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (Φ0 y)) ∧
      s / (4 * Rm) ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (Φ0 y)) := by
    intro y hy
    obtain ⟨u, hu1, hu2⟩ := hsurj y
    have := hallfar u (by rw [hu2]; exact mem_ball_zero_iff.1 hy)
    rwa [hu1] at this
  obtain ⟨hcd, hjets⟩ := hphi (k + Sf.N₀) hNreal s hs0 hmρ (2 * Rm) hR1 c hrad hrad1 hΦM hdom hG
    (fun q hq => by rw [hbase q hq]; exact (hall' q hq).1)
    (fun q hq => by
      rw [hbase q hq]
      have e : s / (2 * (2 * Rm)) = s / (4 * Rm) := by ring
      rw [e]
      refine le_min (hall' q hq).2 ?_
      have : s / (4 * Rm) ≤ s := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      exact this.trans hsLb) hK2
  -- the reading at `p`
  have hr := arrF_read_phi hI Sf k p₀ fr Rm v hv hΦ hΦM hrad p hp hfar
  have hval : (hiS hI Sf k p₀)⁻¹ ^ 3 • chartReading ((arrP hI Sf k p₀ fr m Rm) v) (Sf.datum hI k).φ p - stdPhi =
      (arrF_pullL (arrAfL fr.F) : Alt 3 →L[ℝ] Alt 3)
        ((fun y => s⁻¹ ^ 3 • chartReading Φ0 (phiAdd (Is (k + Sf.N₀))) y - stdPhi) (arrF_afEq fr.F (p - v))) := by
    rw [hr]
    show _ = (arrF_pullL (arrAfL fr.F) : Alt 3 →L[ℝ] Alt 3)
      (s⁻¹ ^ 3 • chartReading Φ0 (phiAdd (Is (k + Sf.N₀))) (afVec fr.F (p - v)) - stdPhi)
    rw [map_sub, map_smul, arrF_pullL_apply, arrF_pullL_apply, arrF_pull_phi]
  rw [hval]
  have hpm' : arrF_afEq fr.F (p - v) ∈ ball (0 : E7) (m.rad v) := by
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]; exact hpm
  have h0 := hjets _ hpm' 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero] at h0
  have hL := arrF_pullL_norm_le (k := 3) _ (arrF_afL_norm_le fr.F)
  refine le_trans ?_ (h0.trans ?_)
  · calc _ ≤ ‖(arrF_pullL (arrAfL fr.F) : Alt 3 →L[ℝ] Alt 3)‖ * ‖(fun y => s⁻¹ ^ 3 • chartReading Φ0
          (phiAdd (Is (k + Sf.N₀))) y - stdPhi) (arrF_afEq fr.F (p - v))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * _ := by gcongr
      _ = _ := one_mul _
  · calc Kφ * ((2 * Rm) ^ 3 * (Scales.mt (Is (k + Sf.N₀)).P * s + Scales.ε (Is (k + Sf.N₀)).P *
        Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) * (2 * Rm))) ≤ Kφ * (36 * hiErr Sf k) :=
      mul_le_mul_of_nonneg_left hB hKφ
    _ = 36 * Kφ * hiErr Sf k := by ring


/-- Positivity and the metric lower bound for `φ₀ + η`, `‖η‖` small. -/
theorem n7_pert : ∃ δ : ℝ, 0 < δ ∧ ∀ η : Alt 3, ‖η‖ ≤ δ →
    IsPositive (stdPhi + η) ∧ ∀ v : E7, (1 / 2) * ‖v‖ ^ 2 ≤ ‖frame (stdPhi + η) v‖ ^ 2 := by
  obtain ⟨δ, hδ, hg0⟩ := ShellBoundsDiamAux.exists_formInner_add_two_sided
  have hg : ∀ w η : Alt 3, IsPositive w → formNorm w η ≤ δ → IsPositive (w + η) ∧ ∀ v : E7,
      (1 / 2) * Assembly.formInner w v v ≤ Assembly.formInner (w + η) v v :=
    fun w η hw hη => ⟨(hg0 w η hw hη).1, fun v => ((hg0 w η hw hη).2 v).1⟩
  refine ⟨δ, hδ, fun η hη => ?_⟩
  have hnorm : formNorm stdPhi η ≤ δ := by
    have h1 := formNorm_eq (k := 3) (ContinuousLinearEquiv.refl ℝ E7) η
    have h2 : pullAlt (((ContinuousLinearEquiv.refl ℝ E7 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) stdPhi = stdPhi :=
      pullAlt_id stdPhi
    rw [h2] at h1
    rw [h1]
    have h3 : pullAlt ((((ContinuousLinearEquiv.refl ℝ E7).symm : E7 ≃L[ℝ] E7)) : E7 →L[ℝ] E7) η = η :=
      pullAlt_id η
    rw [h3]; exact hη
  obtain ⟨hp, hle⟩ := hg stdPhi η Assembly.isPositive_stdPhi hnorm
  refine ⟨hp, fun v => ?_⟩
  have h0 := Assembly.formInner_frame (ContinuousLinearEquiv.refl ℝ E7) v v
  have h2 : pullAlt (((ContinuousLinearEquiv.refl ℝ E7 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) stdPhi = stdPhi :=
    pullAlt_id stdPhi
  rw [h2] at h0
  simp only [ContinuousLinearEquiv.refl_apply, real_inner_self_eq_norm_sq] at h0
  have h1 := hle v
  rw [h0, Assembly.formInner_apply, real_inner_self_eq_norm_sq] at h1
  exact h1

/-- **`arrN_far_metric`** (statement of the lemma). -/
theorem n7_far_metric (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cm : ℝ), 1 ≤ Cm ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v),
        2 * Scales.rc (Is (k + Sf.N₀)).P ≤
          rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D
            (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v p)) →
        IsPositive ((hiS hI Sf k p₀)⁻¹ ^ 3 •
            chartReading ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) (Sf.datum hI k).φ p) ∧
          ∀ w : E7, Cm⁻¹ * ‖w‖ ^ 2 ≤ ‖frame ((hiS hI Sf k p₀)⁻¹ ^ 3 •
            chartReading ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) (Sf.datum hI k).φ p) w‖ ^ 2 := by
  obtain ⟨N₁, Kf, hKf, hfar⟩ := n7_far_value hI hF Yc hY C K Kt Cp
  obtain ⟨δ, hδ, hpert⟩ := n7_pert
  obtain ⟨N₂, hN2⟩ := whn_hiRX_ge hI ((36 * Kf + 1) / δ + 1)
  refine ⟨max N₁ N₂, 2, by norm_num, fun Sf hT k p₀ fr Rm hA v hv p hp hf => ?_⟩
  have hTN : TailHyp C K Kt Cp N₁ Sf := arrF_tail_mono hT (le_max_left _ _)
  have hN2' : N₂ ≤ Sf.N₀ := (le_max_right _ _).trans hT.2.2.2
  have hX := hN2 Sf hN2' k
  have hval := hfar Sf hTN k p₀ fr Rm hA v hv p hp hf
  have hX1 : 1 ≤ hiRX Sf k := by
    have : 0 ≤ (36 * Kf + 1) / δ := by positivity
    linarith
  have hinv : (hiRX Sf k)⁻¹ ≤ δ / (36 * Kf + 1) := by
    have h1 : (36 * Kf + 1) / δ ≤ hiRX Sf k := by linarith
    rw [inv_le_comm₀ (by linarith) (by positivity), inv_div]
    exact h1
  have he : hiErr Sf k ≤ δ / (36 * Kf + 1) := by
    rw [hiC_hiErr_eq]
    have h0 : 0 ≤ (hiRX Sf k)⁻¹ := inv_nonneg.2 (by linarith)
    have h1 : (hiRX Sf k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hX1
    calc (hiRX Sf k)⁻¹ ^ 4 ≤ (hiRX Sf k)⁻¹ ^ 1 := pow_le_pow_of_le_one h0 h1 (by norm_num)
      _ = (hiRX Sf k)⁻¹ := pow_one _
      _ ≤ _ := hinv
  have hsmall : ‖(hiS hI Sf k p₀)⁻¹ ^ 3 • chartReading ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v)
      (Sf.datum hI k).φ p - stdPhi‖ ≤ δ := by
    refine hval.trans ?_
    calc Kf * hiErr Sf k ≤ Kf * (δ / (36 * Kf + 1)) := by gcongr
      _ ≤ δ := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
  obtain ⟨hp', hm⟩ := hpert _ hsmall
  rw [add_sub_cancel] at hp' hm
  exact ⟨hp', fun w => by have := hm w; rw [inv_eq_one_div]; exact this⟩

end Approx
end EinsteinSmallDiameter
