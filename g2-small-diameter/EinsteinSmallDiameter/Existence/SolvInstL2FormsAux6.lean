import EinsteinSmallDiameter.Existence.SolvInstL2FormsAux5
open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal
open Bundle TauCeti MeasureTheory Filter Set
set_option warn.classDefReducibility false
namespace EinsteinSmallDiameter
namespace Existence
namespace L2FormsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

/-- Bounds for a function continuous and positive on a compact set. -/
theorem exists_bounds_compact {X : Type*} [TopologicalSpace X] {L : Set X} (hL : IsCompact L)
    {f : X → ℝ} (hf : ContinuousOn f L) (hpos : ∀ x ∈ L, 0 < f x) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ 0 < r₂ ∧ ∀ x ∈ L, r₁ ≤ f x ∧ f x ≤ r₂ := by
  by_cases hne : L.Nonempty
  · obtain ⟨p₁, hp₁, hmin⟩ := hL.exists_isMinOn hne hf
    obtain ⟨p₂, hp₂, hmax⟩ := hL.exists_isMaxOn hne hf
    refine ⟨f p₁, f p₂, hpos _ hp₁, hpos _ hp₂, fun x hx => ⟨isMinOn_iff.1 hmin x hx, isMaxOn_iff.1 hmax x hx⟩⟩
  · exact ⟨1, 1, one_pos, one_pos, fun x hx => absurd ⟨x, hx⟩ hne⟩

/-- The localRep of a form at a chart point is its reading in the tangent trivialization. -/
theorem localRep_eq_readK (D : G2Datum) (k : ℕ) (α x : D.M)
    (hx : x ∈ (extChartAt 𝓘(ℝ, CoordinateSpace 7) α).source) (w : TauCeti.RoughForm 𝓘₇ D.M ℝ k) :
    FirstJetBundle.localRep (V := FormBundle D.toSevenManifold k) 𝓘(ℝ, CoordinateSpace 7) (FormFibre k)
      (fun x => w x : (x : D.M) → FormBundle D.toSevenManifold k x) α
      (extChartAt 𝓘(ℝ, CoordinateSpace 7) α x) = readK α w x := by
  unfold FirstJetBundle.localRep
  rw [(extChartAt 𝓘(ℝ, CoordinateSpace 7) α).left_inv hx]
  exact reading_eq D.toSevenManifold k α x (w x)

theorem kfac_pos : 0 < SolvOpsAux.kfac 7 :=
  NNReal.coe_pos.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _)

theorem alg_bounds (r₁ r₂ ρ mq Mq n₁ n₂ kf s P Sd q : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hmq : 0 < mq) (hMq : 0 < Mq)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hkf : 0 < kf) (hs : 0 ≤ s) (hP : 0 ≤ P)
    (hρ1 : r₁ ≤ ρ) (hρ2 : ρ ≤ r₂) (hq1 : mq * P ≤ q) (hq2 : q ≤ Mq * P)
    (hS1 : n₁ * P ≤ Sd) (hS2 : Sd ≤ n₂ * P) :
    (r₁ * mq / (n₂ * kf ^ 2)) * (s * (kf ^ 2 * Sd)) ≤ ρ * (s * q) ∧
      ρ * (s * q) ≤ (r₂ * Mq / (n₁ * kf ^ 2)) * (s * (kf ^ 2 * Sd)) := by
  have hkf2 : 0 < kf ^ 2 := by positivity
  have hρ0 : 0 < ρ := lt_of_lt_of_le hr₁ hρ1
  have hq0 : 0 ≤ q := le_trans (mul_nonneg hmq.le hP) hq1
  constructor
  · have e : (r₁ * mq / (n₂ * kf ^ 2)) * (s * (kf ^ 2 * Sd)) = r₁ * mq * s * Sd / n₂ := by
      field_simp
    rw [e, div_le_iff₀ hn₂]
    have h1 : r₁ * mq * s * Sd ≤ r₁ * mq * s * (n₂ * P) :=
      mul_le_mul_of_nonneg_left hS2 (by positivity)
    have h2 : r₁ * (mq * P) ≤ ρ * q := mul_le_mul hρ1 hq1 (by positivity) hρ0.le
    nlinarith [mul_le_mul_of_nonneg_left h2 hs]
  · have e : (r₂ * Mq / (n₁ * kf ^ 2)) * (s * (kf ^ 2 * Sd)) = r₂ * Mq * s * Sd / n₁ := by
      field_simp
    rw [e, le_div_iff₀ hn₁]
    have h1 : r₂ * Mq * s * (n₁ * P) ≤ r₂ * Mq * s * Sd :=
      mul_le_mul_of_nonneg_left hS1 (by positivity)
    have h2 : ρ * q ≤ r₂ * (Mq * P) := mul_le_mul hρ2 hq2 hq0 (le_trans hρ0.le hρ2)
    nlinarith [mul_le_mul_of_nonneg_left h2 hs]

/-- **Comparison in one chart** of the `g_φ`-integral of the cutoff-weighted pairing with the
chart `L²` norm (the `i`-th summand of the `H⁰` norm formula). -/
theorem chart_comparison (D : G2Datum) (k : ℕ) {m : ℕ}
    (A : SquareChartPartition (Fin m) 𝓘(ℝ, CoordinateSpace 7) (FormFibre k →L[ℝ] ℝ)
      (TestBundle D.toSevenManifold k)) {α : D.M} (i : Fin m)
    (ht : (A.chartData i).trivialization =
      trivializationAt (FormFibre k →L[ℝ] ℝ) (TestBundle D.toSevenManifold k) α)
    (hcα : ∀ x ∈ (A.chartData i).chart.source,
      (A.chartData i).chart x = extChartAt 𝓘(ℝ, CoordinateSpace 7) α x) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      c * ∫ y, SolvOpsAux.sIntegrandG (V₁ := FormBundle D.toSevenManifold k) A α i
          (fun x => w x : (x : D.M) → FormBundle D.toSevenManifold k x) y ∂volume ≤
        ∫ z, (A.cutoff i z.ofWithMetric) ^ 2 * innerKφ (D.φ z.ofWithMetric) (w z.ofWithMetric)
          (w z.ofWithMetric) ∂Models.normVol D ∧
      ∫ z, (A.cutoff i z.ofWithMetric) ^ 2 * innerKφ (D.φ z.ofWithMetric) (w z.ofWithMetric)
          (w z.ofWithMetric) ∂Models.normVol D ≤
        C * ∫ y, SolvOpsAux.sIntegrandG (V₁ := FormBundle D.toSevenManifold k) A α i
          (fun x => w x : (x : D.M) → FormBundle D.toSevenManifold k x) y ∂volume := by
  set c := (A.chartData i).chart with hc
  set K := tsupport (A.cutoff i) with hK
  have hKc : IsCompact K := A.isCompact_tsupport_cutoff i
  have hKsrc : K ⊆ c.source := A.tsupport_cutoff_subset i
  have hsub := SolvOpsAux.source_sub_of_sub_baseSet (V₁ := FormBundle D.toSevenManifold k) α c
    (ht ▸ (A.chartData i).source_subset)
  have hcext : c.source ⊆ (extChartAt 𝓘(ℝ, CoordinateSpace 7) α).source := by
    intro x hx
    rw [extChartAt_source]; exact (hsub hx).1
  have hKtri : K ⊆ (trivializationAt E7 (TangentSpace 𝓘₇ : D.M → Type) α).baseSet := by
    intro x hx
    have := (hsub (hKsrc hx)).1
    rw [TangentBundle.trivializationAt_baseSet]; exact this
  obtain ⟨mq, Mq, hmq, hMq, hqb⟩ := exists_innerKφ_bounds hKc (om := readK α D.φ)
    ((readK_continuousOn α D.smooth).mono hKtri)
    (fun x hx => isPositive_readK D.φ D.positive α x (hKtri hx)) k
  obtain ⟨n₁, n₂, hn₁, hn₂, hN⟩ := exists_dualSq_bounds (FormFibre k)
  obtain ⟨ρ, hρc, hρp, hρint⟩ := normVol_chart D α
  have hctgt : c.target ⊆ (extChartAt 𝓘₇ α).target := by
    intro y hy
    have hx := c.map_target hy
    have : y = (extChartAt 𝓘(ℝ, CoordinateSpace 7) α) (c.symm y) := by
      rw [← hcα _ hx, c.right_inv hy]
    rw [this]
    exact (extChartAt 𝓘(ℝ, CoordinateSpace 7) α).map_source (hcext hx)
  have hLext : (A.chartSupport i : Set (CoordinateSpace 7)) ⊆ (extChartAt 𝓘₇ α).target := by
    intro y hy
    exact hctgt (A.chartSupport_subset_target i hy)
  obtain ⟨r₁, r₂, hr₁, hr₂, hrb⟩ := exists_bounds_compact (A.chartSupport i).isCompact
    (hρc.mono hLext) (fun y hy => hρp y (hLext hy))
  have hkf := kfac_pos
  have hkf2 : 0 < SolvOpsAux.kfac 7 ^ 2 := by positivity
  refine ⟨r₁ * mq / (n₂ * SolvOpsAux.kfac 7 ^ 2), r₂ * Mq / (n₁ * SolvOpsAux.kfac 7 ^ 2),
    by positivity, by positivity, fun w hw => ?_⟩
  set u : (x : D.M) → FormBundle D.toSevenManifold k x := fun x => w x with hu_def
  have hu : u ∈ SolvOpsAux.SmoothSec 7 (FormFibre k) (FormBundle D.toSevenManifold k) := hw
  have hbint := SolvOpsAux.integrable_sIntegrandG (V₁ := FormBundle D.toSevenManifold k) A i ht hcα hu
  have hq : Continuous (fun x : D.M => innerKφ (D.φ x) (w x) (w x)) :=
    continuous_innerKφ_section D.φ D.smooth D.positive hw hw
  set hfun : D.M → ℝ := fun x => (A.cutoff i x) ^ 2 * innerKφ (D.φ x) (w x) (w x) with hfun_def
  have hfc : Continuous hfun := (((A.cutoff i).contMDiff.continuous).pow 2).mul hq
  have hf0 : ∀ z ∉ (extChartAt 𝓘₇ α).source, hfun z = 0 := by
    intro z hz
    have : z ∉ K := fun h => hz (by rw [extChartAt_source]; exact (hsub (hKsrc h)).1)
    simp [hfun_def, image_eq_zero_of_notMem_tsupport this]
  have hQ := hρint hfun hfc.continuousOn hf0
  have hQ' : (∫ z, (A.cutoff i z.ofWithMetric) ^ 2 * innerKφ (D.φ z.ofWithMetric)
      (w z.ofWithMetric) (w z.ofWithMetric) ∂Models.normVol D) =
      ∫ y in (extChartAt 𝓘₇ α).target, ρ y * hfun ((extChartAt 𝓘₇ α).symm y) ∂volume := hQ
  rw [hQ']
  have hbT : ∀ y ∉ (extChartAt 𝓘₇ α).target,
      SolvOpsAux.sIntegrandG (V₁ := FormBundle D.toSevenManifold k) A α i u y = 0 := fun y hy =>
    SolvOpsAux.sIntegrandG_of_notMem A α i u (fun h => hy (hctgt h))
  have haC : ContinuousOn (fun y => ρ y * hfun ((extChartAt 𝓘₇ α).symm y))
      (extChartAt 𝓘₇ α).target :=
    hρc.mul (hfc.comp_continuousOn (continuousOn_extChartAt_symm α))
  have hpt : ∀ y ∈ (extChartAt 𝓘₇ α).target,
      (r₁ * mq / (n₂ * SolvOpsAux.kfac 7 ^ 2)) *
        SolvOpsAux.sIntegrandG (V₁ := FormBundle D.toSevenManifold k) A α i u y ≤
          ρ y * hfun ((extChartAt 𝓘₇ α).symm y) ∧
      ρ y * hfun ((extChartAt 𝓘₇ α).symm y) ≤ (r₂ * Mq / (n₁ * SolvOpsAux.kfac 7 ^ 2)) *
        SolvOpsAux.sIntegrandG (V₁ := FormBundle D.toSevenManifold k) A α i u y := by
    intro y hy
    set x := (extChartAt 𝓘₇ α).symm y with hx
    have hyx : (extChartAt 𝓘₇ α) x = y := (extChartAt 𝓘₇ α).right_inv hy
    by_cases hxK : x ∈ K
    · have hxc : x ∈ c.source := hKsrc hxK
      have hyc : c x = y := by rw [hcα x hxc]; exact hyx
      have hyt : y ∈ c.target := hyc ▸ c.map_source hxc
      have hcs : c.symm y = x := by rw [← hyc]; exact c.left_inv hxc
      have hyL : y ∈ (A.chartSupport i : Set (CoordinateSpace 7)) := by
        rw [A.coe_chartSupport]; exact ⟨x, hxK, hyc⟩
      have hb : SolvOpsAux.sIntegrandG (V₁ := FormBundle D.toSevenManifold k) A α i u y =
          (A.cutoff i x) ^ 2 * (SolvOpsAux.kfac 7 ^ 2 *
            SolvOpsAux.dualSq (FormFibre k) (readK α w x)) := by
        have e2 : FirstJetBundle.localRep (V := FormBundle D.toSevenManifold k)
            𝓘(ℝ, CoordinateSpace 7) (FormFibre k) u α y = readK α w x :=
          (congrArg (FirstJetBundle.localRep (V := FormBundle D.toSevenManifold k)
            𝓘(ℝ, CoordinateSpace 7) (FormFibre k) u α) hyx.symm).trans
            (localRep_eq_readK D k α x (hcext hxc) w)
        rw [SolvOpsAux.sIntegrandG_of_mem A α i u hyt, hcs]
        exact congrArg (fun r => (A.cutoff i x) ^ 2 * (SolvOpsAux.kfac 7 ^ 2 *
          SolvOpsAux.dualSq (FormFibre k) r)) e2
      have ha : hfun x = (A.cutoff i x) ^ 2 * innerKφ (readK α D.φ x) (readK α w x) (readK α w x) := by
        simp only [hfun_def]
        rw [innerKφ_readK D.φ D.positive α x (hKtri hxK) w w]
      rw [hb, ha]
      obtain ⟨hρ1, hρ2⟩ := hrb y hyL
      obtain ⟨hq1, hq2⟩ := hqb x hxK (readK α w x)
      obtain ⟨hS1, hS2⟩ := hN (readK α w x)
      exact alg_bounds r₁ r₂ (ρ y) mq Mq n₁ n₂ (SolvOpsAux.kfac 7) _ _ _ _ hr₁ hr₂ hmq hMq hn₁ hn₂ hkf
        (sq_nonneg _) (sq_nonneg _) hρ1 hρ2 hq1 hq2 hS1 hS2
    · have h0 : A.cutoff i x = 0 := image_eq_zero_of_notMem_tsupport hxK
      have hb : SolvOpsAux.sIntegrandG (V₁ := FormBundle D.toSevenManifold k) A α i u y = 0 := by
        by_cases hyt : y ∈ c.target
        · have hxc : c.symm y ∈ c.source := c.map_target hyt
          have : c.symm y = x := by
            have h1 : (extChartAt 𝓘₇ α) (c.symm y) = y :=
              (hcα _ hxc).symm.trans (c.right_inv hyt)
            have h2 := (extChartAt 𝓘₇ α).left_inv (hcext hxc)
            rw [h1] at h2
            exact h2.symm
          rw [SolvOpsAux.sIntegrandG_of_mem A α i u hyt, this, h0]; simp
        · exact SolvOpsAux.sIntegrandG_of_notMem A α i u hyt
      have ha : hfun x = 0 := by simp [hfun_def, h0]
      rw [hb, ha]; simp
  have hcmp := integral_compare (μ := volume) (isOpen_extChartAt_target α).measurableSet
    (a := fun y => ρ y * hfun ((extChartAt 𝓘₇ α).symm y))
    (b := SolvOpsAux.sIntegrandG (V₁ := FormBundle D.toSevenManifold k) A α i u)
    (c₁ := r₁ * mq / (n₂ * SolvOpsAux.kfac 7 ^ 2)) (c₂ := r₂ * Mq / (n₁ * SolvOpsAux.kfac 7 ^ 2))
    (by positivity) (SolvOpsAux.sIntegrandG_nonneg A α i u) hbint hbT haC hpt
  exact hcmp

end L2FormsAux
end Existence
end EinsteinSmallDiameter
