import EinsteinSmallDiameter.Approx.AtlasBulkRawAux1
import EinsteinSmallDiameter.Approx.AtlasEndRawAux16
import EinsteinSmallDiameter.Approx.ShellBoundsAux2
import EinsteinSmallDiameter.Approx.ShellBoundsDefs4
import EinsteinSmallDiameter.Approx.BulkTorsionEarlyAux

/-!
# Bulk raw chart, auxiliary 2: from the reading of `φ_add` to the reading of `φ_app`

**The interface to the cover clause.** `AbrAddRead I c₀ A₀ ρ0 Φ` is the shape in which the `φ_add` reading bounds must be
supplied for the globally smooth chart `Φ = abrPhi2 I c₀ (bulkCentre B q) (q 7)` and `ρ0 = q 7`: on `B(0, 2c₀)` the `C³` norm of
`ρ0⁻³ Φ^*φ_add` is `≤ A₀`, its metric is `≥ A₀⁻¹ eucl`, it is positive, and `φ_add` is positive at the chart points.

`abr_assemble` (bulk analogue of `AtlasEndRawAux16.appRaw_generic`): from `AbrAddRead`, the band data `TubeBounds4`
(`φ_app = φ_add − dG − E` on `{r_min ≥ r_c}`, `BulkChartSmall` for `dG` and `E`, pointwise clause) and `err` small
(`Cp·err ≤ δ`, `|err| ≤ 1`), the scaled reading of `bulkMap^*φ_app` is `C³` on `B(0,2c₀)`, bounded by `A₀ + M(c₀, A₀, Kt)`,
positive, with metric `≥ (2A₀)⁻¹`, and `Φ` is a local diffeomorphism there. The smallness thresholds do not involve `c₀` or `A₀`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Existence.AtlasPartsAux Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **The `φ_add` reading bounds the raw assembly needs (interface to the cover clause).** -/
def AbrAddRead (I : ConstructionInput) (c₀ A₀ ρ0 : ℝ) (Φ : E7 → BulkCover I.D) : Prop :=
  holderENormOn 3 0 (ball 0 (2 * c₀)) (fun p => ρ0⁻¹ ^ 3 • chartReading Φ (phiAdd I) p) ≤ ENNReal.ofReal A₀ ∧
  (∀ p ∈ ball (0 : E7) (2 * c₀), ∀ v : E7,
    A₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ρ0⁻¹ ^ 3 • chartReading Φ (phiAdd I) p) v‖ ^ 2) ∧
  (∀ p ∈ ball (0 : E7) (2 * c₀), IsPositive (ρ0⁻¹ ^ 3 • chartReading Φ (phiAdd I) p)) ∧
  (∀ p ∈ ball (0 : E7) (2 * c₀), IsPositive (atPoint (k := 3) (phiAdd I) (Φ p)))

/-- Dilation back from the unit ball to the ball of radius `2c₀`. -/
theorem abr_dil_back {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {c₀ Y c : ℝ} (hc0 : 0 < c₀)
    (hc1 : c₀ ≤ 1 / 2) (hc : 0 < c) (F : E7 → W) (hY : 0 ≤ Y)
    (hF : holderENormOn 3 0 (ball 0 1) F ≤ ENNReal.ofReal Y) :
    holderENormOn 3 0 (ball 0 (2 * c₀)) (fun w => c • F ((2 * c₀)⁻¹ • w)) ≤
      ENNReal.ofReal (c * ((2 * c₀)⁻¹ ^ 3 * Y)) := by
  have hc2 : 0 < 2 * c₀ := by positivity
  set lam : ℝ := (2 * c₀)⁻¹ with hlam
  have hlam0 : 0 < lam := inv_pos.2 hc2
  have hlam1 : 1 ≤ lam := by
    rw [hlam, one_le_inv₀ hc2]; linarith
  have e1 : lam * (2 * c₀) = 1 := by rw [hlam]; exact inv_mul_cancel₀ hc2.ne'
  have h1 := holderENormOn_comp_smul 3 0 (lam := lam) (c := 2 * c₀) hlam0 F
  rw [e1] at h1
  have hmax : max 1 (lam ^ (((3 : ℕ) : ℝ) + ((0 : ℝ≥0) : ℝ))) = lam ^ 3 := by
    have : lam ^ (((3 : ℕ) : ℝ) + ((0 : ℝ≥0) : ℝ)) = lam ^ 3 := by
      simp [Real.rpow_natCast]
    rw [this]
    exact max_eq_right (one_le_pow₀ hlam1)
  rw [hmax] at h1
  have hs := apa_holder_smul 3 0 (ball (0 : E7) (2 * c₀)) (fun w => F (lam • w)) hc
  refine hs.trans ?_
  calc ENNReal.ofReal c * holderENormOn 3 0 (ball 0 (2 * c₀)) (fun w => F (lam • w))
      ≤ ENNReal.ofReal c * (ENNReal.ofReal (lam ^ 3) * ENNReal.ofReal Y) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = ENNReal.ofReal (c * (lam ^ 3 * Y)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc.le]


/-- Splitting of the Hölder norm: `R = A − (G + E)` on an open set. -/
theorem abr_combine {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {s : Set E7} (hs : IsOpen s)
    {Ra Ro Rg Re : E7 → W} (hRo : ContDiffOn ℝ 3 Ro s) (hRg : ContDiffOn ℝ 3 Rg s) (hRe : ContDiffOn ℝ 3 Re s)
    (hrel : ∀ p ∈ s, Ra p = Ro p + (-(Rg p + Re p))) :
    holderENormOn 3 0 s Ra ≤ holderENormOn 3 0 s Ro + (holderENormOn 3 0 s Rg + holderENormOn 3 0 s Re) := by
  have hD : ContDiffOn ℝ 3 (fun p => Rg p + Re p) s := hRg.add hRe
  have e1 : holderENormOn 3 0 s Ra = holderENormOn 3 0 s (fun p => Ro p + (-(Rg p + Re p))) :=
    apa_holder_congr 3 0 hs hrel
  rw [e1]
  refine (ShellBoundsAux.sba_holder_add 0 hs hRo hD.neg).trans ?_
  rw [Existence.AtlasPartsAux7.apa7_holder_neg 3 0 s (fun p => Rg p + Re p)]
  exact add_le_add le_rfl (ShellBoundsAux.sba_holder_add 0 hs hRg hRe)

set_option maxHeartbeats 800000 in
/-- **Assembly (bulk analogue of `appRaw_generic`).** See the file header. `Cp * err ≤ δ` with `δ` the constant of `hg`
(`ShellBoundsDiamAux.exists_formInner_add_two_sided`), `|err| ≤ 1`, `|τ₀| r_c ≤ 1` (`sba_tau_rc`). -/
theorem abr_assemble (I : ConstructionInput) {K : ℝ → ℝ} (S : ApproxSolution I (l4Inputs I) K)
    (hadd : TauCeti.IsSmoothForm 𝓘₇ ∞ (phiAdd I)) {Kt : ℝ → ℝ} {Cp δ : ℝ}
    (hT : TubeBounds4 S Kt Cp)
    (hg : ∀ w η : Alt 3, IsPositive w → formNorm w η ≤ δ → IsPositive (w + η) ∧ ∀ v : E7,
        (1 / 2) * formInner w v v ≤ formInner (w + η) v v)
    (hδ : Cp * S.err ≤ δ) (herr : |S.err| ≤ 1) (hτ : |Scales.τ₀ I.P| * Scales.rc I.P ≤ 1)
    {c₀ A₀ ρ0 : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1 / 2) (hρ0 : 0 < ρ0)
    (Φ : E7 → BulkCover I.D) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ)
    (hreg : ∀ p ∈ ball (0 : E7) (2 * c₀), Scales.rc I.P ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (Φ p)) ∧
      ρ0 / 2 ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (Φ p)))
    (hA : AbrAddRead I c₀ A₀ ρ0 Φ) :
    ContDiffOn ℝ 3 (fun p => ρ0⁻¹ ^ 3 • chartReading Φ (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) S.φ) p)
      (ball 0 (2 * c₀)) ∧
    holderENormOn 3 0 (ball 0 (2 * c₀))
      (fun p => ρ0⁻¹ ^ 3 • chartReading Φ (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) S.φ) p) ≤
      ENNReal.ofReal (A₀ + 2 * ((2 * (2 * c₀))⁻¹ ^ 3 * ((2 * c₀)⁻¹ ^ 3 *
        |Kt (max ((2 * (2 * c₀)) ^ 3 * A₀) (A₀ / (2 * (2 * c₀)) ^ 2))|))) ∧
    (∀ p ∈ ball (0 : E7) (2 * c₀),
      IsPositive (ρ0⁻¹ ^ 3 • chartReading Φ (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) S.φ) p) ∧
      ∀ v : E7, (2 * A₀)⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (ρ0⁻¹ ^ 3 • chartReading Φ (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) S.φ) p) v‖ ^ 2) ∧
    (∀ p ∈ ball (0 : E7) (2 * c₀), (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible) := by
  obtain ⟨hHadd, hMadd, hPadd, hφpos⟩ := hA
  set ωF := TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) S.φ with hωF
  have hc2 : 0 < 2 * c₀ := by positivity
  have hc1' : 2 * c₀ < 1 := by linarith
  have hρi : ρ0⁻¹ ≠ 0 := inv_ne_zero hρ0.ne'
  obtain ⟨G, E, hG, hE, heq, hGs, hEs, hpt⟩ := hT
  have hωsm : TauCeti.IsSmoothForm 𝓘₇ ∞ ωF := S.smooth.mpullback (bulkMap_smooth I)
  -- injectivity of the chart differential
  have hinj : ∀ p ∈ ball (0 : E7) (2 * c₀), Function.Injective (mfderiv 𝓘₇ 𝓘₇ Φ p) := by
    intro p hp
    have h2 : IsPositive (pullAlt (mfderiv 𝓘₇ 𝓘₇ Φ p) (atPoint (k := 3) (phiAdd I) (Φ p))) :=
      pos_of_smul_pos hρi (hPadd p hp)
    exact ShellReduceAux5.pullAlt_pos_inj h2
  -- the dilated chart
  obtain ⟨hA₀, hF4, hH4, hmet4⟩ := ShellBoundsAux.sba_scale_add Φ hΦ (phiAdd I) hc2 hc1' hρ0 hHadd hMadd hPadd
  set c : ℝ := 2 * c₀ with hcdef
  set t : ℝ := 2 * c with htdef
  set s : ℝ := ρ0 / 2 with hsdef
  set A' : ℝ := max (t ^ 3 * A₀) (A₀ / t ^ 2) with hA'def
  have hs : 0 < s := by positivity
  have ht : 0 < t := by positivity
  have hA'pos : 0 < A' := lt_max_of_lt_left (by positivity)
  set Φ' : E7 → BulkCover I.D := fun q => Φ (c • q) with hΦ'def
  have hΦ' : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ' := hΦ.comp ((contDiff_id.const_smul c).contMDiff)
  have hm : ∀ p ∈ ball (0 : E7) 1, c • p ∈ ball (0 : E7) c := by
    intro p hp
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg hc2.le]
    nlinarith
  have hR : ∀ p ∈ ball (0 : E7) 1, Scales.rc I.P ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (Φ' p)) ∧
      s ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (Φ' p)) := fun p hp => hreg _ (hm p hp)
  have hpos' : ∀ p ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ' (phiAdd I) p) := by
    intro p hp
    have hform := hF4 p
    rw [hform]
    exact csAux_isPositive_smul (hPadd _ (hm p hp)) ht.ne'
  have hG1 := hGs Φ' s A' hs hΦ' hR hH4 hmet4 hpos'
  have hE1 := hEs Φ' s A' hs hΦ' hR hH4 hmet4 hpos'
  set Y : ℝ := |Kt A'| with hYdef
  have hY0 : 0 ≤ Y := abs_nonneg _
  have hG2 : holderENormOn 3 0 (ball 0 1) (fun p => s⁻¹ ^ 3 • chartReading Φ' (TauCeti.mextDeriv G) p) ≤
      ENNReal.ofReal Y := by
    refine hG1.trans (ENNReal.ofReal_le_ofReal ?_)
    calc Kt A' * S.err ≤ |Kt A' * S.err| := le_abs_self _
      _ = |Kt A'| * |S.err| := abs_mul _ _
      _ ≤ |Kt A'| * 1 := by gcongr
      _ = Y := mul_one _
  have hE2 : holderENormOn 3 0 (ball 0 1) (fun p => s⁻¹ ^ 3 • chartReading Φ' E p) ≤ ENNReal.ofReal Y := by
    refine hE1.trans (ENNReal.ofReal_le_ofReal ?_)
    calc Kt A' * (|Scales.τ₀ I.P| * Scales.rc I.P * S.err) ≤ |Kt A' * (|Scales.τ₀ I.P| * Scales.rc I.P * S.err)| :=
          le_abs_self _
      _ = |Kt A'| * ((|Scales.τ₀ I.P| * Scales.rc I.P) * |S.err|) := by
          have : 0 ≤ Scales.rc I.P := by
            unfold Scales.rc; have := I.P.LT_pos; positivity
          rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (abs_nonneg _) this)]
      _ ≤ |Kt A'| * (1 * 1) := by gcongr
      _ = Y := by rw [mul_one, mul_one]
  -- reading identity: dilation back
  have hrd : ∀ om : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3, ∀ p : E7,
      ρ0⁻¹ ^ 3 • chartReading Φ om p =
        t⁻¹ ^ 3 • (fun q => s⁻¹ ^ 3 • chartReading Φ' om q) ((2 * c₀)⁻¹ • p) := by
    intro om p
    have h1 := apa_reading_dil Φ hΦ om c ((2 * c₀)⁻¹ • p)
    have e : c • ((2 * c₀)⁻¹ • p) = p := by
      rw [smul_smul, hcdef, mul_inv_cancel₀ hc2.ne', one_smul]
    rw [e] at h1
    show _ = t⁻¹ ^ 3 • (s⁻¹ ^ 3 • chartReading (fun q => Φ (c • q)) om ((2 * c₀)⁻¹ • p))
    rw [h1, smul_smul, smul_smul]
    congr 1
    simp only [hsdef, htdef]
    field_simp
  -- smoothness
  have hgc : ContDiff ℝ ∞ (chartReading Φ G) := reading_cd_top Φ hΦ G hG
  have hec : ContDiff ℝ ∞ (chartReading Φ E) := reading_cd_top Φ hΦ E hE
  have hac : ContDiff ℝ ∞ (chartReading Φ (phiAdd I)) := reading_cd_top Φ hΦ _ hadd
  have hpc : ContDiff ℝ ∞ (chartReading Φ ωF) := reading_cd_top Φ hΦ _ hωsm
  have hmd : chartReading Φ (TauCeti.mextDeriv G) = fun p => extDeriv (chartReading Φ G) p :=
    funext fun p => chartReading_mextDeriv Φ (hΦ.of_le (by simp)) G (hG.of_le (by simp)) p
  have hdgc : ContDiff ℝ ∞ (chartReading Φ (TauCeti.mextDeriv G)) := by
    rw [hmd]; exact ShellBoundsAux.sba_extDeriv_cd hgc
  have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by simp
  have hRG_cd : ContDiffOn ℝ 3 (fun p => ρ0⁻¹ ^ 3 • chartReading Φ (TauCeti.mextDeriv G) p) (ball 0 c) :=
    ((hdgc.of_le h3).const_smul _).contDiffOn
  have hRE_cd : ContDiffOn ℝ 3 (fun p => ρ0⁻¹ ^ 3 • chartReading Φ E p) (ball 0 c) :=
    ((hec.of_le h3).const_smul _).contDiffOn
  have hRadd_cd : ContDiffOn ℝ 3 (fun p => ρ0⁻¹ ^ 3 • chartReading Φ (phiAdd I) p) (ball 0 c) :=
    ((hac.of_le h3).const_smul _).contDiffOn
  have hRapp_cd0 : ContDiffOn ℝ 3 (fun p => ρ0⁻¹ ^ 3 • chartReading Φ ωF p) (ball 0 c) :=
    ((hpc.of_le h3).const_smul _).contDiffOn
  have hrel : ∀ p ∈ ball (0 : E7) c, ρ0⁻¹ ^ 3 • chartReading Φ ωF p =
      ρ0⁻¹ ^ 3 • chartReading Φ (phiAdd I) p +
      (-(ρ0⁻¹ ^ 3 • chartReading Φ (TauCeti.mextDeriv G) p + ρ0⁻¹ ^ 3 • chartReading Φ E p)) := by
    intro p hp
    have h := ShellBoundsAux.sba_reading_id I G E hG Φ hΦ p (heq (Φ p) (hreg p hp).1)
    have h' := chartReading_mextDeriv Φ (hΦ.of_le (by simp)) G (hG.of_le (by simp)) p
    rw [h, h']
    simp only [smul_add]
    abel
  have hRGb : holderENormOn 3 0 (ball 0 c) (fun p => ρ0⁻¹ ^ 3 • chartReading Φ (TauCeti.mextDeriv G) p) ≤
      ENNReal.ofReal (t⁻¹ ^ 3 * ((2 * c₀)⁻¹ ^ 3 * Y)) := by
    exact (le_of_eq (apa_holder_congr 3 0 isOpen_ball (fun p _ => hrd (TauCeti.mextDeriv G) p))).trans
      (abr_dil_back (c := t⁻¹ ^ 3) hc0 hc1.le (by positivity)
        (fun q => s⁻¹ ^ 3 • chartReading Φ' (TauCeti.mextDeriv G) q) hY0 hG2)
  have hREb : holderENormOn 3 0 (ball 0 c) (fun p => ρ0⁻¹ ^ 3 • chartReading Φ E p) ≤
      ENNReal.ofReal (t⁻¹ ^ 3 * ((2 * c₀)⁻¹ ^ 3 * Y)) := by
    exact (le_of_eq (apa_holder_congr 3 0 isOpen_ball (fun p _ => hrd (E) p))).trans
      (abr_dil_back (c := t⁻¹ ^ 3) hc0 hc1.le (by positivity)
        (fun q => s⁻¹ ^ 3 • chartReading Φ' (E) q) hY0 hE2)
  have hcomb := abr_combine (isOpen_ball (x := (0 : E7)) (ε := c)) hRadd_cd hRG_cd hRE_cd hrel
  have hbound : holderENormOn 3 0 (ball 0 c) (fun p => ρ0⁻¹ ^ 3 • chartReading Φ ωF p) ≤
      ENNReal.ofReal (A₀ + 2 * (t⁻¹ ^ 3 * ((2 * c₀)⁻¹ ^ 3 * Y))) := by
    refine hcomb.trans ?_
    rw [ENNReal.ofReal_add hA₀.le (by positivity),
      show 2 * (t⁻¹ ^ 3 * ((2 * c₀)⁻¹ ^ 3 * Y)) = t⁻¹ ^ 3 * ((2 * c₀)⁻¹ ^ 3 * Y) + t⁻¹ ^ 3 * ((2 * c₀)⁻¹ ^ 3 * Y) by ring,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add hHadd (add_le_add hRGb hREb)
  refine ⟨hRapp_cd0, hbound, fun p hp => ?_, fun p hp => isInv_of_inj _ (hinj p hp)⟩
  have hinv := isInv_of_inj _ (hinj p hp)
  have hq := hreg p hp
  have hposw := hφpos p hp
  set η : Alt 3 := atPoint (k := 3) (TauCeti.mextDeriv G) (Φ p) + atPoint (k := 3) E (Φ p) with hη
  have hform : atPoint (k := 3) ωF (Φ p) = atPoint (k := 3) (phiAdd I) (Φ p) + ((-1 : ℝ) • η) := by
    have := heq (Φ p) hq.1
    have h1 : (-1 : ℝ) • η = -η := neg_one_smul ℝ η
    rw [h1, this, hη, sub_sub, sub_eq_add_neg]
  have hnorm : formNorm (atPoint (k := 3) (phiAdd I) (Φ p)) ((-1 : ℝ) • η) ≤ δ := by
    have h1 := hpt (Φ p) hq.1
    rw [BulkTorsion.formNorm_smul_right_aux, abs_neg, abs_one, one_mul]
    exact h1.trans hδ
  obtain ⟨hpos2, hhalf⟩ := hg _ _ hposw hnorm
  rw [← hform] at hpos2 hhalf
  have hposR : IsPositive (ρ0⁻¹ ^ 3 • chartReading Φ ωF p) := csAux_isPositive_smul (apa_reading_pos Φ ωF p hinv hpos2) hρi
  refine ⟨hposR, fun v => ?_⟩
  have key := read_metric_half (w₁ := atPoint (k := 3) (phiAdd I) (Φ p)) (w₂ := atPoint (k := 3) ωF (Φ p)) hposw hpos2
    (mfderiv 𝓘₇ 𝓘₇ Φ p) (hinj p hp) (inv_pos.2 hρ0) hhalf v
  have h0 : A₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ρ0⁻¹ ^ 3 • (atPoint (k := 3) (phiAdd I) (Φ p)).compContinuousLinearMap
      (mfderiv 𝓘₇ 𝓘₇ Φ p)) v‖ ^ 2 := hMadd p hp v
  show (2 * A₀)⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ρ0⁻¹ ^ 3 • (atPoint (k := 3) ωF (Φ p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ p)) v‖ ^ 2
  have : (2 * A₀)⁻¹ = (1 / 2) * A₀⁻¹ := by field_simp
  rw [this, mul_assoc]
  calc (1 / 2) * (A₀⁻¹ * ‖v‖ ^ 2) ≤ (1 / 2) * ‖frame (ρ0⁻¹ ^ 3 • (atPoint (k := 3) (phiAdd I) (Φ p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ p)) v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h0 (by norm_num)
    _ ≤ _ := key

end Approx
end EinsteinSmallDiameter
