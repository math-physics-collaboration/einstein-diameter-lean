import EinsteinSmallDiameter.Existence.SpacesWeak
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Completeness of the weighted Hölder spaces

* `holderENormOn_zero_le_of_tendsto`: lower semicontinuity of `‖·‖_{C^{0,α}(s)}` under pointwise
  convergence;
* `ScaleAtlas.exists_limit_zero`: a sequence that is Cauchy for `‖·‖_{C^{0,α}_{δ;m}}` has a limit
  of finite norm (the pointwise limit on `M`, read at the centre of each chart);
* `ScaleAtlas.exists_limit_one`: the same for `C¹` forms and `‖·‖_{C^{1,α}_{δ;m}}`.
-/

open Metric Set Filter
open scoped NNReal ENNReal Manifold ContDiff Topology

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

section LSC

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Lower semicontinuity of the `C^{0,α}` norm** under pointwise convergence on `s`, with a
convergent additive offset `e q → e'`. -/
theorem holderENormOn_zero_le_of_tendsto_add (α : ℝ≥0) (s : Set E7) (g : ℕ → E7 → F)
    (g' : E7 → F) (hg : ∀ p ∈ s, Tendsto (fun q => g q p) atTop (𝓝 (g' p)))
    (e : ℕ → ℝ≥0∞) (e' : ℝ≥0∞) (he : Tendsto e atTop (𝓝 e')) (C : ℝ≥0∞)
    (hb : ∀ᶠ q in atTop, e q + holderENormOn 0 α s (g q) ≤ C) :
    e' + holderENormOn 0 α s g' ≤ C := by
  by_cases hC : C = ⊤
  · simp [hC]
  simp only [holderENormOn_zero_eq] at hb ⊢
  have hd : ∀ y z : E7, edist y z ^ (α : ℝ) ≠ ⊤ := fun y z =>
    ENNReal.rpow_ne_top_of_nonneg α.2 (edist_ne_top y z)
  have hq0 : ∀ᶠ q in atTop, e q ≤ C := hb.mono fun q hq => le_trans le_self_add hq
  have hq1 : ∀ᶠ q in atTop, ∀ p ∈ s, e q + ‖g q p‖ₑ ≤ C := hb.mono fun q hq p hp => by
    calc e q + ‖g q p‖ₑ ≤ e q + ((⨆ p ∈ s, ‖g q p‖ₑ) + eHolderNorm α (s.domRestrict (g q))) := by
          gcongr; exact le_trans (le_iSup₂ (f := fun p (_ : p ∈ s) => ‖g q p‖ₑ) p hp) le_self_add
      _ ≤ C := hq
  have hq2 : ∀ᶠ q in atTop, ∀ p ∈ s, ∀ y ∈ s, ∀ z ∈ s,
      (e q + ‖g q p‖ₑ) * edist y z ^ (α : ℝ) + edist (g q y) (g q z) ≤
        C * edist y z ^ (α : ℝ) :=
    hb.mono fun q hq p hp y hy z hz => by
      calc (e q + ‖g q p‖ₑ) * edist y z ^ (α : ℝ) + edist (g q y) (g q z)
          ≤ (e q + ⨆ p ∈ s, ‖g q p‖ₑ) * edist y z ^ (α : ℝ) +
              eHolderNorm α (s.domRestrict (g q)) * edist y z ^ (α : ℝ) := by
            gcongr
            · exact le_iSup₂ (f := fun p (_ : p ∈ s) => ‖g q p‖ₑ) p hp
            · exact edist_le_holder_domRestrict (g q) hy hz
        _ = (e q + ((⨆ p ∈ s, ‖g q p‖ₑ) + eHolderNorm α (s.domRestrict (g q)))) *
              edist y z ^ (α : ℝ) := by ring
        _ ≤ _ := by gcongr
  have hq3 : ∀ᶠ q in atTop, ∀ y ∈ s, ∀ z ∈ s,
      e q * edist y z ^ (α : ℝ) + edist (g q y) (g q z) ≤ C * edist y z ^ (α : ℝ) :=
    hb.mono fun q hq y hy z hz => by
      calc e q * edist y z ^ (α : ℝ) + edist (g q y) (g q z)
          ≤ e q * edist y z ^ (α : ℝ) +
              eHolderNorm α (s.domRestrict (g q)) * edist y z ^ (α : ℝ) := by
            gcongr; exact edist_le_holder_domRestrict (g q) hy hz
        _ = (e q + eHolderNorm α (s.domRestrict (g q))) * edist y z ^ (α : ℝ) := by ring
        _ ≤ _ := by
            gcongr
            exact le_trans (add_le_add le_rfl le_add_self) hq
  have h0 : e' ≤ C := le_of_tendsto he hq0
  have h1 : ∀ p ∈ s, e' + ‖g' p‖ₑ ≤ C := fun p hp =>
    le_of_tendsto (he.add ((continuous_enorm.tendsto _).comp (hg p hp)))
      (hq1.mono fun q hq => hq p hp)
  have h2 : ∀ p ∈ s, ∀ y ∈ s, ∀ z ∈ s,
      (e' + ‖g' p‖ₑ) * edist y z ^ (α : ℝ) + edist (g' y) (g' z) ≤ C * edist y z ^ (α : ℝ) := by
    intro p hp y hy z hz
    refine le_of_tendsto ?_ (hq2.mono fun q hq => hq p hp y hy z hz)
    exact (ENNReal.Tendsto.mul_const (he.add ((continuous_enorm.tendsto _).comp (hg p hp)))
      (Or.inr (hd y z))).add ((hg y hy).edist (hg z hz))
  have h3 : ∀ y ∈ s, ∀ z ∈ s,
      e' * edist y z ^ (α : ℝ) + edist (g' y) (g' z) ≤ C * edist y z ^ (α : ℝ) := by
    intro y hy z hz
    refine le_of_tendsto ?_ (hq3.mono fun q hq => hq y hy z hz)
    exact (ENNReal.Tendsto.mul_const he (Or.inr (hd y z))).add ((hg y hy).edist (hg z hz))
  have he'top : e' ≠ ⊤ := ne_top_of_le_ne_top hC h0
  -- assemble
  have hH : ∀ p ∈ s, eHolderNorm α (s.domRestrict g') ≤ C - (e' + ‖g' p‖ₑ) := by
    intro p hp
    refine eHolderNorm_le_of_edist_le fun y z => ?_
    have key : edist (g' y) (g' z) ≤ (C - (e' + ‖g' p‖ₑ)) * edist (y : E7) z ^ (α : ℝ) := by
      rw [ENNReal.sub_mul (fun _ _ => hd y z)]
      exact ENNReal.le_sub_of_add_le_left (ENNReal.mul_ne_top
        (ENNReal.add_ne_top.2 ⟨he'top, enorm_ne_top⟩) (hd _ _)) (h2 p hp y y.2 z z.2)
    simpa [Set.domRestrict, Subtype.edist_eq] using key
  have hH0 : eHolderNorm α (s.domRestrict g') ≤ C - e' := by
    refine eHolderNorm_le_of_edist_le fun y z => ?_
    have key : edist (g' y) (g' z) ≤ (C - e') * edist (y : E7) z ^ (α : ℝ) := by
      rw [ENNReal.sub_mul (fun _ _ => hd y z)]
      exact ENNReal.le_sub_of_add_le_left (ENNReal.mul_ne_top he'top (hd _ _)) (h3 y y.2 z z.2)
    simpa [Set.domRestrict, Subtype.edist_eq] using key
  rw [ENNReal.iSup_add, ENNReal.add_iSup]
  refine iSup_le fun p => ?_
  by_cases hp : p ∈ s
  · rw [iSup_pos hp, ← add_assoc]
    exact add_le_of_le_tsub_left_of_le (h1 p hp) (hH p hp)
  · rw [iSup_neg hp, ENNReal.bot_eq_zero, zero_add]
    exact add_le_of_le_tsub_left_of_le h0 hH0

/-- **Lower semicontinuity of the `C^{0,α}` norm** under pointwise convergence on `s`. -/
theorem holderENormOn_zero_le_of_tendsto (α : ℝ≥0) (s : Set E7) (g : ℕ → E7 → F) (g' : E7 → F)
    (hg : ∀ p ∈ s, Tendsto (fun q => g q p) atTop (𝓝 (g' p))) (C : ℝ≥0∞)
    (hb : ∀ᶠ q in atTop, holderENormOn 0 α s (g q) ≤ C) : holderENormOn 0 α s g' ≤ C := by
  have := holderENormOn_zero_le_of_tendsto_add α s g g' hg (fun _ => 0) 0 tendsto_const_nhds C
    (by simpa using hb)
  simpa using this

/-- **Lower semicontinuity of the `C^{1,α}` norm** under pointwise convergence on `s` of the
functions and of their derivatives. -/
theorem holderENormOn_one_le_of_tendsto (α : ℝ≥0) (s : Set E7) (g : ℕ → E7 → F) (g' : E7 → F)
    (hg : ∀ p ∈ s, Tendsto (fun q => g q p) atTop (𝓝 (g' p)))
    (hdg : ∀ p ∈ s, Tendsto (fun q => fderiv ℝ (g q) p) atTop (𝓝 (fderiv ℝ g' p))) (C : ℝ≥0∞)
    (hb : ∀ᶠ q in atTop, holderENormOn 1 α s (g q) ≤ C) : holderENormOn 1 α s g' ≤ C := by
  have key : ∀ f : E7 → F, holderENormOn 1 α s f =
      (⨆ p ∈ s, ‖f p‖ₑ) + holderENormOn 0 α s (fderiv ℝ f) := by
    intro f
    rw [holderENormOn_one_eq, holderENormOn_zero_eq, add_assoc]
  simp only [key] at hb ⊢
  have hp0 : ∀ p ∈ s, ‖g' p‖ₑ + holderENormOn 0 α s (fderiv ℝ g') ≤ C := fun p hp =>
    holderENormOn_zero_le_of_tendsto_add α s _ _ hdg (fun q => ‖g q p‖ₑ) _
      ((continuous_enorm.tendsto _).comp (hg p hp)) C (hb.mono fun q hq => by
        calc ‖g q p‖ₑ + holderENormOn 0 α s (fderiv ℝ (g q))
            ≤ (⨆ p ∈ s, ‖g q p‖ₑ) + holderENormOn 0 α s (fderiv ℝ (g q)) := by
              gcongr; exact le_iSup₂ (f := fun p (_ : p ∈ s) => ‖g q p‖ₑ) p hp
          _ ≤ C := hq)
  have hp1 : holderENormOn 0 α s (fderiv ℝ g') ≤ C :=
    holderENormOn_zero_le_of_tendsto α s _ _ hdg C (hb.mono fun q hq => le_trans le_add_self hq)
  rw [ENNReal.iSup_add]
  refine iSup_le fun p => ?_
  by_cases hp : p ∈ s
  · rw [iSup_pos hp]; exact hp0 p hp
  · rw [iSup_neg hp, ENNReal.bot_eq_zero, zero_add]; exact hp1

/-- **`C¹` limits.** If `f n` are `C¹`, converge pointwise on the open set `s`, and their
derivatives are uniformly Cauchy on `s`, then the limit is differentiable on `s` with continuous
derivative, the limit of the derivatives. -/
theorem C1_limit [CompleteSpace F] (s : Set E7) (hs : IsOpen s) (f : ℕ → E7 → F) (f' : E7 → F)
    (hf : ∀ n, ContDiff ℝ 1 (f n)) (hpt : ∀ p ∈ s, Tendsto (fun n => f n p) atTop (𝓝 (f' p)))
    (hUC : ∀ ε > 0, ∃ n₀, ∀ q ≥ n₀, ∀ n ≥ n₀, ∀ p ∈ s,
      ‖fderiv ℝ (f q) p - fderiv ℝ (f n) p‖ < ε) :
    (∀ p ∈ s, DifferentiableAt ℝ f' p) ∧ ContinuousOn (fderiv ℝ f') s ∧
      ∀ c : E7 →L[ℝ] F, ∀ p ∈ s,
        Tendsto (fun n => fderiv ℝ (f n) p - c) atTop (𝓝 (fderiv ℝ f' p - c)) := by
  have hUC' : UniformCauchySeqOn (fun n => fderiv ℝ (f n)) atTop s := by
    intro V hV
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.1 hV
    obtain ⟨n₀, hn₀⟩ := hUC ε hε
    rw [prod_atTop_atTop_eq, eventually_atTop_prod_self']
    exact ⟨n₀, fun q hq n hn p hp => hεV (by rw [dist_eq_norm]; exact hn₀ q hq n hn p hp)⟩
  let G : E7 → (E7 →L[ℝ] F) := fun p => limUnder atTop (fun n => fderiv ℝ (f n) p)
  have hG : ∀ p ∈ s, Tendsto (fun n => fderiv ℝ (f n) p) atTop (𝓝 (G p)) := fun p hp =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hUC'.cauchySeq hp))
  have hTU := hUC'.tendstoUniformlyOn_of_tendsto hG
  have hFD : ∀ p ∈ s, HasFDerivAt f' (G p) p := fun p hp =>
    hasFDerivAt_of_tendstoUniformlyOn hs hTU
      (fun n q _ => ((hf n).differentiable one_ne_zero q).hasFDerivAt) hpt hp
  have hGc : ContinuousOn G s := hTU.continuousOn
    (Eventually.of_forall fun n => ((hf n).continuous_fderiv one_ne_zero).continuousOn).frequently
  refine ⟨fun p hp => (hFD p hp).differentiableAt, hGc.congr fun p hp => (hFD p hp).fderiv,
    fun c p hp => ?_⟩
  rw [(hFD p hp).fderiv]
  exact (hG p hp).sub tendsto_const_nhds

end LSC

namespace ScaleAtlas

variable {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)

/-- The value at `x` is recovered from the reading at the centre of the chart at `x`. -/
theorem norm_le_chartReading_zero (hc₀ : 0 < c₀) {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (x : D.M) : ∃ K : ℝ, 0 ≤ K ∧ ∀ v : TauCeti.RoughForm 𝓘₇ D.M ℝ k,
      ‖atPoint v x‖ ≤ K * ‖A.scaledReading v x 0‖ := by
  obtain ⟨B', hB⟩ := A.isInvertible x 0 (mem_ball_self hc₀)
  let B : E7 ≃L[ℝ] E7 := B'
  refine ⟨(D.ρ x) ^ k * ‖((B.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)‖ ^ k,
    mul_nonneg (pow_nonneg (D.ρ_pos x).le _) (pow_nonneg (norm_nonneg _) _), fun v => ?_⟩
  have hρk : 0 < D.ρ x ^ k := pow_pos (D.ρ_pos x) k
  have e1 : atPoint v x = (chartReading (A.chart x) v 0).compContinuousLinearMap
      ((B.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) := by
    unfold chartReading
    rw [A.chart_zero x, ← hB]
    ext w
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe,
      Function.comp_def]
    change (v x) w = (v x) (fun i => B (B.symm (w i)))
    simp
  have e2 : chartReading (A.chart x) v 0 = (D.ρ x) ^ k • A.scaledReading v x 0 := by
    rw [A.chartReading_eq_smul]; rfl
  rw [e1]
  refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Fintype.card_fin, e2, norm_smul, Real.norm_of_nonneg hρk.le]
  apply le_of_eq; ring

/-- **Pointwise limit of a Cauchy sequence** for `‖·‖_{C^{j,α}_{δ;m}}` (any `j`): the forms
converge pointwise on `M` (reading at the centre of the charts), and then all readings converge
pointwise. -/
theorem exists_pointwise_limit (hc₀ : 0 < c₀) {k : ℕ} (j : ℕ) (δ m : ℝ)
    (u : ℕ → TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hC : ∀ ε : ℝ≥0∞, 0 < ε → ∃ n₀, ∀ p ≥ n₀, ∀ n ≥ n₀, A.weightedNorm j δ m (u p - u n) ≤ ε) :
    ∃ lf : TauCeti.RoughForm 𝓘₇ D.M ℝ k, ∀ x p,
      Tendsto (fun n => A.scaledReading (u n) x p) atTop (𝓝 (A.scaledReading lf x p)) := by
  -- Step A: pointwise Cauchy
  have hcau : ∀ y, CauchySeq (fun n => atPoint (u n) y) := by
    intro y
    obtain ⟨K, hK, hKv⟩ := A.norm_le_chartReading_zero hc₀ (u 0) y
    rw [Metric.cauchySeq_iff']
    intro ε hε
    set e : ℝ≥0∞ := weight D δ m y * ENNReal.ofReal (ε / (2 * (K + 1))) with he
    have hepos : 0 < e := ENNReal.mul_pos (weight_pos δ m y).ne'
      (ENNReal.ofReal_pos.2 (by positivity)).ne'
    obtain ⟨n₀, hn₀⟩ := hC e hepos
    refine ⟨n₀, fun n hn => ?_⟩
    have h1 := A.weight_mul_enorm_le hc₀ j δ m (u n - u n₀) y 0 (mem_ball_self hc₀)
    have h2 : ‖A.scaledReading (u n - u n₀) y 0‖ₑ ≤ ENNReal.ofReal (ε / (2 * (K + 1))) :=
      (ENNReal.mul_le_mul_iff_right (weight_pos δ m y).ne' (weight_ne_top δ m y)).1
        (h1.trans (hn₀ n hn n₀ le_rfl))
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    have h3 := hKv (u n - u n₀)
    rw [dist_eq_norm]
    calc ‖atPoint (u n) y - atPoint (u n₀) y‖ = ‖atPoint (u n - u n₀) y‖ := rfl
      _ ≤ K * ‖A.scaledReading (u n - u n₀) y 0‖ := h3
      _ ≤ K * (ε / (2 * (K + 1))) := by gcongr
      _ < ε := by
        rw [mul_div_assoc']
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
  choose l hl using fun y => cauchySeq_tendsto_of_complete (hcau y)
  let lf : TauCeti.RoughForm 𝓘₇ D.M ℝ k := fun y => l y
  -- Step B: readings converge pointwise
  have hread : ∀ x p, Tendsto (fun n => A.scaledReading (u n) x p) atTop
      (𝓝 (A.scaledReading lf x p)) := by
    intro x p
    have hc : Continuous (fun η : Alt k => (D.ρ x)⁻¹ ^ k •
        η.compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ (A.chart x) p)) :=
      (continuous_const_smul _).comp (ContinuousAlternatingMap.compContinuousLinearMapCLM
        (mfderiv 𝓘₇ 𝓘₇ (A.chart x) p)).continuous
    exact (hc.tendsto _).comp (hl (A.chart x p))
  exact ⟨lf, hread⟩

/-- **Completeness of `C^{0,α}_{δ;m}`.** A sequence of forms of finite norm which is Cauchy for
`‖·‖_{C^{0,α}_{δ;m}}` converges in that norm to a form of finite norm. Proof: pointwise
Cauchy (reading at the centre of each chart, `norm_le_chartReading_zero`), pointwise limit `l`;
readings converge pointwise; lower semicontinuity (`holderENormOn_zero_le_of_tendsto`). -/
theorem exists_limit_zero (hc₀ : 0 < c₀) {k : ℕ} (δ m : ℝ)
    (u : ℕ → TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hu : ∀ n, A.weightedNorm 0 δ m (u n) ≠ ⊤)
    (hC : ∀ ε : ℝ≥0∞, 0 < ε → ∃ n₀, ∀ p ≥ n₀, ∀ n ≥ n₀, A.weightedNorm 0 δ m (u p - u n) ≤ ε) :
    ∃ l, A.weightedNorm 0 δ m l ≠ ⊤ ∧
      Tendsto (fun n => A.weightedNorm 0 δ m (l - u n)) atTop (𝓝 0) := by
  obtain ⟨lf, hread⟩ := A.exists_pointwise_limit hc₀ 0 δ m u hC
  -- Step C: the bound passes to the limit
  have hbound : ∀ ε : ℝ≥0∞, 0 < ε → ∃ n₀, ∀ n ≥ n₀, A.weightedNorm 0 δ m (lf - u n) ≤ ε := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hC ε hε
    refine ⟨n₀, fun n hn => ?_⟩
    rw [weightedNorm_eq]
    refine iSup_le fun x => ?_
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (weight_pos δ m x).ne')
      (Or.inl (weight_ne_top δ m x))]
    refine holderENormOn_zero_le_of_tendsto α _ (fun q => A.scaledReading (u q - u n) x) _
      (fun p _ => ?_) _ ?_
    · rw [A.scaledReading_sub]
      simp only [A.scaledReading_sub]
      exact (hread x p).sub tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop n₀] with q hq
      rw [ENNReal.le_div_iff_mul_le (Or.inl (weight_pos δ m x).ne')
        (Or.inl (weight_ne_top δ m x)), mul_comm]
      refine le_trans ?_ (hn₀ q hq n hn)
      rw [weightedNorm_eq]
      exact le_iSup (fun x => weight D δ m x *
        holderENormOn 0 α (ball 0 c₀) (A.scaledReading (u q - u n) x)) x
  refine ⟨lf, ?_, ?_⟩
  · obtain ⟨n₀, hn₀⟩ := hbound 1 one_pos
    have : lf = (lf - u n₀) + u n₀ := by abel
    rw [this]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.one_ne_top
      (hn₀ n₀ le_rfl), hu n₀⟩) (A.weightedNorm_zero_add_le δ m _ _)
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hbound ε hε
    filter_upwards [eventually_ge_atTop n₀] with n hn using hn₀ n hn

/-- **`C¹` form from `C¹` chart readings** (degree `k`; the `C^∞` version is
`isSmoothForm_of_chartReading` of `Regularity.lean`). -/
theorem isSmoothForm_one_of_chartReading (hc₀ : 0 < c₀) {k : ℕ}
    (η : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (h : ∀ x, ∃ r > 0, ContDiffOn ℝ 1 (chartReading (A.chart x) η) (ball 0 r)) :
    TauCeti.IsSmoothForm 𝓘₇ 1 η := by
  rw [TauCeti.isSmoothForm_def]
  intro x
  obtain ⟨r, hr, hcd⟩ := h x
  have hloc : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ (A.chart x) 0 := by
    obtain ⟨e, he⟩ := A.isInvertible x 0 (mem_ball_self hc₀)
    exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (s := univ) (A.smooth x).contMDiffOn
      isOpen_univ (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp) (e := e) he
  have h0 : A.chart x 0 = x := A.chart_zero x
  rw [← h0]
  refine (hloc.contMDiffAt_mpullback_form_iff (m := 1) (by simp)).mp ?_
  refine TauCeti.contMDiffAt_form_of_contDiffWithinAt_inChartAt_self ?_
  have hmp : TauCeti.mpullback 𝓘₇ 𝓘₇ (A.chart x) η = chartReading (A.chart x) η := by
    funext q; ext v; exact TauCeti.mpullback_apply _ _ q v
  rw [hmp]
  have : TauCeti.RoughForm.inChartAt (I := 𝓘₇) (M := E7) (F := ℝ) (k := k)
      (chartReading (A.chart x) η) 0 = chartReading (A.chart x) η := by
    funext z; exact model_inChartAt_k (chartReading (A.chart x) η) 0 z
  rw [this]
  exact (hcd.contDiffAt (ball_mem_nhds _ hr)).contDiffWithinAt

/-- **Completeness of `C^{1,α}_{δ;m}`** for `C¹` forms. -/
theorem exists_limit_one (hc₀ : 0 < c₀) {k : ℕ} (δ m : ℝ)
    (u : ℕ → TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hu1 : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (u n))
    (hu : ∀ n, A.weightedNorm 1 δ m (u n) ≠ ⊤)
    (hC : ∀ ε : ℝ≥0∞, 0 < ε → ∃ n₀, ∀ p ≥ n₀, ∀ n ≥ n₀, A.weightedNorm 1 δ m (u p - u n) ≤ ε) :
    ∃ l, TauCeti.IsSmoothForm 𝓘₇ 1 l ∧ A.weightedNorm 1 δ m l ≠ ⊤ ∧
      Tendsto (fun n => A.weightedNorm 1 δ m (l - u n)) atTop (𝓝 0) := by
  obtain ⟨lf, hread⟩ := A.exists_pointwise_limit hc₀ 1 δ m u hC
  set B : Set E7 := ball 0 c₀ with hBdef
  have hcd : ∀ n x, ContDiff ℝ 1 (A.scaledReading (u n) x) := fun n x =>
    A.contDiff_scaledReading _ (hu1 n) x
  have hdf : ∀ n x p, DifferentiableAt ℝ (A.scaledReading (u n) x) p := fun n x p =>
    (hcd n x).differentiable one_ne_zero p
  have hfsub : ∀ q n x p, fderiv ℝ (A.scaledReading (u q - u n) x) p =
      fderiv ℝ (A.scaledReading (u q) x) p - fderiv ℝ (A.scaledReading (u n) x) p := by
    intro q n x p
    rw [A.scaledReading_sub]
    exact fderiv_sub (hdf q x p) (hdf n x p)
  -- the first derivative at a point of the ball is controlled by the weighted norm
  have hD : ∀ (w : TauCeti.RoughForm 𝓘₇ D.M ℝ k) x, ∀ p ∈ B,
      weight D δ m x * ‖fderiv ℝ (A.scaledReading w x) p‖ₑ ≤ A.weightedNorm 1 δ m w := by
    intro w x p hp
    rw [weightedNorm_eq]
    refine le_trans ?_ (le_iSup _ x)
    gcongr
    rw [holderENormOn_one_eq]
    refine le_trans ?_ le_self_add
    refine le_trans ?_ le_add_self
    exact le_iSup₂ (f := fun p (_ : p ∈ B) => ‖fderiv ℝ (A.scaledReading w x) p‖ₑ) p hp
  -- uniform Cauchy property of the derivatives on the ball
  have hUC : ∀ x, ∀ ε > 0, ∃ n₀, ∀ q ≥ n₀, ∀ n ≥ n₀, ∀ p ∈ B,
      ‖fderiv ℝ (A.scaledReading (u q) x) p - fderiv ℝ (A.scaledReading (u n) x) p‖ < ε := by
    intro x ε hε
    set e : ℝ≥0∞ := weight D δ m x * ENNReal.ofReal (ε / 2) with he
    have hepos : 0 < e := ENNReal.mul_pos (weight_pos δ m x).ne'
      (ENNReal.ofReal_pos.2 (by positivity)).ne'
    obtain ⟨n₀, hn₀⟩ := hC e hepos
    refine ⟨n₀, fun q hq n hn p hp => ?_⟩
    have h1 := (hD (u q - u n) x p hp).trans (hn₀ q hq n hn)
    have h2 : ‖fderiv ℝ (A.scaledReading (u q - u n) x) p‖ₑ ≤ ENNReal.ofReal (ε / 2) :=
      (ENNReal.mul_le_mul_iff_right (weight_pos δ m x).ne' (weight_ne_top δ m x)).1 h1
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity), hfsub] at h2
    linarith
  have hlim := fun x =>
    C1_limit B isOpen_ball _ _ (fun n => hcd n x) (fun p _ => hread x p) (hUC x)
  have hC1 : ∀ x, ContDiffOn ℝ 1 (A.scaledReading lf x) B := by
    intro x
    have h := (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := 0)
      (f := A.scaledReading lf x) (isOpen_ball : IsOpen B)).2
      ⟨fun p hp => ((hlim x).1 p hp).differentiableWithinAt, by simp,
        contDiffOn_zero.2 (hlim x).2.1⟩
    simpa using h
  have hl1 : TauCeti.IsSmoothForm 𝓘₇ 1 lf := A.isSmoothForm_one_of_chartReading hc₀ lf fun x =>
    ⟨c₀, hc₀, by
      rw [A.chartReading_eq_smul]
      exact (show ContDiffOn ℝ 1 (fun y => D.ρ x ^ k • A.scaledReading lf x y) B from
        (hC1 x).const_smul _)⟩
  have hbound : ∀ ε : ℝ≥0∞, 0 < ε → ∃ n₀, ∀ n ≥ n₀, A.weightedNorm 1 δ m (lf - u n) ≤ ε := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hC ε hε
    refine ⟨n₀, fun n hn => ?_⟩
    rw [weightedNorm_eq]
    refine iSup_le fun x => ?_
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (weight_pos δ m x).ne')
      (Or.inl (weight_ne_top δ m x))]
    refine holderENormOn_one_le_of_tendsto α _ (fun q => A.scaledReading (u q - u n) x) _
      (fun p _ => ?_) (fun p hp => ?_) _ ?_
    · simp only [A.scaledReading_sub]
      exact (hread x p).sub tendsto_const_nhds
    · simp only [hfsub]
      rw [A.scaledReading_sub, fderiv_sub ((hlim x).1 p hp) (hdf n x p)]
      exact (hlim x).2.2 _ p hp
    · filter_upwards [eventually_ge_atTop n₀] with q hq
      rw [ENNReal.le_div_iff_mul_le (Or.inl (weight_pos δ m x).ne')
        (Or.inl (weight_ne_top δ m x)), mul_comm]
      refine le_trans ?_ (hn₀ q hq n hn)
      rw [weightedNorm_eq]
      exact le_iSup (fun x => weight D δ m x *
        holderENormOn 1 α (ball 0 c₀) (A.scaledReading (u q - u n) x)) x
  refine ⟨lf, hl1, ?_, ?_⟩
  · obtain ⟨n₀, hn₀⟩ := hbound 1 one_pos
    have hsub : TauCeti.IsSmoothForm 𝓘₇ 1 (lf - u n₀) := by
      rw [sub_eq_add_neg]; exact hl1.add (hu1 n₀).neg
    have : lf = (lf - u n₀) + u n₀ := by abel
    rw [this]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.one_ne_top
      (hn₀ n₀ le_rfl), hu n₀⟩) (A.weightedNorm_one_add_le δ m _ _ hsub (hu1 n₀))
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hbound ε hε
    filter_upwards [eventually_ge_atTop n₀] with n hn using hn₀ n hn

end ScaleAtlas

end Existence
end EinsteinSmallDiameter
