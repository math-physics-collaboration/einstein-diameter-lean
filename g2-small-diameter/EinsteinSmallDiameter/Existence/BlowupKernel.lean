import EinsteinSmallDiameter.Existence.BlowupFlat
import EinsteinSmallDiameter.Existence.GenericLayerCake
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import EinsteinSmallDiameter.Existence.BlowupKernelAux
import EinsteinSmallDiameter.Existence.BlowupKernelAux2

/-!
# Decomposition of `flat_kernel_projection`

`flat_kernel_projection'` (same statement as `flat_kernel_projection`) is derived from:
* `integral_tendsto_of_split` — generic: integrals over a sequence of probability spaces converge to
  `c` if the integrands converge uniformly to `c` on `{ρ ≥ σL}` for every `σ`, are dominated by
  `C·w`, and `w` and the measure are small on `{ρ < σL}`;
* `lintegral_rpow_small` — the layer-cake bound on the small set;
* `normVol_isProbability` — the normalised volume is a probability measure;
* `flat_kernel_dominated` — `|w(x)⁻¹⟨η, κ_a⟩| ≤ C w` and integrability;
* `flat_kernel_uniform` — uniform convergence on `{ρ ≥ σL_b}` (covering (K) and `FlatReadConv`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set MeasureTheory

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **Lemma (generic split of integrals).** Probability spaces `X n`, functions `ρ n` (measurable),
weights `w n ≥ 0` integrable, integrands `g n` integrable with: uniform convergence `g n → c` on
`{ρ n ≥ σ L n}` for every `σ ∈ (0,1]`; domination `|g n| ≤ C w n`; and, for every `σ ∈ (0,1]`,
`∫_{ρ n < σ L n} w n ≤ C σ^κ` and `μ{ρ n < σ L n} ≤ C σ^κ` with `κ > 0`. Then `∫ g n → c`.
Proof: `|∫ g − c| ≤ ∫_{ρ ≥ σL} |g − c| + ∫_{ρ < σL} (|g| + |c|) ≤ ε + C²σ^κ + |c|Cσ^κ`
(`integral_union`/`setIntegral` splitting on the measurable set, `IsProbabilityMeasure`);
choose `σ` then `ε`. -/
theorem integral_tendsto_of_split {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (ρ w g : ∀ n, X n → ℝ) (L : ℕ → ℝ) (c C κ : ℝ) (hκ : 0 < κ)
    (hρ : ∀ n, Measurable (ρ n)) (hw0 : ∀ n z, 0 ≤ w n z) (hw : ∀ n, Integrable (w n) (μ n))
    (hg : ∀ n, Integrable (g n) (μ n))
    (hunif : ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, σ * L n ≤ ρ n z → |g n z - c| ≤ ε)
    (hdom : ∀ n z, |g n z| ≤ C * w n z)
    (hsmall : ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ n,
      ∫ z in {z | ρ n z < σ * L n}, w n z ∂μ n ≤ C * σ ^ κ ∧
        (μ n {z | ρ n z < σ * L n}).toReal ≤ C * σ ^ κ) :
    Tendsto (fun n => ∫ z, g n z ∂μ n) atTop (𝓝 c) := by
  have hC : 0 ≤ C := by
    have h := (hsmall 1 ⟨one_pos, le_rfl⟩ 0).1
    rw [Real.one_rpow, mul_one] at h
    exact le_trans (setIntegral_nonneg_of_ae_restrict
      (Filter.Eventually.of_forall fun z => hw0 0 z) |> fun h' => by simpa using h') h
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K : ℝ := C * C + |c| * C with hK
  have hK0 : 0 ≤ K := by positivity
  set t : ℝ := ε / 2 / (K + 1) with ht
  have ht0 : 0 < t := by positivity
  set σ : ℝ := min 1 (t ^ (1 / κ)) with hσ
  have hσpos : 0 < σ := lt_min one_pos (Real.rpow_pos_of_pos ht0 _)
  have hσmem : σ ∈ Ioc (0 : ℝ) 1 := ⟨hσpos, min_le_left _ _⟩
  have hσκ : σ ^ κ ≤ t := by
    calc σ ^ κ ≤ (t ^ (1 / κ)) ^ κ :=
          Real.rpow_le_rpow hσpos.le (min_le_right _ _) hκ.le
      _ = t := by rw [← Real.rpow_mul ht0.le, one_div_mul_cancel hκ.ne', Real.rpow_one]
  have hKt : K * σ ^ κ ≤ ε / 2 := by
    calc K * σ ^ κ ≤ K * t := mul_le_mul_of_nonneg_left hσκ hK0
      _ ≤ (K + 1) * t := by nlinarith
      _ = ε / 2 := by rw [ht]; field_simp
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hunif σ hσmem (ε / 4) (by positivity))
  refine ⟨N, fun n hnN => ?_⟩
  have hn := hN n hnN
  rw [Real.dist_eq]
  set A : Set (X n) := {z | ρ n z < σ * L n} with hA
  have hAm : MeasurableSet A := measurableSet_lt (hρ n) measurable_const
  obtain ⟨h1, h2⟩ := hsmall σ hσmem n
  have hcint : ∫ z, c ∂μ n = c := by simp
  have hsub : ∫ z, g n z ∂μ n - c = ∫ z, (g n z - c) ∂μ n := by
    rw [integral_sub (hg n) (integrable_const c), hcint]
  have hI : Integrable (fun z => C * w n z + |c|) (μ n) :=
    ((hw n).const_mul C).add (integrable_const _)
  have hbint : Integrable (fun z => ε / 4 + A.indicator (fun z => C * w n z + |c|) z) (μ n) :=
    (integrable_const _).add (hI.indicator hAm)
  have hb : |∫ z, g n z ∂μ n - c| ≤ ∫ z, (ε / 4 + A.indicator (fun z => C * w n z + |c|) z) ∂μ n := by
    rw [hsub, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hbint (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz]
      have := hdom n z
      have := abs_sub (g n z) c
      have := abs_nonneg (g n z - c)
      linarith [abs_nonneg c, hw0 n z]
    · rw [indicator_of_notMem hz]
      have : σ * L n ≤ ρ n z := not_lt.1 hz
      have := hn z this
      linarith
  have hval : ∫ z, (ε / 4 + A.indicator (fun z => C * w n z + |c|) z) ∂μ n
      = ε / 4 + (C * ∫ z in A, w n z ∂μ n + |c| * (μ n A).toReal) := by
    rw [integral_add (integrable_const _) (hI.indicator hAm), integral_const, integral_indicator hAm,
      integral_add ((hw n).const_mul C).integrableOn (integrable_const _).integrableOn,
      integral_const_mul, setIntegral_const]
    simp [Measure.real, mul_comm]
  have : C * ∫ z in A, w n z ∂μ n + |c| * (μ n A).toReal ≤ K * σ ^ κ := by
    have e1 := mul_le_mul_of_nonneg_left h1 hC
    have e2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
    calc _ ≤ C * (C * σ ^ κ) + |c| * (C * σ ^ κ) := add_le_add e1 e2
      _ = K * σ ^ κ := by rw [hK]; ring
  linarith

/-- **Lemma (layer cake on the small set).** Under the hypotheses of `lintegral_rpow_le_of_meas_le`,
for `σ ∈ (0,1]`: `∫_{ρ < σL} (ρ/L)^δ dμ ≤ C₁(1 + |δ|/(2+δ)) σ^{2+δ}` (Bochner integral).
Proof: either redo the proof of `lintegral_rpow_le_of_meas_le` with `μ{w > t} ∩ {ρ < σL}` (`≤ C₁σ²` for
`t ≤ σ^δ`, `≤ C₁ t^{2/δ}` for `t > σ^δ`), or apply it to `μ` restricted to `{ρ < σL}`, normalised,
with `ρ' = ρ/σ` (then `μ'{ρ' ≤ sL} ≤ C₁σ²s²/μ(A)`), and multiply back. Integrability from finiteness of
the lintegral (`integral_eq_lintegral_of_nonneg_ae`). -/
theorem lintegral_rpow_small {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {ρ : X → ℝ} (hρ : Measurable ρ) {L C₁ δ σ : ℝ} (hL : 0 < L)
    (hpos : ∀ x, 0 < ρ x) (hle : ∀ x, ρ x ≤ L) (hδ : -2 < δ) (hδ0 : δ < 0)
    (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (hmeas : ∀ s ∈ Ioc (0 : ℝ) 1, μ {x | ρ x ≤ s * L} ≤ ENNReal.ofReal (C₁ * s ^ 2)) :
    ∫ x in {x | ρ x < σ * L}, (ρ x / L) ^ δ ∂μ ≤ C₁ * (1 + |δ| / (2 + δ)) * σ ^ (2 + δ) := by
  have hC : 0 ≤ C₁ := by
    have h := hmeas 1 ⟨one_pos, le_rfl⟩
    have h1 : μ {x | ρ x ≤ 1 * L} = 1 := by
      have : {x | ρ x ≤ 1 * L} = univ := by ext x; simp [hle x]
      rw [this]; simp
    rw [h1] at h
    by_contra hneg
    push Not at hneg
    rw [ENNReal.ofReal_of_nonpos (by nlinarith)] at h
    simp at h
  obtain ⟨hσ0, hσ1⟩ := hσ
  have hd2 : 0 < 2 + δ := by linarith
  set A : Set X := {x | ρ x < σ * L} with hA
  have hAm : MeasurableSet A := measurableSet_lt hρ measurable_const
  have hw : Measurable fun x => (ρ x / L) ^ δ := (hρ.div_const L).pow_const δ
  have hw0 : ∀ x, 0 ≤ (ρ x / L) ^ δ := fun x => Real.rpow_nonneg (div_pos (hpos x) hL).le _
  set ν := μ.restrict A with hν
  set s0 : ℝ := σ ^ δ with hs0
  have hs0one : 1 ≤ s0 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hσ0 hσ1 hδ0.le
  have hs0pos : 0 < s0 := by linarith
  have hlint : ∫⁻ x, ENNReal.ofReal ((ρ x / L) ^ δ) ∂ν
      ≤ ENNReal.ofReal (C₁ * (1 + |δ| / (2 + δ)) * σ ^ (2 + δ)) := by
    rw [lintegral_eq_lintegral_meas_lt ν (Eventually.of_forall hw0) hw.aemeasurable]
    have hsplit : Ioi (0:ℝ) = Ioc 0 s0 ∪ Ioi s0 := (Ioc_union_Ioi_eq_Ioi hs0pos.le).symm
    rw [hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have hpow : σ ^ 2 * s0 = σ ^ (2 + δ) := by
      rw [hs0, Real.rpow_add hσ0, Real.rpow_two]
    have h1 : ∫⁻ t in Ioc (0:ℝ) s0, ν {a | t < (ρ a / L) ^ δ}
        ≤ ENNReal.ofReal (C₁ * σ ^ (2 + δ)) := by
      calc _ ≤ ∫⁻ t in Ioc (0:ℝ) s0, ENNReal.ofReal (C₁ * σ ^ 2) := by
            refine lintegral_mono fun t => ?_
            calc ν {a | t < (ρ a / L) ^ δ} ≤ ν univ := measure_mono (subset_univ _)
              _ = μ A := by rw [hν, Measure.restrict_apply_univ]
              _ ≤ μ {x | ρ x ≤ σ * L} := measure_mono fun x (hx : ρ x < σ * L) => (le_of_lt hx : ρ x ≤ σ * L)
              _ ≤ _ := hmeas σ ⟨hσ0, hσ1⟩
        _ = ENNReal.ofReal (C₁ * σ ^ 2) * ENNReal.ofReal s0 := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
        _ = ENNReal.ofReal (C₁ * σ ^ (2 + δ)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← hpow]; congr 1; ring
    have hp : 2 / δ < -1 := by
      rw [div_lt_iff_of_neg hδ0]; linarith
    have h2 : ∫⁻ t in Ioi s0, ν {a | t < (ρ a / L) ^ δ}
        ≤ ∫⁻ t in Ioi s0, ENNReal.ofReal (C₁ * t ^ (2/δ)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      have ht1 : s0 < t := ht
      have t0 : 0 < t := by linarith
      set s := t ^ (1/δ) with hs
      have hs0' : 0 < s := Real.rpow_pos_of_pos t0 _
      have hs1 : s ≤ 1 := by
        apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
        exact (div_neg_of_pos_of_neg one_pos hδ0).le
      have hss : s ^ 2 = t ^ (2/δ) := by
        rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul t0.le]; norm_num; ring_nf
      refine (Measure.restrict_le_self _).trans ((measure_mono ?_).trans
        ((hmeas s ⟨hs0', hs1⟩).trans (by rw [hss])))
      intro a ha
      simp only [mem_setOf_eq] at ha ⊢
      have hx : 0 < ρ a / L := div_pos (hpos a) hL
      have : ρ a / L < s := by
        have := Real.rpow_lt_rpow_of_neg t0 ha (show 1/δ < 0 by
          exact div_neg_of_pos_of_neg one_pos hδ0)
        rw [← Real.rpow_mul hx.le] at this
        rwa [mul_one_div_cancel hδ0.ne, Real.rpow_one] at this
      rw [div_lt_iff₀ hL] at this
      exact this.le
    have hint : IntegrableOn (fun t : ℝ => C₁ * t ^ (2/δ)) (Ioi s0) :=
      (integrableOn_Ioi_rpow_of_lt hp hs0pos).const_mul C₁
    have h3 : ∫⁻ t in Ioi s0, ENNReal.ofReal (C₁ * t ^ (2/δ))
        = ENNReal.ofReal (C₁ * (|δ| / (2 + δ)) * σ ^ (2 + δ)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
          mul_nonneg hC (Real.rpow_nonneg (by have : s0 < t := ht; linarith) _))]
      congr 1
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hs0pos, abs_of_neg hδ0]
      have hexp : s0 ^ (2 / δ + 1) = σ ^ (2 + δ) := by
        rw [hs0, ← Real.rpow_mul hσ0.le]; congr 1
        have := hδ0.ne
        field_simp
      rw [hexp]
      have hd0 : δ ≠ 0 := hδ0.ne
      have : 2 / δ + 1 = (2 + δ) / δ := by field_simp
      rw [this]
      have h2d : (2 + δ) ≠ 0 := hd2.ne'
      field_simp
    calc _ ≤ ENNReal.ofReal (C₁ * σ ^ (2 + δ)) + ENNReal.ofReal (C₁ * (|δ| / (2 + δ)) * σ ^ (2 + δ)) :=
          add_le_add h1 (h2.trans h3.le)
      _ = _ := by
        have hq : 0 ≤ σ ^ (2 + δ) := Real.rpow_nonneg hσ0.le _
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
  have hnn : 0 ≤ C₁ * (1 + |δ| / (2 + δ)) * σ ^ (2 + δ) :=
    mul_nonneg (mul_nonneg hC (by positivity)) (Real.rpow_nonneg hσ0.le _)
  rw [← hν] at *
  have hint : ∫ x in A, (ρ x / L) ^ δ ∂μ = (∫⁻ x, ENNReal.ofReal ((ρ x / L) ^ δ) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hw0) hw.aestronglyMeasurable
  rw [hint]
  exact ENNReal.toReal_le_of_le_ofReal hnn hlint

/-- **Lemma (`normVol` is a probability measure).** The Riemannian volume of the compact manifold is
finite and positive. Proof: finiteness from compactness (`IsCompact.measure_lt_top` with the
volume locally finite, Tau Ceti `riemannianVolume` API); positivity: the volume of a nonempty open set
(a chart domain) is positive; then `(vol univ)⁻¹ • vol` has total mass `1`.
(library lookup). -/
theorem normVol_isProbability (D : G2Datum) : IsProbabilityMeasure (normVol D) := by
  have : Nonempty (TauCeti.WithMetric (formMetric D)) :=
    ⟨TauCeti.WithMetric.toWithMetric (formMetric D) (Classical.choice (inferInstance : Nonempty D.M))⟩
  have : (TauCeti.riemannianVolume 𝓘(ℝ, E7) (TauCeti.WithMetric (formMetric D))).IsOpenPosMeasure :=
    TauCeti.isOpenPosMeasure_riemannianVolume (I := 𝓘(ℝ, E7)) (M := TauCeti.WithMetric (formMetric D))
  have hpos : TauCeti.riemannianVolume 𝓘(ℝ, E7) (TauCeti.WithMetric (formMetric D)) univ ≠ 0 :=
    (isOpen_univ.measure_pos _ univ_nonempty).ne'
  have hfin : TauCeti.riemannianVolume 𝓘(ℝ, E7) (TauCeti.WithMetric (formMetric D)) univ ≠ (⊤ : ℝ≥0∞) :=
    (isCompact_univ.measure_lt_top).ne
  constructor
  unfold normVol
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hpos hfin

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- **Lemma (domination and integrability).** For each `a` there is `C` with
`|w(x_n)⁻¹ ⟨η_n, κ_a⟩_{g}(z)| ≤ C w_δ(z)` for all `n`, `z`, the integrand is `normVol`-integrable and
`w_δ` is `normVol`-integrable. Proof: `|η(z)|_g ≤ C' w(z)` (`weightedSupNorm_le_weightedNorm`,
`F.bound`), `|κ_a(z)|_g ≤ C' C₁` (`H.kernel.C₁` with `δ = 0`), `|inner3φ ω η κ| ≤ formNorm ω η ·
formNorm ω κ` up to a constant (Cauchy–Schwarz for `altInner3` and norm equivalence on `Alt 3`),
`w(x)⁻¹ ≤ 1` (`w_inv_le_one`); integrability: continuous (or bounded measurable) functions on a
compact space with finite measure; `w_δ` bounded since `ρ ≥ g_s > 0`. -/
theorem flat_kernel_dominated (H : L2Hyps D α δ) {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (F : ContraForms H i x) (a : Fin 7) :
    ∃ C : ℝ, ∀ n,
      (∀ z : TauCeti.WithMetric (formMetric (D (i n))),
        |((D (i n)).w δ (x n))⁻¹ * inner3φ ((D (i n)).φ z.ofWithMetric) (F.η n z.ofWithMetric)
          (H.κ (i n) a z.ofWithMetric)| ≤ C * (D (i n)).w δ z.ofWithMetric) ∧
      Integrable (fun z : TauCeti.WithMetric (formMetric (D (i n))) =>
        ((D (i n)).w δ (x n))⁻¹ * inner3φ ((D (i n)).φ z.ofWithMetric) (F.η n z.ofWithMetric)
          (H.κ (i n) a z.ofWithMetric)) (normVol (D (i n))) ∧
      Integrable (fun z : TauCeti.WithMetric (formMetric (D (i n))) =>
        (D (i n)).w δ z.ofWithMetric) (normVol (D (i n))) := by
  obtain ⟨C₁, hC₁, hκ, -, -⟩ := H.kernel.C₁
  have hc₀ := H.G.c₀_pos
  have hC₀ : 0 ≤ H.G.C₀ := by
    -- C₀ > 0 as soon as the manifold has a point
    exact (ScaleAtlas.C₀_pos (H.G.atlas 0) hc₀ (Classical.choice (inferInstance : Nonempty (D 0).M))).le
  set Kη : ℝ := H.G.C₀ ^ (((3 : ℕ) : ℝ) / 2) * 1 with hKη
  set Kκ : ℝ := H.G.C₀ ^ (((3 : ℕ) : ℝ) / 2) * C₁ with hKκ
  have hKη0 : 0 ≤ Kη := by rw [hKη]; positivity
  have hKκ0 : 0 ≤ Kκ := by rw [hKκ]; positivity
  have hpt : ∀ n (zz : (D (i n)).M),
      |((D (i n)).w δ (x n))⁻¹ * inner3φ ((D (i n)).φ zz) (F.η n zz) (H.κ (i n) a zz)| ≤
        343 / 6 * (Kη * Kκ) * (D (i n)).w δ zz := by
    intro n zz
    have hLb : 0 < (D (i n)).Lb := (D (i n)).gs_pos.trans ((D (i n)).gs_lt.trans (D (i n)).LT_lt)
    have hwz : 0 < (D (i n)).w δ zz := Real.rpow_pos_of_pos (div_pos ((D (i n)).ρ_pos zz) hLb) _
    have hinv0 : 0 ≤ ((D (i n)).w δ (x n))⁻¹ :=
      inv_nonneg.2 (Real.rpow_nonneg (div_nonneg ((D (i n)).ρ_pos _).le hLb.le) _)
    have hinv1 : ((D (i n)).w δ (x n))⁻¹ ≤ 1 := w_inv_le_one (D (i n)) H.hδ0.le (x n)
    have h1 := (H.G.atlas (i n)).bk_pointwise hc₀ 1 δ 1 zero_le_one (F.η n)
      (by simpa using F.bound n) zz
    have h2 := (H.G.atlas (i n)).bk_pointwise hc₀ 1 0 C₁ hC₁ (H.κ (i n) a) (hκ (i n) a) zz
    have hw0 : (D (i n)).w 0 zz = 1 := by simp [G2Datum.w]
    rw [hw0, mul_one] at h2
    have h3 := bk_inner3φ_abs_le ((D (i n)).φ zz) (F.η n zz) (H.κ (i n) a zz)
    have hN1 : 0 ≤ formNorm ((D (i n)).φ zz) (F.η n zz) := norm_nonneg _
    have hN2 : 0 ≤ formNorm ((D (i n)).φ zz) (H.κ (i n) a zz) := norm_nonneg _
    rw [abs_mul, abs_of_nonneg hinv0]
    have h4 : |inner3φ ((D (i n)).φ zz) (F.η n zz) (H.κ (i n) a zz)| ≤
        343 / 6 * (Kη * Kκ) * (D (i n)).w δ zz := by
      refine h3.trans ?_
      have h1' : formNorm ((D (i n)).φ zz) (F.η n zz) ≤ Kη * (D (i n)).w δ zz := by
        rw [hKη]; simpa [mul_assoc] using h1
      have h2' : formNorm ((D (i n)).φ zz) (H.κ (i n) a zz) ≤ Kκ := by rw [hKκ]; exact h2
      have := mul_le_mul h1' h2' hN2 (mul_nonneg hKη0 hwz.le)
      nlinarith
    have hC : 0 ≤ 343 / 6 * (Kη * Kκ) * (D (i n)).w δ zz := by positivity
    calc ((D (i n)).w δ (x n))⁻¹ * |inner3φ ((D (i n)).φ zz) (F.η n zz) (H.κ (i n) a zz)|
        ≤ 1 * (343 / 6 * (Kη * Kκ) * (D (i n)).w δ zz) := mul_le_mul hinv1 h4 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine ⟨343 / 6 * (Kη * Kκ), fun n => ⟨fun z => hpt n _, ?_, ?_⟩⟩
  · have hc : Continuous (fun y : (D (i n)).M => ((D (i n)).w δ (x n))⁻¹ *
        inner3φ ((D (i n)).φ y) (F.η n y) (H.κ (i n) a y)) :=
      continuous_const.mul (bk_continuous_inner (D (i n)) (F.η n) (H.κ (i n) a)
        ((F.smooth n).of_le (by simp)) ((H.kernel.smooth (i n) a).of_le (by simp)))
    have hc' := hc.comp (TauCeti.WithMetric.homeomorph (formMetric (D (i n)))).continuous
    exact hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · have hLb : 0 < (D (i n)).Lb := (D (i n)).gs_pos.trans ((D (i n)).gs_lt.trans (D (i n)).LT_lt)
    have hc : Continuous (fun y : (D (i n)).M => (D (i n)).w δ y) := by
      unfold G2Datum.w
      refine Continuous.rpow_const ?_ (fun y => Or.inl (div_pos ((D (i n)).ρ_pos y) hLb).ne')
      unfold G2Datum.ρ
      exact (((D (i n)).r_cont.max continuous_const).min continuous_const).div_const _
    have hc' := hc.comp (TauCeti.WithMetric.homeomorph (formMetric (D (i n)))).continuous
    exact hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `d∞ ≤ dist(·, L)` (the cap only decreases it). -/
theorem bk_dInf_le (m : FlatModel) (p : E7) : m.dInf p ≤ infDist p m.L := by
  unfold FlatModel.dInf
  split
  · exact le_rfl
  · exact min_le_left _ _

/-- **Lemma (uniform convergence away from the small set).** Capped flat sequence,
limit `u ≡ c` off `L`: for `σ ∈ (0,1]`, `w(x_n)⁻¹⟨η_n, κ_a⟩_g → ⟨c, kb_a⟩_{φ₀}` uniformly on
`{ρ ≥ σL_b}` along `φs`. Proof: (K) of `S.charts` (capped; `K σ ≤ R_n` eventually) covers
`{ρ ≥ σL_b}` by `Ψ_v(B(v, rad v/2))`, `‖v‖ ≤ Kσ`; there `dInf_n(p) ≥ σ − e_n` (since `ρ(x) ≤ L_b`),
so `p` lies eventually in the compact `{‖p‖ ≤ Kσ + 1, dist(p, L) ≥ σ/2} ⊆ Lᶜ` (`hdist`, capped
`dInf ≤ dist`); at `z = Ψ_v p`: `w(x)⁻¹ inner3φ (φ z) (η z) (κ_a z) = inner3φ (s⁻³Ψ^*φ (p))
(rescRead … p) (s⁻³Ψ^*κ_a (p))` (naturality of `inner3φ` under pull-back by the invertible
`mfderiv Ψ_v p` and homogeneity: `csn_inner3φ_pullAlt`, `csn_inner3φ_smul_*`), and the three arguments
converge uniformly to `φ₀`, `c`, `kb a` ((B1'), `FlatReadConv` with `hc`, (K)); `inner3φ` is continuous
near positive forms. -/
theorem flat_kernel_uniform (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (F : ContraForms H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {L : Set E7} (hL : IsClosed L) {u : TauCeti.RoughForm 𝓘₇ E7 ℝ 3}
    (hconv : FlatReadConv S F φs L u)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop)
    (hcap : ∀ n, (S.m n).cap.isSome) (c : Alt 3) (hc : ∀ p ∈ Lᶜ, atPoint u p = c) (a : Fin 7) :
    ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ z : TauCeti.WithMetric (formMetric (D (i (φs n)))),
        σ * (D (i (φs n))).Lb ≤ (D (i (φs n))).ρ z.ofWithMetric →
        |((D (i (φs n))).w δ (x (φs n)))⁻¹ * inner3φ ((D (i (φs n))).φ z.ofWithMetric)
            (F.η (φs n) z.ofWithMetric) (H.κ (i (φs n)) a z.ofWithMetric) -
          inner3φ stdPhi c (H.kb a)| ≤ ε := by
  intro σ hσ ε hε
  obtain ⟨d, hd0, hd⟩ := bk_cont_inner c (H.kb a) hε
  have hσ0 : 0 < σ := hσ.1
  set Kσ : ℝ := |H.K σ| * max S.Dm 1 with hKσ
  set Kc : Set E7 := closedBall 0 (Kσ + 1) ∩ {p | σ / 4 ≤ infDist p L} with hKc
  have hKcc : IsCompact Kc :=
    (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (continuous_infDist_pt L))
  have hKcL : Kc ⊆ Lᶜ := fun p hp hpL => by
    have := hp.2
    rw [mem_setOf_eq, infDist_zero_of_mem hpL] at this
    linarith
  have hRtend := S.hR.comp hφs.tendsto_atTop
  have e1 : ∀ᶠ n in atTop, max Kσ 1 ≤ S.R (φs n) := hRtend.eventually (eventually_ge_atTop _)
  have e2 : ∀ᶠ n in atTop, S.e (φs n) < min (σ / 2) d :=
    (S.he.comp hφs.tendsto_atTop).eventually (gt_mem_nhds (lt_min (half_pos hσ0) hd0))
  have hdist' := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1
    (tendstoLocallyUniformlyOn_univ.2 hdist) (closedBall 0 (Kσ + 1)) (subset_univ _)
    (isCompact_closedBall _ _)
  have e3 : ∀ᶠ n in atTop, ∀ p ∈ closedBall (0 : E7) (Kσ + 1),
      dist (infDist p L) (infDist p (S.m (φs n)).L) < σ / 4 :=
    Metric.tendstoUniformlyOn_iff.1 hdist' (σ / 4) (by positivity)
  have e4 := hconv Kc hKcc hKcL (d / 2) (half_pos hd0)
  filter_upwards [e1, e2, e3, e4] with n hR he hdn hread
  intro z hz
  obtain ⟨hsm, hB1, h0, hB3, hB4, hK⟩ := S.charts (φs n)
  obtain ⟨hκk, hcov⟩ := hK (hcap (φs n))
  obtain ⟨dc, hdc⟩ := Option.isSome_iff_exists.1 (hcap (φs n))
  have hdm : dc ∈ (S.m (φs n)).cap := Option.mem_def.2 hdc
  have hd1 : 1 ≤ dc := (S.m (φs n)).cap_ge dc hdm
  have hdD : dc ≤ S.Dm := ((S.good (φs n)).2.1 dc hdm).1
  have hKd : H.K σ * dc ≤ Kσ :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (hdD.trans (le_max_left _ _)) (abs_nonneg _))
  have hRK : H.K σ * dc ≤ S.R (φs n) := hKd.trans ((le_max_left _ _).trans hR)
  obtain ⟨v, hv, hvK0, hzv⟩ := hcov dc hdm σ hσ hRK z.ofWithMetric hz
  have hvK : ‖v‖ ≤ Kσ := hvK0.trans hKd
  obtain ⟨p, hp, hpz⟩ := hzv
  have hrad0 : 0 ≤ (S.m (φs n)).rad v := by
    unfold FlatModel.rad
    exact le_min zero_le_one (by have := infDist_nonneg (x := v) (s := (S.m (φs n)).L); linarith)
  have hrad1 : (S.m (φs n)).rad v ≤ 1 := min_le_left _ _
  have hp' : p ∈ ball v ((S.m (φs n)).rad v) := ball_subset_ball (half_le_self hrad0) hp
  have hLb : 0 < (D (i (φs n))).Lb :=
    (D (i (φs n))).gs_pos.trans ((D (i (φs n))).gs_lt.trans (D (i (φs n))).LT_lt)
  obtain ⟨hb1, hb2⟩ := hB1 v hv
  have hρx := csAux_rho_pos (D (i (φs n))) (x (φs n))
  have hdI : σ / 2 ≤ (S.m (φs n)).dInf p := by
    have h1 := hb2 p hp'
    rw [hpz] at h1
    have h2 : σ ≤ (D (i (φs n))).ρ z.ofWithMetric / (D (i (φs n))).ρ (x (φs n)) := by
      rw [le_div_iff₀ hρx]
      have := (D (i (φs n))).ρ_le_Lb (x (φs n))
      nlinarith
    have h3 := abs_le.1 h1
    have := lt_min_iff.1 he
    linarith [this.1]
  have hpK : p ∈ closedBall (0 : E7) (Kσ + 1) := by
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖p - v‖ ≤ 1 / 2 := by
      have := mem_ball_iff_norm.1 hp
      linarith
    have h2 : ‖v‖ ≤ Kσ := hvK
    calc ‖p‖ = ‖v + (p - v)‖ := by simp
      _ ≤ ‖v‖ + ‖p - v‖ := norm_add_le _ _
      _ ≤ Kσ + 1 := by linarith
  have hpKc : p ∈ Kc := by
    refine ⟨hpK, ?_⟩
    have h1 := hdn p hpK
    rw [Real.dist_eq] at h1
    have h2 := (bk_dInf_le (S.m (φs n)) p)
    have h3 := (abs_lt.1 h1).1
    show σ / 4 ≤ infDist p L
    linarith
  obtain ⟨hr1, -⟩ := hread v hv p ⟨hp, hpKc⟩
  rw [hc p (hKcL hpKc)] at hr1
  have hek := lt_min_iff.1 he
  have ha1 := bk_norm_le_holder 1 α (ball v ((S.m (φs n)).rad v))
    (fun q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 • chartReading (S.Ψ (φs n) v) (D (i (φs n))).φ q - stdPhi)
    hp' hb1
  have ha3 := bk_norm_le_holder 1 0 (ball v ((S.m (φs n)).rad v))
    (fun q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 • chartReading (S.Ψ (φs n) v) (H.κ (i (φs n)) a) q - H.kb a)
    hp' (hκk v hv a)
  have hmax : max (S.e (φs n)) 0 < d := max_lt hek.2 hd0
  have := bk_pointwise_conv (D (i (φs n))) δ (x (φs n)) (S.Ψ (φs n) v) p (F.η (φs n))
    (H.κ (i (φs n)) a) c (H.kb a) hd (ha1.trans_lt hmax)
    (hr1.trans_lt (half_lt_self hd0)) (ha3.trans_lt hmax)
  rw [hpz] at this
  exact this.le

end Existence
end EinsteinSmallDiameter
