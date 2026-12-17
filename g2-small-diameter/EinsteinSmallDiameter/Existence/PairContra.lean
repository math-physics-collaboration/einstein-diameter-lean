import EinsteinSmallDiameter.Existence.PairChartSystem
import EinsteinSmallDiameter.Existence.BlowupEg
import EinsteinSmallDiameter.Existence.BlowupReadingsAuxC7
import EinsteinSmallDiameter.Existence.PairContraAux1

/-!
# The contradiction sequence of the uniform estimate for the gauge pairs `(V,u)`

Its ingredient, the local scaled estimate for
pairs, is `lem_localscaled_pair` (`PairChartSystem.lean`), chained with the degree-general
`half_full_core` (`k = 1` for `V♭`, `k = 0` for `u`) in `ued_chain_pair`.

Main statement: `Eg_contra_seq'` (a copy of `ED_contra_seq`, `UniformEstimates.lean`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- **Chain of the local estimates for pairs.**
There is `K ≥ 1` with, for large `i` and every `C¹` pair with finite norms,
`‖V♭‖_{C^{1,α}_δ} + ‖u‖_{C^{1,α}_δ} ≤ K (‖𝔻(V,u)‖ + ‖d*V♭‖ + ‖V♭‖_{C^0_δ} + ‖u‖_{C^0_δ})`. -/
theorem ued_chain_pair (H : L2Hyps D α δ) : ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ᶠ i in atTop,
    ∀ (V : (x : (D i).M) → TangentSpace 𝓘₇ x) (u : (D i).M → ℝ),
      TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ (D i).φ V) → ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u →
      (H.G.atlas i).weightedNorm 1 δ 0 (flatφ (D i).φ V) ≠ ⊤ →
      (H.G.atlas i).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) ≠ ⊤ →
      (H.G.atlas i).weightedNorm 1 δ 0 (flatφ (D i).φ V) +
          (H.G.atlas i).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) ≤
        K * ((H.G.atlas i).weightedNorm 0 δ 1 (diracForm (D i).φ V u) +
          (H.G.atlas i).weightedNorm 0 δ 1
            (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 (D i).φ (flatφ (D i).φ V))) +
          ScaleAtlas.weightedSupNorm (D i) δ (flatφ (D i).φ V) +
          ScaleAtlas.weightedSupNorm (D i) δ (TauCeti.RoughForm.ofFunction 𝓘₇ u)) := by
  obtain ⟨C₁, hC₁⟩ := lem_localscaled_pair H.hα H.hα1 H.G.c₀_pos H.G.c₀_lt_one (C₀ := H.G.C₀)
  obtain ⟨C₂, hC₂⟩ := half_full_core H (k := 1) 1 0 le_rfl
  obtain ⟨C₃, hC₃⟩ := half_full_core H (k := 0) 1 0 le_rfl
  refine ⟨(C₂ + C₃) * C₁ + 1, le_add_self, Filter.Eventually.of_forall ?_⟩
  intro i V u hV hu hfV hfu
  have hu' : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u) :=
    TauCeti.isSmoothForm_ofFunction_iff.2 hu
  have h1 := hC₁ (D i) (H.G.atlas i) δ ⟨H.hδ.le, H.hδ0.le⟩ V u hV hu hfV hfu
  have h2 := hC₂ i (flatφ (D i).φ V) hV
  have h3 := hC₃ i (TauCeti.RoughForm.ofFunction 𝓘₇ u) hu'
  simp only [Nat.cast_zero] at h2 h3
  set a := (H.G.atlas i).weightedNormOn (H.G.c₀ / 2) 1 δ 0 (flatφ (D i).φ V)
  set b := (H.G.atlas i).weightedNormOn (H.G.c₀ / 2) 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u)
  set R := (H.G.atlas i).weightedNorm 0 δ 1 (diracForm (D i).φ V u) +
          (H.G.atlas i).weightedNorm 0 δ 1
            (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 (D i).φ (flatφ (D i).φ V))) +
          ScaleAtlas.weightedSupNorm (D i) δ (flatφ (D i).φ V) +
          ScaleAtlas.weightedSupNorm (D i) δ (TauCeti.RoughForm.ofFunction 𝓘₇ u)
  calc _ ≤ (C₂ : ℝ≥0∞) * a + (C₃ : ℝ≥0∞) * b := add_le_add h2 h3
    _ ≤ ((C₂ + C₃ : ℝ≥0) : ℝ≥0∞) * (a + b) := by
        rw [ENNReal.coe_add, add_mul, mul_add, mul_add]
        exact add_le_add le_self_add le_add_self
    _ ≤ ((C₂ + C₃ : ℝ≥0) : ℝ≥0∞) * ((C₁ : ℝ≥0∞) * R) := by gcongr
    _ = (((C₂ + C₃) * C₁ : ℝ≥0) : ℝ≥0∞) * R := by rw [ENNReal.coe_mul, mul_assoc]
    _ ≤ _ := by gcongr; exact_mod_cast le_self_add

/-- **Lemma (contradiction sequence of the uniform estimate for the gauge pairs `(V,u)`).** Proof: copy of `ED_contra_seq` (`UniformEstimates.lean`) with
`ued_chain_pair` in place of `ued_chain`: extract `i n` (`Filter.extraction_forall_of_frequently`) and
pairs with `N := ‖V♭‖ + ‖u‖ = 1` after normalisation by `N` (all maps linear: `flatφ_smul`,
`diracForm` linear in `(V,u)` (`muGen` through `mextDeriv`), `codiff1` linear, `intU` linear;
`weightedNorm`, `weightedSupNorm` absolutely homogeneous) and right side `< 1/(n+1)`; then
`ued_chain_pair` forces `weightedSupNorm V♭ + weightedSupNorm u ≥ 1/(2K)` eventually, hence a point
with `w⁻¹ (formNorm(V♭) + |u|) ≥ 1/(4K)` (`formNorm (φ x) (ofFunction u x) = |u x|`: `formNorm` of a
0-form is its absolute value). -/
theorem Eg_contra_seq' (H : L2Hyps D α δ)
    (hfail : ¬ ∃ C : ℝ≥0, ∀ᶠ i in atTop, ∀ (V : (x : (D i).M) → TangentSpace 𝓘₇ x)
      (u : (D i).M → ℝ),
      TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ (D i).φ V) →
      ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u →
      (H.G.atlas i).weightedNorm 1 δ 0 (flatφ (D i).φ V) ≠ ⊤ →
      (H.G.atlas i).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) ≠ ⊤ →
      (H.G.atlas i).weightedNorm 1 δ 0 (flatφ (D i).φ V) +
          (H.G.atlas i).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) ≤
        C * ((H.G.atlas i).weightedNorm 0 δ 1 (diracForm (D i).φ V u) +
          (H.G.atlas i).weightedNorm 0 δ 1
            (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 (D i).φ (flatφ (D i).φ V))) +
          ENNReal.ofReal |(D i).intU u|)) :
    ∃ (i : ℕ → ℕ) (x : ∀ n, (D (i n)).M), Tendsto i atTop atTop ∧ Nonempty (ContraPairs H i x) := by
  obtain ⟨K, hK1, hKev⟩ := ued_chain_pair H
  have hfreq : ∀ C : ℝ≥0, ∃ᶠ i in atTop, ∃ (V : (x : (D i).M) → TangentSpace 𝓘₇ x) (u : (D i).M → ℝ),
      TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ (D i).φ V) ∧ ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u ∧
      (H.G.atlas i).weightedNorm 1 δ 0 (flatφ (D i).φ V) ≠ ⊤ ∧
      (H.G.atlas i).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) ≠ ⊤ ∧
      (C : ℝ≥0∞) * ((H.G.atlas i).weightedNorm 0 δ 1 (diracForm (D i).φ V u) +
          (H.G.atlas i).weightedNorm 0 δ 1
            (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 (D i).φ (flatφ (D i).φ V))) +
          ENNReal.ofReal |(D i).intU u|) <
        (H.G.atlas i).weightedNorm 1 δ 0 (flatφ (D i).φ V) +
          (H.G.atlas i).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) := by
    intro C hC
    apply hfail
    refine ⟨C, ?_⟩
    filter_upwards [hC] with i hi V u h1 h2 h3 h4
    by_contra h5
    exact hi ⟨V, u, h1, h2, h3, h4, not_le.1 h5⟩
  set Cn : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1) * (2 * K) with hCn
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_forall_of_frequently
    (P := fun n i => (∃ (V : (x : (D i).M) → TangentSpace 𝓘₇ x) (u : (D i).M → ℝ),
      TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ (D i).φ V) ∧ ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u ∧
      (H.G.atlas i).weightedNorm 1 δ 0 (flatφ (D i).φ V) ≠ ⊤ ∧
      (H.G.atlas i).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) ≠ ⊤ ∧
      (Cn n : ℝ≥0∞) * ((H.G.atlas i).weightedNorm 0 δ 1 (diracForm (D i).φ V u) +
          (H.G.atlas i).weightedNorm 0 δ 1
            (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 (D i).φ (flatφ (D i).φ V))) +
          ENNReal.ofReal |(D i).intU u|) <
        (H.G.atlas i).weightedNorm 1 δ 0 (flatφ (D i).φ V) +
          (H.G.atlas i).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) ∧
      ∀ (V : (x : (D i).M) → TangentSpace 𝓘₇ x) (u : (D i).M → ℝ),
      TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ (D i).φ V) → ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u →
      (H.G.atlas i).weightedNorm 1 δ 0 (flatφ (D i).φ V) ≠ ⊤ →
      (H.G.atlas i).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) ≠ ⊤ →
      (H.G.atlas i).weightedNorm 1 δ 0 (flatφ (D i).φ V) +
          (H.G.atlas i).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) ≤
        K * ((H.G.atlas i).weightedNorm 0 δ 1 (diracForm (D i).φ V u) +
          (H.G.atlas i).weightedNorm 0 δ 1
            (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 (D i).φ (flatφ (D i).φ V))) +
          ScaleAtlas.weightedSupNorm (D i) δ (flatφ (D i).φ V) +
          ScaleAtlas.weightedSupNorm (D i) δ (TauCeti.RoughForm.ofFunction 𝓘₇ u)))
    (fun n => (hfreq (Cn n)).and_eventually hKev)
  choose V0 u0 h0sV h0su h0f1 h0f2 h0lt using fun n => (hφP n).1
  have hchain := fun n => (hφP n).2
  -- notation
  let Nn : ∀ n, ℝ≥0∞ := fun n => (H.G.atlas (φ n)).weightedNorm 1 δ 0 (flatφ (D (φ n)).φ (V0 n)) +
    (H.G.atlas (φ n)).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (u0 n))
  have hNf : ∀ n, Nn n ≠ ⊤ := fun n => ENNReal.add_ne_top.2 ⟨h0f1 n, h0f2 n⟩
  have hN0pos : ∀ n, Nn n ≠ 0 := fun n h => by
    have := h0lt n; change _ < Nn n at this; rw [h] at this; exact not_lt_zero this
  set N0 : ℕ → ℝ := fun n => (Nn n).toReal with hN0def
  have hN0 : ∀ n, 0 < N0 n := fun n => ENNReal.toReal_pos (hN0pos n) (hNf n)
  have hcpos : ∀ n, 0 < (N0 n)⁻¹ := fun n => inv_pos.2 (hN0 n)
  have hdata := fun n => pce_scale_data H (φ n) (V0 n) (u0 n) (h0sV n) (h0su n) (N0 n)⁻¹ (hcpos n)
  have hcN : ∀ n, ENNReal.ofReal (N0 n)⁻¹ * Nn n = 1 := by
    intro n
    conv_lhs => rw [← ENNReal.ofReal_toReal (hNf n)]
    rw [← ENNReal.ofReal_mul (hcpos n).le]
    rw [show (N0 n)⁻¹ * (Nn n).toReal = 1 from inv_mul_cancel₀ (hN0 n).ne']
    simp
  obtain ⟨V, hV⟩ : ∃ V : ∀ n, (x : (D (φ n)).M) → TangentSpace 𝓘₇ x,
      ∀ n, V n = fun x => (N0 n)⁻¹ • V0 n x := ⟨fun n x => (N0 n)⁻¹ • V0 n x, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ∀ n, (D (φ n)).M → ℝ, ∀ n, u n = fun x => (N0 n)⁻¹ * u0 n x :=
    ⟨fun n x => (N0 n)⁻¹ * u0 n x, fun _ => rfl⟩
  have hsV : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ (D (φ n)).φ (V n)) := fun n => by
    rw [hV]; exact (hdata n).1
  have hsu : ∀ n, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 (u n) := fun n => by
    rw [hu]; exact (hdata n).2.1
  have hN1 : ∀ n, (H.G.atlas (φ n)).weightedNorm 1 δ 0 (flatφ (D (φ n)).φ (V n)) +
      (H.G.atlas (φ n)).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (u n)) = 1 := fun n => by
    rw [hV, hu, (hdata n).2.2.1, (hdata n).2.2.2.1, ← mul_add]
    exact hcN n
  set R0 : ∀ n, ℝ≥0∞ := fun n => (H.G.atlas (φ n)).weightedNorm 0 δ 1 (diracForm (D (φ n)).φ (V0 n) (u0 n)) +
    (H.G.atlas (φ n)).weightedNorm 0 δ 1
      (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 (D (φ n)).φ (flatφ (D (φ n)).φ (V0 n)))) with hR0
  set R : ∀ n, ℝ≥0∞ := fun n => (H.G.atlas (φ n)).weightedNorm 0 δ 1 (diracForm (D (φ n)).φ (V n) (u n)) +
    (H.G.atlas (φ n)).weightedNorm 0 δ 1
      (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 (D (φ n)).φ (flatφ (D (φ n)).φ (V n)))) with hR
  have hRs : ∀ n, R n = ENNReal.ofReal (N0 n)⁻¹ * R0 n := fun n => by
    simp only [hR, hR0]
    rw [hV, hu, (hdata n).2.2.2.2.1, (hdata n).2.2.2.2.2.1, mul_add]
  have hIs : ∀ n, ENNReal.ofReal |(D (φ n)).intU (u n)| =
      ENNReal.ofReal (N0 n)⁻¹ * ENNReal.ofReal |(D (φ n)).intU (u0 n)| := fun n => by
    rw [hu, (hdata n).2.2.2.2.2.2, ENNReal.ofReal_mul (hcpos n).le]
  have hlt1 : ∀ n, (Cn n : ℝ≥0∞) * (R n + ENNReal.ofReal |(D (φ n)).intU (u n)|) < 1 := by
    intro n
    rw [hRs n, hIs n]
    have h1 := h0lt n
    change (Cn n : ℝ≥0∞) * (R0 n + _) < Nn n at h1
    calc (Cn n : ℝ≥0∞) * (ENNReal.ofReal (N0 n)⁻¹ * R0 n +
          ENNReal.ofReal (N0 n)⁻¹ * ENNReal.ofReal |(D (φ n)).intU (u0 n)|)
        = ((Cn n : ℝ≥0∞) * (R0 n + ENNReal.ofReal |(D (φ n)).intU (u0 n)|)) *
            ENNReal.ofReal (N0 n)⁻¹ := by ring
      _ < Nn n * ENNReal.ofReal (N0 n)⁻¹ :=
        ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 (hcpos n)).ne' ENNReal.ofReal_ne_top h1
      _ = 1 := by rw [mul_comm]; exact hcN n
  have h2K1 : (1 : ℝ≥0) ≤ 2 * K := le_trans hK1 (le_mul_of_one_le_left zero_le one_le_two)
  have hCn2K : ∀ n : ℕ, ((2 * K : ℝ≥0) : ℝ≥0∞) ≤ (Cn n : ℝ≥0∞) := fun n => by
    have : 2 * K ≤ Cn n := by
      simp only [hCn]
      exact le_mul_of_one_le_left zero_le (by simp)
    exact_mod_cast this
  have hCnn : ∀ n : ℕ, ((n : ℝ≥0∞) + 1) ≤ (Cn n : ℝ≥0∞) := fun n => by
    have : (n : ℝ≥0) + 1 ≤ Cn n := by
      simp only [hCn]
      exact le_mul_of_one_le_right zero_le h2K1
    exact_mod_cast this
  have h_R_lt : ∀ n, ((2 * K : ℝ≥0) : ℝ≥0∞) * R n < 1 := fun n =>
    lt_of_le_of_lt (mul_le_mul' (hCn2K n) le_self_add) (hlt1 n)
  have h_R_le : ∀ n, R n ≤ ((n : ℝ≥0∞) + 1)⁻¹ := fun n => by
    rw [ENNReal.le_inv_iff_mul_le]
    calc R n * ((n : ℝ≥0∞) + 1)
        ≤ (R n + ENNReal.ofReal |(D (φ n)).intU (u n)|) * (Cn n : ℝ≥0∞) :=
          mul_le_mul' le_self_add (hCnn n)
      _ = (Cn n : ℝ≥0∞) * (R n + ENNReal.ofReal |(D (φ n)).intU (u n)|) := mul_comm _ _
      _ ≤ 1 := (hlt1 n).le
  have h_I_le : ∀ n, ENNReal.ofReal |(D (φ n)).intU (u n)| ≤ ((n : ℝ≥0∞) + 1)⁻¹ := fun n => by
    rw [ENNReal.le_inv_iff_mul_le]
    calc ENNReal.ofReal |(D (φ n)).intU (u n)| * ((n : ℝ≥0∞) + 1)
        ≤ (R n + ENNReal.ofReal |(D (φ n)).intU (u n)|) * (Cn n : ℝ≥0∞) :=
          mul_le_mul' le_add_self (hCnn n)
      _ = (Cn n : ℝ≥0∞) * (R n + ENNReal.ofReal |(D (φ n)).intU (u n)|) := mul_comm _ _
      _ ≤ 1 := (hlt1 n).le
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  have hD' : Tendsto R atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun n => zero_le) h_R_le
  have hPi' : Tendsto (fun n => |(D (φ n)).intU (u n)|) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have := ENNReal.toReal_mono (by simp) (h_I_le n)
    rw [ENNReal.toReal_ofReal (abs_nonneg _)] at this
    have h5 : ((n : ℝ≥0∞) + 1).toReal = (n : ℝ) + 1 := by
      rw [ENNReal.toReal_add (by simp) (by simp)]; simp
    rw [ENNReal.toReal_inv, h5] at this
    simpa [one_div] using this
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le one_pos (by exact_mod_cast hK1)
  have hx : ∀ n, ∃ x : (D (φ n)).M, ((K : ℝ) * 8)⁻¹ ≤ ((D (φ n)).w δ x)⁻¹ *
      (formNorm ((D (φ n)).φ x) (flatφ (D (φ n)).φ (V n) x) + |u n x|) := by
    intro n
    by_contra hcon
    push Not at hcon
    have hLb : 0 < (D (φ n)).Lb := (D (φ n)).gs_pos.trans ((D (φ n)).gs_lt.trans (D (φ n)).LT_lt)
    have hw0 : ∀ x, 0 ≤ ((D (φ n)).w δ x)⁻¹ := fun x => by
      rw [ScaleAtlas.w_inv_eq (D := D (φ n))]
      exact Real.rpow_nonneg (div_nonneg ((D (φ n)).ρ_pos x).le hLb.le) _
    have hS1 : ScaleAtlas.weightedSupNorm (D (φ n)) δ (flatφ (D (φ n)).φ (V n)) ≤
        ENNReal.ofReal (((K : ℝ) * 8)⁻¹) :=
      iSup_le fun x => ENNReal.ofReal_le_ofReal
        (le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (hw0 x))
          (hcon x).le)
    have hS0 : ScaleAtlas.weightedSupNorm (D (φ n)) δ (TauCeti.RoughForm.ofFunction 𝓘₇ (u n)) ≤
        ENNReal.ofReal (((K : ℝ) * 8)⁻¹) :=
      iSup_le fun x => ENNReal.ofReal_le_ofReal (by
        erw [bfD_formNorm_ofFunction]
        exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (hw0 x))
          (hcon x).le)
    have h1 := hchain n (V n) (u n) (hsV n) (hsu n)
      (by
        have := hN1 n
        exact fun h => by rw [h] at this; simp at this)
      (by
        have := hN1 n
        exact fun h => by rw [h] at this; simp at this)
    rw [hN1 n] at h1
    have hRfin : R n ≠ ⊤ := ne_top_of_le_ne_top (by simp) (h_R_le n)
    have hS1fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS1
    have hS0fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS0
    have hb : (K : ℝ≥0∞) * (R n + ScaleAtlas.weightedSupNorm (D (φ n)) δ (flatφ (D (φ n)).φ (V n)) +
        ScaleAtlas.weightedSupNorm (D (φ n)) δ (TauCeti.RoughForm.ofFunction 𝓘₇ (u n))) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hRfin, hS1fin⟩, hS0fin⟩)
    have h1' := ENNReal.toReal_mono hb h1
    have h2' := ENNReal.toReal_mono ENNReal.one_ne_top (h_R_lt n).le
    have h3' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS1
    have h4' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS0
    rw [ENNReal.toReal_ofReal (by positivity)] at h3' h4'
    simp only [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hRfin, hS1fin⟩) hS0fin,
      ENNReal.toReal_add hRfin hS1fin, ENNReal.toReal_one,
      ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_ofNat] at h1' h2'
    set r := (R n).toReal
    set s1 := (ScaleAtlas.weightedSupNorm (D (φ n)) δ (flatφ (D (φ n)).φ (V n))).toReal
    set s0 := (ScaleAtlas.weightedSupNorm (D (φ n)) δ (TauCeti.RoughForm.ofFunction 𝓘₇ (u n))).toReal
    have hKs : (K : ℝ) * s1 ≤ 1 / 8 := by
      calc (K : ℝ) * s1 ≤ K * (((K : ℝ) * 8)⁻¹) := mul_le_mul_of_nonneg_left h3' hKpos.le
        _ = 1 / 8 := by field_simp
    have hKs0 : (K : ℝ) * s0 ≤ 1 / 8 := by
      calc (K : ℝ) * s0 ≤ K * (((K : ℝ) * 8)⁻¹) := mul_le_mul_of_nonneg_left h4' hKpos.le
        _ = 1 / 8 := by field_simp
    nlinarith
  choose x hx using hx
  exact ⟨φ, x, hφ.tendsto_atTop, ⟨ContraPairs.mk V u hsV hsu (fun n => (hN1 n).le) hD' hPi'
    (((K : ℝ) * 8)⁻¹) (by positivity) hx⟩⟩


end Existence
end EinsteinSmallDiameter
