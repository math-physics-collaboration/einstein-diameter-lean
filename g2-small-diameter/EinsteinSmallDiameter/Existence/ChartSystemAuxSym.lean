import EinsteinSmallDiameter.Existence.ChartSystemFactor
import EinsteinSmallDiameter.Existence.DiracSchauder
import EinsteinSmallDiameter.Existence.ThetaSmooth

/-!
# Assembly of `chart_symbol_system` (helper of `ChartSystem.lean`)

`csas_chart_symbol_system` is the statement of `chart_symbol_system`, proved from
`ChartSystemSymbol.lean` (jet formula, linearity, smoothness) and `ChartSystemFactor.lean`
(Dirac factor `symKw`, inverse metric `symGw`). Coordinates `cf₀, cg₀`.
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "V35" => EuclideanSpace ℝ (Fin 35)
local notation "W63" => EuclideanSpace ℝ (Fin 63)

open Classical in
/-- The symbol `A_j(w) = cg₀ ∘ σ_w(eʲ) ∘ cf₀⁻¹` as a continuous linear map (zero off positive forms). -/
noncomputable def csasA (w : Alt 3) (j : Fin 7) : V35 →L[ℝ] W63 :=
  if h : IsPositive w then
    (cg₀ : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63).comp
      ((LinearMap.toContinuousLinearMap ((csym_symDT_linear h j).mk' (csymSymDT w j))).comp
        (cf₀.symm : V35 →L[ℝ] Alt 3))
  else 0

theorem csasA_apply {w : Alt 3} (hw : IsPositive w) (j : Fin 7) (v : V35) :
    csasA w j v = cg₀ (symDT w j (cf₀.symm v)) := by
  simp [csasA, hw]
  rfl

open Classical in
/-- The zero-order symbol `B(w, L) = cg₀ ∘ symBDT ∘ cf₀⁻¹` (zero off positive forms). -/
noncomputable def csasB (w : Alt 3) (L : E7 →L[ℝ] Alt 3) : V35 →L[ℝ] W63 :=
  if h : IsPositive w then
    (cg₀ : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63).comp
      ((LinearMap.toContinuousLinearMap ((csym_symBDT_linear h L).mk' (csymSymBDT w L))).comp
        (cf₀.symm : V35 →L[ℝ] Alt 3))
  else 0

theorem csasB_apply {w : Alt 3} (hw : IsPositive w) (L : E7 →L[ℝ] Alt 3) (v : V35) :
    csasB w L v = cg₀ (symBDT w L (cf₀.symm v)) := by
  simp [csasB, hw]
  rfl

theorem csasA_smooth (j : Fin 7) :
    ContDiffOn ℝ ∞ (fun w => csasA w j) {w | IsPositive w} := by
  rw [contDiffOn_clm_apply]
  intro v
  have h := (cg₀ : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63).contDiff.comp_contDiffOn
    (csym_symDT_smooth j (cf₀.symm v))
  refine h.congr fun w hw => ?_
  rw [csasA_apply hw]
  show cg₀ (csymSymDT w j _) = _
  rw [csym_symDT_eq hw]
  rfl

theorem csasB_smooth :
    ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => csasB q.1 q.2)
      ({w | IsPositive w} ×ˢ univ) := by
  rw [contDiffOn_clm_apply]
  intro v
  have h := (cg₀ : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63).contDiff.comp_contDiffOn
    (csym_symBDT_smooth (cf₀.symm v))
  refine h.congr fun q hq => ?_
  rw [csasB_apply hq.1]
  show cg₀ (csymSymBDT q.1 q.2 _) = _
  rw [csym_symBDT_eq hq.1]
  rfl

/-- **`chart_symbol_system`** (statement of `ChartSystem.lean`). -/
theorem csas_chart_symbol_system :
    ∃ (cf : Alt 3 ≃L[ℝ] V35) (cg : (Alt 4 × Alt 5 × Alt 1) ≃L[ℝ] W63)
      (symA : Alt 3 → Fin 7 → (V35 →L[ℝ] W63)) (symK : Alt 3 → Fin 7 → (W63 →L[ℝ] V35))
      (symG : Alt 3 → Matrix (Fin 7) (Fin 7) ℝ)
      (symB : Alt 3 → (E7 →L[ℝ] Alt 3) → (V35 →L[ℝ] W63)),
      (∀ j, ContDiffOn ℝ ∞ (fun w => symA w j) {w | IsPositive w}) ∧
      (∀ j, ContDiffOn ℝ ∞ (fun w => symK w j) {w | IsPositive w}) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun w => symG w i j) {w | IsPositive w}) ∧
      ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => symB q.1 q.2)
        ({w | IsPositive w} ×ˢ univ) ∧
      (∀ w, IsPositive w → ∀ i j, (symK w i).comp (symA w j) + (symK w j).comp (symA w i) =
        (2 * symG w i j) • ContinuousLinearMap.id ℝ V35) ∧
      (∀ w, IsPositive w → ∀ i j, symG w i j = symG w j i) ∧
      (∀ C : ℝ, ∃ Λ : ℝ, 0 < Λ ∧ ∀ w : Alt 3, IsPositive w →
        (∀ v : E7, C⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C * ‖v‖ ^ 2) →
        (∀ j, ‖symA w j‖ ≤ Λ ∧ ‖symK w j‖ ≤ Λ) ∧
        ∀ ξ : Fin 7 → ℝ, Λ⁻¹ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, symG w i j * ξ i * ξ j ∧
          ∑ i, ∑ j, symG w i j * ξ i * ξ j ≤ Λ * ∑ i, ξ i ^ 2) ∧
      ∀ (U : Set E7) (bg ζ : TauCeti.RoughForm 𝓘₇ E7 ℝ 3), IsOpen U →
        ContDiffOn ℝ 2 (fun p : E7 => atPoint (k := 3) bg p) U → (∀ p ∈ U, IsPositive (atPoint (k := 3) bg p)) →
        ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 3) ζ p) U → ∀ p ∈ U,
        cg (dTComponents bg ζ p) =
          ∑ j, symA (atPoint (k := 3) bg p) j (pd (fun q : EuclideanSpace ℝ (Fin 7) => cf (atPoint (k := 3) ζ (show E7 from q))) j p) +
            symB (atPoint (k := 3) bg p) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p) (cf (atPoint (k := 3) ζ p)) := by
  obtain ⟨hGs, hGsym, hGb⟩ := symGw_props
  refine ⟨cf₀, cg₀, csasA, symKw, symGw, csasB, csasA_smooth, symKw_smooth, hGs, csasB_smooth,
    ?_, hGsym, ?_, ?_⟩
  · intro w hw i j
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    rw [csasA_apply hw, csasA_apply hw]
    exact symKw_factor w hw i j v
  · intro C
    obtain ⟨ΛG, hΛG, hG⟩ := hGb C
    have hK := isCompact_admissible C
    have hsub : {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
        C⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C * ‖v‖ ^ 2} ⊆ {w | IsPositive w} :=
      fun w hw => hw.1
    have hcont : ContinuousOn (fun w : Alt 3 => ∑ j : Fin 7, (‖csasA w j‖ + ‖symKw w j‖))
        {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
          C⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C * ‖v‖ ^ 2} := by
      refine continuousOn_finsetSum _ fun j _ => ?_
      exact ((csasA_smooth j).continuousOn.mono hsub).norm.add
        ((symKw_smooth j).continuousOn.mono hsub).norm
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
    refine ⟨max ΛG (|M| + 1), lt_max_of_lt_left hΛG, fun w hw hm => ?_⟩
    have hmem : w ∈ {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
        C⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C * ‖v‖ ^ 2} := ⟨hw, hm⟩
    have hMw := hM w hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ =>
      add_nonneg (norm_nonneg _) (norm_nonneg _))] at hMw
    refine ⟨fun j => ?_, fun ξ => ?_⟩
    · have hj : ‖csasA w j‖ + ‖symKw w j‖ ≤ ∑ j : Fin 7, (‖csasA w j‖ + ‖symKw w j‖) :=
        Finset.single_le_sum (f := fun j => ‖csasA w j‖ + ‖symKw w j‖)
          (fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ j)
      have h1 : M ≤ |M| := le_abs_self M
      have h2 : |M| + 1 ≤ max ΛG (|M| + 1) := le_max_right _ _
      constructor <;> nlinarith [norm_nonneg (csasA w j), norm_nonneg (symKw w j)]
    · obtain ⟨h1, h2⟩ := hG w hw hm ξ
      have hΛ : ΛG ≤ max ΛG (|M| + 1) := le_max_left _ _
      have hpos : 0 < ΛG := hΛG
      have hs : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      refine ⟨le_trans ?_ h1, le_trans h2 ?_⟩
      · gcongr
      · exact mul_le_mul_of_nonneg_right hΛ hs
  · intro U bg ζ hU hbg hpos hζ p hp
    rw [dTComponents_first_order hU bg ζ hbg hpos hζ hp]
    have hw := hpos p hp
    rw [map_add, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [csasA_apply hw]
      have : pd (fun q : EuclideanSpace ℝ (Fin 7) => cf₀ (atPoint (k := 3) ζ (show E7 from q))) j p =
          cf₀ (fderiv ℝ (fun q : E7 => atPoint (k := 3) ζ q) p (EuclideanSpace.single j 1)) := by
        unfold pd
        have := ContinuousLinearEquiv.comp_fderiv (𝕜 := ℝ) (iso := cf₀)
          (f := fun q : E7 => atPoint (k := 3) ζ q) (x := p)
        exact congrArg (fun L => L (EuclideanSpace.single j 1)) this
      rw [this]
      simp
    · rw [csasB_apply hw]
      simp
end Existence
end EinsteinSmallDiameter
