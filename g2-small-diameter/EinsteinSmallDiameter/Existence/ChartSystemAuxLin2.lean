import EinsteinSmallDiameter.Existence.ChartSystemAuxSym
import EinsteinSmallDiameter.Existence.ChartSystemAuxAdm
import EinsteinSmallDiameter.Existence.ChartSystemAuxLin1
import EinsteinSmallDiameter.Existence.DiracSchauder

/-!
# Linear model system (helper of `ChartSystem.lean`): proof of `model_linear_system`
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "V35" => EuclideanSpace ℝ (Fin 35)
local notation "W63" => EuclideanSpace ℝ (Fin 63)
local notation "R7" => EuclideanSpace ℝ (Fin 7)

theorem cslin_holder_mono {Y : Type*} [NormedAddCommGroup Y] {α : ℝ≥0} {f : E7 → Y} {s : Set E7}
    {C C' : ℝ≥0} (h : HolderOnWith C α f s) (hle : C ≤ C') : HolderOnWith C' α f s := by
  intro x hx y hy
  exact (h x hx y hy).trans (by gcongr)

/-- Lipschitz with real constant gives Hölder with the constant times `max 1 (2c₀)`, bounded by `Λ`. -/
theorem cslin_lip_holder_le {Y : Type*} [NormedAddCommGroup Y] {α : ℝ≥0} (hα : α ≤ 1) {c₀ : ℝ}
    (hc₀ : 0 < c₀) {f : E7 → Y} {Lp Λ : ℝ} (hLp : 0 ≤ Lp) (hΛ : Lp * max 1 (2 * c₀) ≤ Λ)
    (hf : ∀ x ∈ ball (0 : E7) c₀, ∀ y ∈ ball (0 : E7) c₀, ‖f x - f y‖ ≤ Lp * ‖x - y‖) :
    HolderOnWith Λ.toNNReal α f (ball 0 c₀) := by
  have hlip : LipschitzOnWith Lp.toNNReal f (ball 0 c₀) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLp]
    exact hf x hx y hy
  refine cslin_holder_mono (cslin_lip_holder hα hc₀ hlip) ?_
  rw [← Real.toNNReal_mul hLp]
  exact Real.toNNReal_le_toNNReal hΛ

theorem cslin_family {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (cf : Alt 3 ≃L[ℝ] V35) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) {α : ℝ≥0} (hα1 : α ≤ 1)
    (G : Fin 7 → Alt 3 → Y) (hG : ∀ j, ContDiffOn ℝ ∞ (G j) {w | IsPositive w}) :
    ∃ Λf : ℝ, 0 ≤ Λf ∧ ∀ bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3, AdmissibleBg c₀ C₀ α bg → ∀ j,
      (∀ p ∈ ball (0 : E7) c₀, ‖G j (atPoint (k := 3) bg p)‖ ≤ Λf ∧
        ‖fderiv ℝ (fun q : E7 => G j (atPoint (k := 3) bg q)) p‖ ≤ Λf) ∧
      HolderOnWith Λf.toNNReal α (fderiv ℝ (fun q : E7 => G j (atPoint (k := 3) bg q))) (ball 0 c₀) := by
  have hK1 := isCompact_admissible C₀
  have hsub : {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
      C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2} ⊆ {w | IsPositive w} :=
    fun w hw => hw.1
  have hex : ∀ j, ∃ M0 M1 Lc : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧ 0 ≤ Lc ∧
      ∀ (c₀ c : ℝ) (f : E7 → Alt 3), 0 ≤ c → DifferentiableOn ℝ f (ball 0 c₀) →
        (∀ p ∈ ball (0 : E7) c₀, f p ∈ {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
          C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2}) →
        (∀ p ∈ ball (0 : E7) c₀, ‖fderiv ℝ f p‖ ≤ c) →
        (∀ x ∈ ball (0 : E7) c₀, ∀ y ∈ ball (0 : E7) c₀, ‖f x - f y‖ ≤ c * ‖x - y‖) →
        (∀ x ∈ ball (0 : E7) c₀, ∀ y ∈ ball (0 : E7) c₀, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ c * ‖x - y‖) →
        (∀ p ∈ ball (0 : E7) c₀, ‖G j (f p)‖ ≤ M0 ∧ ‖fderiv ℝ (fun q => G j (f q)) p‖ ≤ M1 * c) ∧
        ∀ x ∈ ball (0 : E7) c₀, ∀ y ∈ ball (0 : E7) c₀,
          ‖fderiv ℝ (fun q => G j (f q)) x - fderiv ℝ (fun q => G j (f q)) y‖ ≤
            (Lc * c * c + M1 * c) * ‖x - y‖ :=
    fun j => cslin_comp2 isOpen_setOf_isPositive ((hG j).of_le (by norm_num)) hK1 hsub
  choose M0 M1 Lc h0 h1 h2 hj using hex
  set cc : ℝ := max (max C₀ 0) (‖(cf.symm : V35 →L[ℝ] Alt 3)‖ * (‖(cf : Alt 3 →L[ℝ] V35)‖ * max C₀ 0)) with hcc
  have hcc0 : 0 ≤ cc := (le_max_right C₀ 0).trans (le_max_left _ _)
  set D : ℝ := max 1 (2 * c₀) with hD
  have hD0 : 0 ≤ D := (zero_le_one).trans (le_max_left _ _)
  set term : Fin 7 → ℝ := fun j => M0 j + M1 j * cc + (Lc j * cc * cc + M1 j * cc) * D with hterm
  have hterm0 : ∀ j, 0 ≤ term j := fun j => by
    have := h0 j; have := h1 j; have := h2 j
    simp only [hterm]; positivity
  refine ⟨∑ j, term j, Finset.sum_nonneg fun j _ => hterm0 j, fun bg hadm j => ?_⟩
  have hle : term j ≤ ∑ j, term j :=
    Finset.single_le_sum (f := term) (fun j _ => hterm0 j) (Finset.mem_univ j)
  obtain ⟨hB, hL0, hL1⟩ := csnl_adm_lip cf hadm
  have hd : DifferentiableOn ℝ (fun q : E7 => atPoint (k := 3) bg q) (ball 0 c₀) :=
    hadm.smooth.differentiableOn (by simp)
  obtain ⟨hb1, hl⟩ := hj j c₀ cc (fun q : E7 => atPoint (k := 3) bg q) hcc0 hd
    (fun p hp => ⟨hadm.pos p hp, hadm.metric p hp⟩)
    (fun p hp => (hB p hp).2.trans (le_max_left _ _))
    (fun x hx y hy => (hL0 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (fun x hx y hy => (hL1 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  have hM0 := h0 j
  have hM1 := h1 j
  have hLc := h2 j
  refine ⟨fun p hp => ⟨(hb1 p hp).1.trans ?_, (hb1 p hp).2.trans ?_⟩, ?_⟩
  · refine le_trans ?_ hle
    simp only [hterm]; nlinarith [mul_nonneg hM1 hcc0, mul_nonneg (mul_nonneg hLc hcc0) hcc0, mul_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg hLc hcc0) hcc0) (mul_nonneg hM1 hcc0)) hD0]
  · refine le_trans ?_ hle
    simp only [hterm]; nlinarith [hM0, mul_nonneg (mul_nonneg (mul_nonneg hLc hcc0) hcc0) hD0,
      mul_nonneg (mul_nonneg hM1 hcc0) hD0]
  · refine cslin_lip_holder_le hα1 hc₀ (Lp := Lc j * cc * cc + M1 j * cc) (by positivity) ?_ hl
    refine le_trans ?_ hle
    simp only [hterm]; nlinarith [hM0, mul_nonneg hM1 hcc0]

/-- `w ↦ cg ∘ (· ,0) ∘ DΘ_w ∘ cf⁻¹`: the matrix of `ζ ↦ (DΘ_w ζ, 0, 0)` in the coordinates. -/
noncomputable def cslinTt (cf : Alt 3 ≃L[ℝ] V35) (cg : (Alt 4 × Alt 5 × Alt 1) ≃L[ℝ] W63) (w : Alt 3) :
    V35 →L[ℝ] W63 :=
  (cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63).comp ((ContinuousLinearMap.inl ℝ (Alt 4) (Alt 5 × Alt 1)).comp
    ((csymTh w).comp (cf.symm : V35 →L[ℝ] Alt 3)))

theorem cslinTt_smooth (cf : Alt 3 ≃L[ℝ] V35) (cg : (Alt 4 × Alt 5 × Alt 1) ≃L[ℝ] W63) :
    ContDiffOn ℝ ∞ (cslinTt cf cg) {w | IsPositive w} := by
  rw [contDiffOn_clm_apply]
  intro v
  exact ((cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63).comp
    (ContinuousLinearMap.inl ℝ (Alt 4) (Alt 5 × Alt 1))).contDiff.comp_contDiffOn
    (csym_contDiffOn_Th.clm_apply contDiffOn_const)

theorem cslin_model_linear_system {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : 0 < c₀) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∃ (cf : Alt 3 ≃L[ℝ] V35) (cg : (Alt 4 × Alt 5 × Alt 1) ≃L[ℝ] W63)
      (symA : Alt 3 → Fin 7 → (V35 →L[ℝ] W63)),
      (∀ j, ContDiffOn ℝ ∞ (fun w => symA w j) {w | IsPositive w}) ∧ ‖(cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63)‖ ≤ Λ ∧
      ∀ (bg ζ : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (τ : ℝ), AdmissibleBg c₀ C₀ α bg →
      ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 3) ζ p) (ball 0 c₀) → |τ| ≤ 1 →
      ∃ (Ah : Fin 7 → R7 → (V35 →L[ℝ] W63)) (Kh : Fin 7 → R7 → (W63 →L[ℝ] V35))
        (gh : R7 → Matrix (Fin 7) (Fin 7) ℝ) (Bh : R7 → (V35 →L[ℝ] W63)),
        (∀ j, ∀ p ∈ ball (0 : R7) c₀, Ah j p = symA (atPoint (k := 3) bg (show E7 from p)) j) ∧
        (∀ j, ContDiffOn ℝ ∞ (Ah j) (ball 0 c₀)) ∧ (∀ i, ContDiffOn ℝ ∞ (Kh i) (ball 0 c₀)) ∧
        (∀ p ∈ ball (0 : R7) c₀, ∀ j, ‖Ah j p‖ ≤ Λ ∧ ‖Kh j p‖ ≤ Λ ∧
          ‖fderiv ℝ (Ah j) p‖ ≤ Λ ∧ ‖fderiv ℝ (Kh j) p‖ ≤ Λ ∧ ‖Bh p‖ ≤ Λ) ∧
        (∀ j, HolderOnWith Λ.toNNReal α (fderiv ℝ (Ah j)) (ball 0 c₀)) ∧
        (∀ j, HolderOnWith Λ.toNNReal α (fderiv ℝ (Kh j)) (ball 0 c₀)) ∧
        HolderOnWith Λ.toNNReal α Bh (ball 0 c₀) ∧
        (∀ p ∈ ball (0 : R7) c₀, ∀ i j, (Kh i p).comp (Ah j p) + (Kh j p).comp (Ah i p) =
          (2 * gh p i j) • ContinuousLinearMap.id ℝ _) ∧
        (∀ p ∈ ball (0 : R7) c₀, ∀ i j, gh p i j = gh p j i) ∧
        (∀ p ∈ ball (0 : R7) c₀, ∀ ξ : Fin 7 → ℝ,
          Λ⁻¹ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, gh p i j * ξ i * ξ j ∧
            ∑ i, ∑ j, gh p i j * ξ i * ξ j ≤ Λ * ∑ i, ξ i ^ 2) ∧
        ∀ p ∈ ball (0 : R7) c₀,
          ∑ j, Ah j p (pd (fun q : R7 => cf (atPoint (k := 3) ζ (show E7 from q))) j p) +
              Bh p (cf (atPoint (k := 3) ζ (show E7 from p))) =
            cg (dTComponents bg ζ p -
              (τ • (fderiv ℝ Theta (atPoint (k := 3) bg p) (atPoint (k := 3) ζ p) : Alt 4), 0, 0)) := by
  obtain ⟨cf, cg, symA, symK, symG, symB, hAs, hKs, hGs, hBs, hfac, hsym, hbd, hid⟩ :=
    csas_chart_symbol_system
  obtain ⟨Λ₁, hΛ₁, hb⟩ := hbd C₀
  obtain ⟨ΛA, hΛA0, hA⟩ := cslin_family cf hc₀ (C₀ := C₀) hα1 (fun j w => symA w j) hAs
  obtain ⟨ΛK, hΛK0, hK⟩ := cslin_family cf hc₀ (C₀ := C₀) hα1 (fun j w => symK w j) hKs
  have hK1 := isCompact_admissible C₀
  have hsub : {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
      C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2} ⊆ {w | IsPositive w} :=
    fun w hw => hw.1
  set c : ℝ := max C₀ 0 with hc
  have hc0 : 0 ≤ c := le_max_right _ _
  haveI : FiniteDimensional ℝ (Alt 3) := cf.symm.toLinearEquiv.finiteDimensional
  haveI : ProperSpace (E7 →L[ℝ] Alt 3) := FiniteDimensional.proper ℝ (E7 →L[ℝ] Alt 3)
  set K2 : Set (Alt 3 × (E7 →L[ℝ] Alt 3)) := {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
      C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2} ×ˢ
      {L : E7 →L[ℝ] Alt 3 | ‖L‖ ≤ c} with hK2def
  have hKB : IsCompact {L : E7 →L[ℝ] Alt 3 | ‖L‖ ≤ c} := by
    have h : IsCompact (closedBall (0 : E7 →L[ℝ] Alt 3) c) := isCompact_closedBall _ _
    convert h using 1
    ext L
    have e : dist L (0 : E7 →L[ℝ] Alt 3) = ‖L‖ := dist_zero_right L
    simp only [Set.mem_setOf_eq, Metric.mem_closedBall, e]
  have hK2 : IsCompact K2 := hK1.prod hKB
  have hP2 : IsOpen ({w : Alt 3 | IsPositive w} ×ˢ (univ : Set (E7 →L[ℝ] Alt 3))) :=
    isOpen_setOf_isPositive.prod isOpen_univ
  have hK2P : K2 ⊆ {w : Alt 3 | IsPositive w} ×ˢ (univ : Set (E7 →L[ℝ] Alt 3)) :=
    fun q hq => ⟨hq.1.1, mem_univ _⟩
  obtain ⟨Ms, Lcs, hMs0, hLcs0, hBc⟩ := cslin_comp1 hP2
    (hBs.of_le (by norm_num) : ContDiffOn ℝ 1 (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => symB q.1 q.2) _) hK2 hK2P
  obtain ⟨Mt, Lct, hMt0, hLct0, hTc⟩ := cslin_comp1 isOpen_setOf_isPositive
    ((cslinTt_smooth cf cg).of_le (by norm_num)) hK1 hsub
  set k1 : ℝ := ‖(cf.symm : V35 →L[ℝ] Alt 3)‖ with hk1
  set kf : ℝ := ‖(cf : Alt 3 →L[ℝ] V35)‖ with hkf
  set cc : ℝ := max c (k1 * (kf * c)) with hcc
  have hcc0 : 0 ≤ cc := hc0.trans (le_max_left _ _)
  set D : ℝ := max 1 (2 * c₀) with hD
  have hD0 : 0 ≤ D := (zero_le_one).trans (le_max_left _ _)
  set ΛB : ℝ := Ms + Mt + (Lcs * cc + Lct * cc) * D with hΛB
  have hΛB0 : 0 ≤ ΛB := by positivity
  set Λ : ℝ := 1 + Λ₁ + ‖(cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63)‖ + ΛA + ΛK + ΛB with hΛ
  have hΛpos : 0 < Λ := by
    have := norm_nonneg (cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63)
    positivity
  have hΛ1 : Λ₁ ≤ Λ := by
    have := norm_nonneg (cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63)
    linarith
  have hΛA : ΛA ≤ Λ := by
    have := norm_nonneg (cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63)
    linarith
  have hΛK : ΛK ≤ Λ := by
    have := norm_nonneg (cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63)
    linarith
  have hΛB : ΛB ≤ Λ := by
    have := norm_nonneg (cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63)
    linarith
  refine ⟨Λ, hΛpos, cf, cg, symA, hAs, by
    have := norm_nonneg (cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63); linarith, ?_⟩
  intro bg ζ τ hadm hζ hτ
  obtain ⟨hB, hL0, hL1⟩ := csnl_adm_lip cf hadm
  have hLipbg : ∀ x ∈ ball (0 : E7) c₀, ∀ y ∈ ball (0 : E7) c₀,
      ‖atPoint (k := 3) bg x - atPoint (k := 3) bg y‖ ≤ cc * ‖x - y‖ := fun x hx y hy =>
    (hL0 x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hLipD : ∀ x ∈ ball (0 : E7) c₀, ∀ y ∈ ball (0 : E7) c₀,
      ‖fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) x - fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) y‖ ≤
        cc * ‖x - y‖ := fun x hx y hy =>
    (hL1 x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hf2K : ∀ p ∈ ball (0 : E7) c₀, (atPoint (k := 3) bg p,
      fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p) ∈ K2 := fun p hp =>
    ⟨⟨hadm.pos p hp, hadm.metric p hp⟩, (hB p hp).2⟩
  have hf2L : ∀ x ∈ ball (0 : E7) c₀, ∀ y ∈ ball (0 : E7) c₀,
      ‖(atPoint (k := 3) bg x, fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) x) -
        (atPoint (k := 3) bg y, fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) y)‖ ≤ cc * ‖x - y‖ := by
    intro x hx y hy
    rw [Prod.norm_def]
    exact max_le (hLipbg x hx y hy) (hLipD x hx y hy)
  obtain ⟨hMs, hLs⟩ := hBc c₀ cc
    (fun q : E7 => (atPoint (k := 3) bg q, fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) q)) hcc0 hf2K hf2L
  obtain ⟨hMt, hLt⟩ := hTc c₀ cc (fun q : E7 => atPoint (k := 3) bg q) hcc0
    (fun p hp => ⟨hadm.pos p hp, hadm.metric p hp⟩) hLipbg
  have hτ0 : |τ| ≤ 1 := hτ
  refine ⟨fun j p => symA (atPoint (k := 3) bg (show E7 from p)) j,
    fun j p => symK (atPoint (k := 3) bg (show E7 from p)) j,
    fun p => symG (atPoint (k := 3) bg (show E7 from p)),
    fun p => symB (atPoint (k := 3) bg (show E7 from p))
      (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) (show E7 from p)) -
      τ • cslinTt cf cg (atPoint (k := 3) bg (show E7 from p)), ?_⟩
  refine ⟨fun j p hp => rfl, fun j => (hAs j).comp hadm.smooth (fun p hp => hadm.pos p hp),
    fun j => (hKs j).comp hadm.smooth (fun p hp => hadm.pos p hp), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp j
    have hp' : p ∈ ball (0 : E7) c₀ := hp
    have a1 := (hA bg hadm j).1 p hp'
    have k1' := (hK bg hadm j).1 p hp'
    refine ⟨a1.1.trans hΛA, k1'.1.trans hΛK, a1.2.trans hΛA, k1'.2.trans hΛK, ?_⟩
    have e1 := hMs p hp'
    have e2 := hMt p hp'
    calc ‖symB (atPoint (k := 3) bg p) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p) -
          τ • cslinTt cf cg (atPoint (k := 3) bg p)‖
        ≤ ‖symB (atPoint (k := 3) bg p) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p)‖ +
          ‖τ • cslinTt cf cg (atPoint (k := 3) bg p)‖ := norm_sub_le _ _
      _ ≤ Ms + Mt := by
        refine add_le_add e1 ?_
        rw [norm_smul, Real.norm_eq_abs]
        calc |τ| * ‖cslinTt cf cg (atPoint (k := 3) bg p)‖ ≤ 1 * Mt :=
              mul_le_mul hτ0 e2 (norm_nonneg _) zero_le_one
          _ = Mt := one_mul _
      _ ≤ Λ := by
        have : 0 ≤ (Lcs * cc + Lct * cc) * D := by positivity
        linarith
  · intro j
    exact cslin_holder_mono ((hA bg hadm j).2) (Real.toNNReal_le_toNNReal hΛA)
  · intro j
    exact cslin_holder_mono ((hK bg hadm j).2) (Real.toNNReal_le_toNNReal hΛK)
  · refine cslin_lip_holder_le hα1 hc₀ (Lp := Lcs * cc + Lct * cc) (by positivity) ?_ ?_
    · have : 0 ≤ Ms + Mt := by positivity
      linarith
    · intro x hx y hy
      have h1 := hLs x hx y hy
      have h2 := hLt x hx y hy
      show ‖(symB (atPoint (k := 3) bg x) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) x) -
          τ • cslinTt cf cg (atPoint (k := 3) bg x)) -
        (symB (atPoint (k := 3) bg y) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) y) -
          τ • cslinTt cf cg (atPoint (k := 3) bg y))‖ ≤ _
      have hrw : (symB (atPoint (k := 3) bg x) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) x) -
          τ • cslinTt cf cg (atPoint (k := 3) bg x)) -
        (symB (atPoint (k := 3) bg y) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) y) -
          τ • cslinTt cf cg (atPoint (k := 3) bg y)) =
        (symB (atPoint (k := 3) bg x) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) x) -
          symB (atPoint (k := 3) bg y) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) y)) -
        τ • (cslinTt cf cg (atPoint (k := 3) bg x) - cslinTt cf cg (atPoint (k := 3) bg y)) := by
        rw [smul_sub]; abel
      rw [hrw]
      calc _ ≤ ‖symB (atPoint (k := 3) bg x) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) x) -
          symB (atPoint (k := 3) bg y) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) y)‖ +
          ‖τ • (cslinTt cf cg (atPoint (k := 3) bg x) - cslinTt cf cg (atPoint (k := 3) bg y))‖ :=
            norm_sub_le _ _
        _ ≤ (Lcs * cc) * ‖x - y‖ + 1 * ((Lct * cc) * ‖x - y‖) := by
            refine add_le_add h1 ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul hτ0 h2 (norm_nonneg _) zero_le_one
        _ = _ := by ring
  · intro p hp i j
    exact hfac _ (hadm.pos p hp) i j
  · intro p hp i j
    exact hsym _ (hadm.pos p hp) i j
  · intro p hp ξ
    obtain ⟨h1, h2⟩ := (hb _ (hadm.pos p hp) (hadm.metric p hp)).2 ξ
    have hs0 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine ⟨le_trans ?_ h1, h2.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (inv_anti₀ hΛ₁ hΛ1) hs0
    · exact mul_le_mul_of_nonneg_right hΛ1 hs0
  · intro p hp
    let q : E7 := p
    have hq : q ∈ ball (0 : E7) c₀ := hp
    have hidp := hid (ball 0 c₀) bg ζ isOpen_ball (hadm.smooth.of_le (by simp)) hadm.pos hζ q hq
    have e1 : cg (dTComponents bg ζ q) = ∑ j, symA (atPoint (k := 3) bg q) j
        (pd (fun r : R7 => cf (atPoint (k := 3) ζ (show E7 from r))) j p) +
        symB (atPoint (k := 3) bg q) (fderiv ℝ (fun r : E7 => atPoint (k := 3) bg r) q)
          (cf (atPoint (k := 3) ζ q)) := hidp
    show ∑ j, symA (atPoint (k := 3) bg q) j
        (pd (fun r : R7 => cf (atPoint (k := 3) ζ (show E7 from r))) j p) +
      (symB (atPoint (k := 3) bg q) (fderiv ℝ (fun r : E7 => atPoint (k := 3) bg r) q) -
        τ • cslinTt cf cg (atPoint (k := 3) bg q)) (cf (atPoint (k := 3) ζ q)) =
      cg (dTComponents bg ζ q -
        (τ • (fderiv ℝ Theta (atPoint (k := 3) bg q) (atPoint (k := 3) ζ q) : Alt 4), 0, 0))
    rw [map_sub, e1]
    have hX : (τ • (fderiv ℝ Theta (atPoint (k := 3) bg q) (atPoint (k := 3) ζ q) : Alt 4), (0 : Alt 5), (0 : Alt 1)) =
        τ • ContinuousLinearMap.inl ℝ (Alt 4) (Alt 5 × Alt 1)
          (fderiv ℝ Theta (atPoint (k := 3) bg q) (atPoint (k := 3) ζ q)) := by
      ext <;> simp
    rw [hX, map_smul]
    have hT : cslinTt cf cg (atPoint (k := 3) bg q) (cf (atPoint (k := 3) ζ q)) =
        cg (ContinuousLinearMap.inl ℝ (Alt 4) (Alt 5 × Alt 1)
          (fderiv ℝ Theta (atPoint (k := 3) bg q) (atPoint (k := 3) ζ q))) := by
      simp [cslinTt, csymTh]
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, hT]
    abel

end Existence
end EinsteinSmallDiameter
