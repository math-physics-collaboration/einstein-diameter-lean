import EinsteinSmallDiameter.Existence.BlowupCoreSplit4
import EinsteinSmallDiameter.Existence.BlowupPairCoreAux1
import EinsteinSmallDiameter.Existence.BlowupPairSteps
import EinsteinSmallDiameter.Existence.PairChartNatural
import EinsteinSmallDiameter.Existence.SpacesLeaves
import EinsteinSmallDiameter.Existence.SolvInstBJSJet
import EinsteinSmallDiameter.Existence.BlowupPairCoreAux1

/-!
# Helpers of `BlowupPairCore.lean` (3): linearity of `dhatComp`, shift bound for functions
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set
namespace EinsteinSmallDiameter
namespace Existence
open Models Construction
local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

theorem cpcA_pcSharp_smul (w : Alt 3) (c : ℝ) (v : Alt 1) : pcSharp w (c • v) = c • pcSharp w v := by
  unfold pcSharp
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, Finset.mul_sum]
  congr 1
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem cpcA_muGen_eq (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (X : E7 → E7) (t : E7 → ℝ) :
    muGen bg X t = TauCeti.mextDeriv
      (TauCeti.RoughForm.interior X (fun y => (Theta (bg y) : Alt 4)) + fun y => t y • bg y) := rfl

theorem cpcA_muGen_smul (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (V : E7 → E7)
    (u : E7 → ℝ) (W : ℝ) :
    muGen bg (fun x => W • V x) (fun x => W * u x) = W • muGen bg V u := by
  have h1 : TauCeti.RoughForm.interior (fun x => W • V x) (fun y => (Theta (bg y) : Alt 4)) =
      W • TauCeti.RoughForm.interior V (fun y => (Theta (bg y) : Alt 4)) :=
    TauCeti.RoughForm.interior_smul_field (I := 𝓘₇) (M := E7) (fun _ => W) V
      (fun y => (Theta (bg y) : Alt 4))
  rw [cpcA_muGen_eq, cpcA_muGen_eq, h1, ← TauCeti.mextDeriv_smul]
  congr 1
  funext y
  have hh : ∀ (a b : Alt 3) (t : ℝ), (W • a + (W * t) • b : Alt 3) = W • (a + t • b) :=
    fun a b t => by rw [smul_add, smul_smul]
  exact hh ((TauCeti.RoughForm.interior V (fun y => (Theta (bg y) : Alt 4))) y) (bg y) (u y)

set_option maxRecDepth 200000 in
theorem cpcA_basis_smul (w : Alt 3) (M : Alt 4) (W : ℝ) :
    basisForm (fun Z => topRatio w (ContinuousAlternatingMap.wedge ((Theta w).curryLeft Z) (W • M))) =
      W • basisForm (fun Z => topRatio w (ContinuousAlternatingMap.wedge ((Theta w).curryLeft Z) M)) := by
  have key : ∀ Z : E7, ContinuousAlternatingMap.wedge ((Theta w).curryLeft Z) (W • M) =
      W • (ContinuousAlternatingMap.wedge ((Theta w).curryLeft Z) M : Alt 7) :=
    fun Z => ContinuousAlternatingMap.wedge_smul_right _ _ _
  have hz : ∀ Z : E7, topRatio w (ContinuousAlternatingMap.wedge ((Theta w).curryLeft Z) (W • M)) =
      W * topRatio w (ContinuousAlternatingMap.wedge ((Theta w).curryLeft Z) M) :=
    fun Z => (congrArg (topRatio w) (key Z)).trans (bjs_topRatio_smul w W _)
  simp only [hz, bjs_basisForm_smul]

set_option maxRecDepth 200000 in
theorem cpcA_dhat_smul (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (v : TauCeti.RoughForm 𝓘₇ E7 ℝ 1)
    (f : TauCeti.RoughForm 𝓘₇ E7 ℝ 0) (W : ℝ) (y : E7) :
    dhatComp (M := E7) bg (fun q => W • v q) (fun q => W • f q) y = W • dhatComp (M := E7) bg v f y := by
  have hcod : codiff1 bg (W • v) y = W * codiff1 bg v y := by
    show slvCod1 (atPoint (k := 3) bg y)
        (atPoint (k := 7) (TauCeti.mextDeriv (slvStar1 bg (W • v))) y) =
      W * slvCod1 (atPoint (k := 3) bg y) (atPoint (k := 7) (TauCeti.mextDeriv (slvStar1 bg v)) y)
    rw [slvStar1_smul, TauCeti.mextDeriv_smul]
    have h1 : atPoint (k := 7) (W • TauCeti.mextDeriv (slvStar1 bg v)) y =
        W • atPoint (k := 7) (TauCeti.mextDeriv (slvStar1 bg v)) y := rfl
    rw [h1]
    exact slvCod1_smul _ _ _
  refine Prod.ext ?_ ?_
  · show atPoint (k := 1) (diracForm bg
        (fun z => pcSharp (atPoint bg z) (W • atPoint v z)) (fun z => W * atPoint f z ![])) y =
      W • atPoint (k := 1) (diracForm bg
        (fun z => pcSharp (atPoint bg z) (atPoint v z)) (fun z => atPoint f z ![])) y
    have e1 : (fun z => pcSharp (atPoint bg z) (W • atPoint v z)) =
        fun z => W • pcSharp (atPoint bg z) (atPoint v z) := funext fun z => cpcA_pcSharp_smul _ _ _
    rw [e1]
    have e2 := cpcA_muGen_smul bg (fun z => pcSharp (atPoint bg z) (atPoint v z))
      (fun z => atPoint f z ![]) W
    unfold diracForm
    rw [e2]
    exact cpcA_basis_smul (atPoint (k := 3) bg y) (atPoint (k := 4) (muGen bg
      (fun z => pcSharp (atPoint bg z) (atPoint v z)) (fun z => atPoint f z ![])) y) W
  · show atPoint (k := 0) (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 bg (W • v))) y =
      W • atPoint (k := 0) (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 bg v)) y
    ext m
    simp [TauCeti.RoughForm.ofFunction, atPoint, hcod]
    rfl

theorem cpcA_shift0 {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    (hc₀ : 0 < c₀) {δ : ℝ} (hδ : δ ≤ 0) (x : D.M) (Φ : E7 → D.M) (y : E7) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hinv : (mfderiv 𝓘₇ 𝓘₇ Φ y).IsInvertible)
    (hup : ∀ v, ‖frame ((D.ρ x)⁻¹ ^ 3 • chartReading Φ D.φ y) v‖ ≤ Λ * ‖v‖)
    (u : TauCeti.RoughForm 𝓘₇ D.M ℝ 0)
    {N : ℝ≥0∞} (hN : A.weightedNorm 0 δ 1 u ≤ N) (hNt : N ≠ ⊤) {dm : ℝ} (hdm : 0 < dm)
    (hd : dm ≤ D.ρ (Φ y) / D.ρ x) :
    ‖(D.w δ x)⁻¹ • (D.ρ x • chartReading Φ u y)‖ ≤
      Λ ^ 0 * C₀ ^ (((0 : ℕ) : ℝ) / 2) * (dm ^ δ * dm⁻¹ * N.toReal) := by
  have hs := D.ρ_pos x
  have ha := D.ρ_pos (Φ y)
  have hC : 0 ≤ C₀ ^ (((0 : ℕ) : ℝ) / 2) := Real.rpow_nonneg (A.C₀_pos hc₀ x).le _
  have h1 := be_comp_bound A hc₀ δ x Φ y hΛ hinv hup (j := 0) (k := 0) 1 u hN hNt
  have e1 : (D.w δ x)⁻¹ • (D.ρ x • chartReading Φ u y) =
      D.ρ x • ((D.w δ x)⁻¹ • ((D.ρ x)⁻¹ ^ 0 • chartReading Φ u y)) := by
    rw [pow_zero, one_smul, smul_comm]
  rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have h2 := mul_le_mul_of_nonneg_left h1 hs.le
  refine h2.trans ?_
  have hr := be_w_ratio D δ x (Φ y)
  rw [hr]
  have h3 := be_scale_alg hs ha δ (N := N.toReal)
  have h4 : D.ρ x * (Λ ^ 0 * C₀ ^ (((0 : ℕ) : ℝ) / 2) *
      ((D.ρ (Φ y) / D.ρ x) ^ δ * D.ρ (Φ y) ^ (-(1 : ℝ)) * N.toReal)) =
      Λ ^ 0 * C₀ ^ (((0 : ℕ) : ℝ) / 2) *
        ((D.ρ (Φ y) / D.ρ x) ^ δ * (D.ρ (Φ y) / D.ρ x)⁻¹ * N.toReal) := by
    rw [← h3]; ring
  rw [h4]
  exact mul_le_mul_of_nonneg_left (be_scale_bound hδ hs hdm hd ENNReal.toReal_nonneg)
    (mul_nonneg (pow_nonneg hΛ _) hC)

end Existence
end EinsteinSmallDiameter
