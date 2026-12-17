import EinsteinSmallDiameter.Existence.PackageSplit2AuxD3
import EinsteinSmallDiameter.Existence.PackageSplit1AuxN2

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `b ↦ 𝔅₃₅(w, a) b` through a basis of `Alt 5`. -/
noncomputable def hj_op35 (a : Alt 3) (w : Alt 3) : Alt 5 →L[ℝ] Alt 1 :=
  ∑ j, (StrongDual.smulRightL ℝ (Alt 5) (Alt 1)
    (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (Alt 5)).coord j)))
    (sdoRatB35 w a (Module.finBasis ℝ (Alt 5) j))

theorem hj_op35_apply (a w : Alt 3) (b : Alt 5) : hj_op35 a w b = sdoRatB35 w a b := by
  have h1 : hj_op35 a w b = ∑ j, ((Module.finBasis ℝ (Alt 5)).coord j b) •
      sdoRatB35 w a (Module.finBasis ℝ (Alt 5) j) := by
    simp [hj_op35]
  rw [h1]
  conv_rhs => rw [← (Module.finBasis ℝ (Alt 5)).sum_repr b]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem hj_contDiffOn_op35_fixed (a : Alt 3) (b : Alt 5) :
    ContDiffOn ℝ ∞ (fun w : Alt 3 => sdoRatB35 w a b) {w : Alt 3 | IsPositive w} := by
  have hfun : ∀ i : Fin 7, ContDiffOn ℝ ∞ (fun w : Alt 3 => sdoF35 w a b (E7.e i))
      {w : Alt 3 | IsPositive w} := by
    intro i
    have h2 : ContDiff ℝ ∞ (fun w : Alt 3 => ((a, b) : Alt 3 × Alt 5)) := contDiff_const
    have h1 : ContDiff ℝ ∞ (fun w : Alt 3 => ((w, a, b) : Alt 3 × Alt 3 × Alt 5)) :=
      contDiff_id.prodMk h2
    have hmap : Set.MapsTo (fun w : Alt 3 => ((w, a, b) : Alt 3 × Alt 3 × Alt 5)) {w : Alt 3 | IsPositive w}
        {p : Alt 3 × Alt 3 × Alt 5 | IsPositive p.1} := fun w hw => hw
    have h3 := ContDiffOn.comp (sdoF35_smooth i) h1.contDiffOn hmap
    exact h3
  have hsum : ContDiffOn ℝ ∞ (fun w : Alt 3 => ∑ i : Fin 7, sdoF35 w a b (E7.e i) •
      ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (E7.coord i)) {w : Alt 3 | IsPositive w} := by
    refine ContDiffOn.sum (fun i _ => ?_)
    have h1 := (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ
      (0 : Fin 1) (E7.coord i))).contDiff.comp_contDiffOn (hfun i)
    exact h1.congr (fun w _ => rfl)
  exact hsum.congr (fun w _ => rfl)

theorem hj_contDiffOn_op35 (a : Alt 3) : ContDiffOn ℝ ∞ (hj_op35 a) {w : Alt 3 | IsPositive w} := by
  have hsum : ContDiffOn ℝ ∞ (fun w : Alt 3 => ∑ j, (StrongDual.smulRightL ℝ (Alt 5) (Alt 1)
      (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (Alt 5)).coord j)))
      (sdoRatB35 w a (Module.finBasis ℝ (Alt 5) j))) {w : Alt 3 | IsPositive w} := by
    refine ContDiffOn.sum (fun j _ => ?_)
    exact (ContinuousLinearMap.contDiff _).comp_contDiffOn (hj_contDiffOn_op35_fixed _ _)
  exact hsum

theorem hj_expand35 (w a : Alt 3) (b : Alt 5) :
    sdoRatB35 w a b = ∑ j, ((Module.finBasis ℝ (Alt 3)).coord j a) • hj_op35 (Module.finBasis ℝ (Alt 3) j) w b := by
  have h0 : sdoRatB35 w a b = sdoRatA35 w b a := (SolvOpsAux.rat35_raw w a b).trans (SolvOpsAux.rat35A_raw w a b).symm
  have : ∀ j, hj_op35 (Module.finBasis ℝ (Alt 3) j) w b = sdoRatA35 w b (Module.finBasis ℝ (Alt 3) j) := by
    intro j
    rw [hj_op35_apply]
    exact (SolvOpsAux.rat35_raw w _ b).trans (SolvOpsAux.rat35A_raw w _ b).symm
  simp only [this]
  rw [h0]
  conv_lhs => rw [← (Module.finBasis ℝ (Alt 3)).sum_repr a]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  rfl

theorem hj_chartB35 {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : c₀ ≤ 1) (hα1 : α ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (ψ : E7 → Alt 3) (m : E7 → Alt 5),
      AdmissibleBg c₀ C₀ α bg →
      holderENormOn 0 α (ball 0 c₀) (fun p => sdoRatB35 (atPoint (k := 3) bg p) (ψ p) (m p)) ≤
        ENNReal.ofReal K * holderENormOn 0 α (ball 0 c₀) ψ * holderENormOn 0 α (ball 0 c₀) m := by
  have hK : ∀ j : Fin (Module.finrank ℝ (Alt 3)), ∃ K : ℝ, 0 ≤ K ∧ ∀ (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3)
      (m : E7 → Alt 5), AdmissibleBg c₀ C₀ α bg →
      holderENormOn 0 α (ball 0 c₀) (fun p => hj_op35 (Module.finBasis ℝ (Alt 3) j) (atPoint (k := 3) bg p) (m p)) ≤
        ENNReal.ofReal K * holderENormOn 0 α (ball 0 c₀) m := fun j =>
    hd_chartOp (C₀ := C₀) hc₀ hα1 (hj_op35 (Module.finBasis ℝ (Alt 3) j))
      ((hj_contDiffOn_op35 _).of_le (by simp))
  choose Kj hKj0 hKj using hK
  set cj : Fin (Module.finrank ℝ (Alt 3)) → ℝ := fun j =>
    ‖(LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (Alt 3)).coord j) : Alt 3 →L[ℝ] ℝ)‖ with hcj
  have hcj0 : ∀ j, 0 ≤ cj j := fun j => norm_nonneg (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (Alt 3)).coord j) : Alt 3 →L[ℝ] ℝ)
  have hsum0 : 0 ≤ ∑ j, cj j * Kj j := Finset.sum_nonneg (fun j _ => mul_nonneg (hcj0 j) (hKj0 j))
  refine ⟨∑ j, cj j * Kj j, hsum0, ?_⟩
  intro bg ψ m hbg
  have hexp : (fun p => sdoRatB35 (atPoint (k := 3) bg p) (ψ p) (m p)) = fun p => ∑ j,
      ((Module.finBasis ℝ (Alt 3)).coord j (ψ p)) • hj_op35 (Module.finBasis ℝ (Alt 3) j) (atPoint (k := 3) bg p) (m p) :=
    funext fun p => hj_expand35 _ _ _
  rw [hexp]
  refine (hd_h0_sum α _ _ _).trans ?_
  have hterm : ∀ j, holderENormOn 0 α (ball 0 c₀) (fun p =>
      ((Module.finBasis ℝ (Alt 3)).coord j (ψ p)) • hj_op35 (Module.finBasis ℝ (Alt 3) j) (atPoint (k := 3) bg p) (m p)) ≤
      ENNReal.ofReal (cj j * Kj j) * holderENormOn 0 α (ball 0 c₀) ψ * holderENormOn 0 α (ball 0 c₀) m := by
    intro j
    have hn : ∀ (c : ℝ) (v : Alt 1), ‖c • v‖ₑ ≤ 1 * ‖c‖ₑ * ‖v‖ₑ := by
      intro c v
      rw [one_mul]
      exact (eNorm_smul c v).le
    have h1 := HolderComp.hc_h0_bilF α (ball (0 : E7) c₀) (fun (c : ℝ) (v : Alt 1) => c • v) (m := 1)
      (fun a a' b b' => by ext x; simp; ring) hn
      (fun p => (Module.finBasis ℝ (Alt 3)).coord j (ψ p))
      (fun p => hj_op35 (Module.finBasis ℝ (Alt 3) j) (atPoint (k := 3) bg p) (m p))
    have h2 := gh_h0_clm α (ball (0 : E7) c₀) (fun y : Alt 3 => (Module.finBasis ℝ (Alt 3)).coord j y)
      (fun a b => map_sub _ a b) (hcj0 j)
      (fun y => by
        have := (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (Alt 3)).coord j) : Alt 3 →L[ℝ] ℝ).le_opNorm y
        simpa [hcj] using this) ψ
    have h3 := hKj j bg m hbg
    refine h1.trans ?_
    rw [one_mul]
    calc _ ≤ (ENNReal.ofReal (cj j) * holderENormOn 0 α (ball 0 c₀) ψ) *
          (ENNReal.ofReal (Kj j) * holderENormOn 0 α (ball 0 c₀) m) := mul_le_mul' h2 h3
      _ = _ := by rw [ENNReal.ofReal_mul (hcj0 j)]; ring
  calc _ ≤ ∑ j, ENNReal.ofReal (cj j * Kj j) * holderENormOn 0 α (ball 0 c₀) ψ *
        holderENormOn 0 α (ball 0 c₀) m := Finset.sum_le_sum fun j _ => hterm j
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
        (fun j _ => mul_nonneg (hcj0 j) (hKj0 j))]


end Existence
end EinsteinSmallDiameter
