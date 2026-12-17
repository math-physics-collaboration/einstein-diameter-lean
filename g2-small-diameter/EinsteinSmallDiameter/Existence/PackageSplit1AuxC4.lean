import EinsteinSmallDiameter.Existence.PackageSplit1AuxC1
import EinsteinSmallDiameter.Existence.PairChartNaturalAux2

/-!
# Helpers of `PackageSplit1.lean`: the pointwise map `(w, v) ↦ ι_{v♯}Θ(w)` as an operator

`ghL w : Alt 1 →L Alt 3` with `ghL w v = pcnE1 w v` on positive `w`, smooth in `w`;
`gh_chartE`: `‖d(ι_{ṽ♯}Θ(φ̃) + f̃ φ̃)‖_{C^{0,α}} ≤ K(‖ṽ‖_{C^{1,α}} + ‖f̃‖_{C^{1,α}})`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem gh_pcnEv_add (ψ : Alt 4) (X Y : E7) : pcnEv ψ (X + Y) = pcnEv ψ X + pcnEv ψ Y := by
  rw [pcn_curry_sum, pcn_curry_sum, pcn_curry_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, add_smul]

theorem gh_pcnEv_smul (ψ : Alt 4) (c : ℝ) (X : E7) : pcnEv ψ (c • X) = c • pcnEv ψ X := by
  rw [pcn_curry_sum, pcn_curry_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_smul]

theorem gh_pcnE1_add (w : Alt 3) (a b : Alt 1) : pcnE1 w (a + b) = pcnE1 w a + pcnE1 w b := by
  unfold pcnE1
  rw [pcSharp_add, gh_pcnEv_add]

theorem gh_pcnE1_smul (w : Alt 3) (c : ℝ) (a : Alt 1) : pcnE1 w (c • a) = c • pcnE1 w a := by
  unfold pcnE1
  rw [pcSharp_smul, gh_pcnEv_smul]

/-- `v ↦ ι_{v♯}Θ(w)` as a continuous linear map. -/
noncomputable def ghLw (w : Alt 3) : Alt 1 →L[ℝ] Alt 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => pcnE1 w v
      map_add' := gh_pcnE1_add w
      map_smul' := fun c a => gh_pcnE1_smul w c a }

theorem ghLw_apply (w : Alt 3) (v : Alt 1) : ghLw w v = pcnE1 w v := rfl

/-- A version of `ghLw` that is visibly smooth in `w`: the partial derivative of `pcnE1` at `(w, 0)`. -/
noncomputable def ghL (w : Alt 3) : Alt 1 →L[ℝ] Alt 3 :=
  (fderiv ℝ (fun p : Alt 3 × Alt 1 => pcnE1 p.1 p.2) (w, 0)).comp
    (ContinuousLinearMap.inr ℝ (Alt 3) (Alt 1))

theorem gh_L_eq {w : Alt 3} (hw : IsPositive w) : ghL w = ghLw w := by
  have hU : IsOpen ({w : Alt 3 | IsPositive w} ×ˢ (univ : Set (Alt 1))) :=
    isOpen_setOf_isPositive.prod isOpen_univ
  have hd : DifferentiableAt ℝ (fun p : Alt 3 × Alt 1 => pcnE1 p.1 p.2) (w, 0) :=
    ((pcn_contDiffOn_E1.contDiffAt (hU.mem_nhds ⟨hw, trivial⟩)).differentiableAt (by simp))
  have h1 : HasFDerivAt (fun v : Alt 1 => pcnE1 w v)
      ((fderiv ℝ (fun p : Alt 3 × Alt 1 => pcnE1 p.1 p.2) (w, 0)).comp
        (ContinuousLinearMap.inr ℝ (Alt 3) (Alt 1))) 0 := by
    have hin : HasFDerivAt (fun v : Alt 1 => ((w, v) : Alt 3 × Alt 1))
        (ContinuousLinearMap.inr ℝ (Alt 3) (Alt 1)) 0 := hasFDerivAt_prodMk_right w 0
    have hg : HasFDerivAt (fun p : Alt 3 × Alt 1 => pcnE1 p.1 p.2)
        (fderiv ℝ (fun p : Alt 3 × Alt 1 => pcnE1 p.1 p.2) (w, 0))
        ((fun v : Alt 1 => ((w, v) : Alt 3 × Alt 1)) 0) := hd.hasFDerivAt
    exact HasFDerivAt.comp 0 hg hin
  have h2 : HasFDerivAt (fun v : Alt 1 => pcnE1 w v) (ghLw w) 0 := (ghLw w).hasFDerivAt
  exact h1.unique h2

theorem gh_contDiffOn_L : ContDiffOn ℝ ∞ ghL {w : Alt 3 | IsPositive w} := by
  have hU : IsOpen ({w : Alt 3 | IsPositive w} ×ˢ (univ : Set (Alt 1))) :=
    isOpen_setOf_isPositive.prod isOpen_univ
  have h1 := pcn_contDiffOn_E1.fderiv_of_isOpen hU (m := ∞) (by simp)
  have h2 : ContDiffOn ℝ ∞ (fun w : Alt 3 => ((w, (0 : Alt 1)) : Alt 3 × Alt 1))
      {w : Alt 3 | IsPositive w} := (contDiff_id.prodMk contDiff_const).contDiffOn
  have h3 := h1.comp h2 (fun w hw => ⟨hw, trivial⟩)
  exact h3.clm_comp contDiffOn_const

end Existence
end EinsteinSmallDiameter
