import EinsteinSmallDiameter.Approx.ExtGammaMatchAux8
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux6
import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd12

/-!
# `ExtGammaMatchAux9`: reading calculus for forms on `W` in the unwrapped end chart

* `fderiv_ghChartW`: `D ghChartW v = chartT × (D ghF ∘ wProj)`.
* `read_snd`: the scaled reading of a form `w ↦ (η w.2) ∘ snd` (a `ℂ²`-form pulled back) is `s⁻ᵏ (η (ghF w)) ∘ G`,
  `G v = D ghF(wProj v) ∘ wProj`.
* `oc c = Σ_j c_j tfm_j` (a one-form of `ℝ⁷` with coefficient array `c`), `oc2`, `oc3` (two- and three-forms with coefficient
  arrays), the wedge algebra and the jet bounds `JB` of these in terms of the jets of the scalar coefficients.
* `endReadU_of_JB`: from `ghReadW fo = F` on the ball and `JB 3 F B` to `EndReadU … fo 3 (6B)`.
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

/-! ### the derivative of the chart and the reading of pulled-back `ℂ²`-forms -/

/-- `G v = D ghF (wProj v) ∘ wProj`: the `ℂ²`-part of the differential of the chart. -/
noncomputable def Gm (P : Params) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (v : E7) : E7 →L[ℝ] C2 :=
  (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj v)).comp wProj

theorem fderiv_ghChartW (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    _root_.fderiv ℝ (ghChartW P n₀ north x₀ ψ₀ s) v =
      (chartT P n₀ s).prod (Gm P north x₀ ψ₀ s v) := by
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  have hF : DifferentiableAt ℝ (ghF P north x₀ ψ₀ s) (wProj v) :=
    ((ghF_contDiffAt_X1 P AH north x₀ ψ₀ s hi h _ hw).differentiableAt (by simp))
  have h1 : HasFDerivAt (fun v : E7 => n₀ + chartT P n₀ s v) (chartT P n₀ s) v :=
    (chartT P n₀ s).hasFDerivAt.const_add n₀
  have h2 : HasFDerivAt (fun v : E7 => ghF P north x₀ ψ₀ s (wProj v)) (Gm P north x₀ ψ₀ s v) v :=
    hF.hasFDerivAt.comp v (wProj : E7 →L[ℝ] E4).hasFDerivAt
  exact (h1.prodMk h2).fderiv

theorem read_snd (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {k : ℕ} (η : C2 → C2 [⋀^Fin k]→L[ℝ] ℝ) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    ghReadW P n₀ north x₀ ψ₀ s (fun w : W ↦ (η w.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E3 C2)) v =
      s⁻¹ ^ k • (η (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap (Gm P north x₀ ψ₀ s v) := by
  unfold ghReadW
  rw [fderiv_ghChartW P AH n₀ north x₀ ψ₀ s hi h hv]
  show s⁻¹ ^ k • ((η (ghF P north x₀ ψ₀ s (wProj v))).compContinuousLinearMap
      (ContinuousLinearMap.snd ℝ E3 C2)).compContinuousLinearMap _ = _
  rw [compCLM_comp_X1]
  rfl

/-! ### one-forms of `ℝ⁷` with coefficient arrays -/

/-- the one-form `Σ_j c_j tfm_j` of `ℝ⁷`. -/
noncomputable def oc (c : Fin 7 → ℝ) : Alt 1 := ∑ j, c j • tfm j

/-- the two-form `Σ_{ij} q_{ij} tfm_i ∧ tfm_j`. -/
noncomputable def oc2 (q : Fin 7 → Fin 7 → ℝ) : Alt 2 :=
  ∑ i, ∑ j, q i j • ContinuousAlternatingMap.wedge (tfm i) (tfm j)

/-- the three-form `Σ_{ijk} r_{ijk} tfm_i ∧ (tfm_j ∧ tfm_k)`. -/
noncomputable def oc3 (r : Fin 7 → Fin 7 → Fin 7 → ℝ) : Alt 3 :=
  ∑ i, ∑ j, ∑ k, r i j k • ContinuousAlternatingMap.wedge (tfm i) (ContinuousAlternatingMap.wedge (tfm j) (tfm k))

theorem wedge_sum_left' {k l : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Alt k) (b : Alt l) :
    ContinuousAlternatingMap.wedge (∑ i ∈ s, f i) b = ∑ i ∈ s, ContinuousAlternatingMap.wedge (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ContinuousAlternatingMap.wedge_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, ContinuousAlternatingMap.wedge_add_left, ih]

theorem wedge_sum_right' {k l : ℕ} {ι : Type*} (s : Finset ι) (a : Alt k) (f : ι → Alt l) :
    ContinuousAlternatingMap.wedge a (∑ i ∈ s, f i) = ∑ i ∈ s, ContinuousAlternatingMap.wedge a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ContinuousAlternatingMap.wedge_zero_right]
  | insert b s hb ih => simp [Finset.sum_insert hb, ContinuousAlternatingMap.wedge_add_right, ih]

theorem wedge_oc_oc (c d : Fin 7 → ℝ) :
    ContinuousAlternatingMap.wedge (oc c) (oc d) = oc2 (fun i j ↦ c i * d j) := by
  unfold oc oc2
  rw [wedge_sum_left']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [wedge_sum_right']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right, smul_smul]

end EGM9
end Approx
end EinsteinSmallDiameter
