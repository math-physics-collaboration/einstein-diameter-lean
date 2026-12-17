import EinsteinSmallDiameter.Existence.BlowupHyps
import EinsteinSmallDiameter.Existence.SpacesLeavesAux
import EinsteinSmallDiameter.Existence.SpacesLeavesAux2
import EinsteinSmallDiameter.Existence.ChartSystemAuxNat2
import EinsteinSmallDiameter.Existence.SpacesIntegrals
import EinsteinSmallDiameter.Existence.SpacesWeighted

/-!
# Homogeneity helpers for `ED_contra_seq`

`P`, `dThetaPrime`, `gaugeT`, `PiK` are homogeneous under `η ↦ c • η` (for `C¹` forms in the case of
`gaugeT`), and so are the weighted norms; used to normalise the contradiction forms of the uniform estimate for three-forms.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set MeasureTheory

namespace EinsteinSmallDiameter
namespace Existence
open Models Construction Assembly G2
local notation "𝓘₇" => 𝓘(ℝ, E7)
variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- The sum of the three `C^{0,α}_{δ;1}` norms of `𝒟_𝖳 η`. -/
noncomputable def uedR3 (H : L2Hyps D α δ) (i : ℕ) (η : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 3) : ℝ≥0∞ :=
  (H.G.atlas i).weightedNorm 0 δ 1 ((D i).P η) + (H.G.atlas i).weightedNorm 0 δ 1 ((D i).dThetaPrime η) +
    (H.G.atlas i).weightedNorm 0 δ 1 ((D i).gaugeT η)

/-- Homogeneity of the gauge functional of `𝖳η` (copy of `gaugeFun_opT_smul` of `SpacesLeaves.lean`, which this
file may not import). -/
theorem ued_gaugeFun_opT_smul (D : G2Datum) (c : ℝ) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (_hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (x : D.M) (Z : E7) :
    gaugeFun D.φ (fun y => opTφ (D.φ y) ((c • η) y)) x Z =
      c * gaugeFun D.φ (fun y => opTφ (D.φ y) (η y)) x Z := by
  rw [slv_gaugeFun_eq, slv_gaugeFun_eq, slvStarT_smul, TauCeti.mextDeriv_smul]
  have h1 : atPoint (k := 5) (c • TauCeti.mextDeriv (slvStarT D.φ η)) x =
      c • atPoint (k := 5) (TauCeti.mextDeriv (slvStarT D.φ η)) x := rfl
  rw [h1]
  exact slvGaugeAlg_smul _ Z c _ _ (atPoint (k := 3) η x)

namespace G2Datum
variable (D : G2Datum)

/-- `P_φ (c • η) = c • P_φ η`. -/
theorem ued_P_smul (c : ℝ) (a : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) :
    D.P (c • a) = c • D.P a := by
  funext x
  have h : atPoint (k := 4) (TauCeti.mextDeriv (c • a)) x = c • atPoint (k := 4) (TauCeti.mextDeriv a) x := by
    rw [TauCeti.mextDeriv_smul]; rfl
  have e : ∀ (L : Alt 3 →L[ℝ] Alt 4) (p : Alt 4) (u : Alt 3) (t s : ℝ),
      s • p - t • L (s • u) = s • (p - t • L u) := by
    intro L p u t s; rw [map_smul]; module
  show atPoint (k := 4) (TauCeti.mextDeriv (c • a)) x -
      D.τ₀ • fderiv ℝ Theta (atPoint (k := 3) D.φ x) (c • atPoint (k := 3) a x) =
      c • (atPoint (k := 4) (TauCeti.mextDeriv a) x -
        D.τ₀ • fderiv ℝ Theta (atPoint (k := 3) D.φ x) (atPoint (k := 3) a x))
  rw [h]
  exact e _ _ _ _ _

/-- `dΘ'(c • η) = c • dΘ'η`. -/
theorem ued_dThetaPrime_smul (c : ℝ) (a : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) :
    D.dThetaPrime (c • a) = c • D.dThetaPrime a := by
  let F4 : TauCeti.RoughForm 𝓘₇ D.M ℝ 4 :=
    fun x => (fderiv ℝ Theta (atPoint (k := 3) D.φ x) (atPoint (k := 3) a x) : Alt 4)
  have h : (c • F4 : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) =
      fun x => (fderiv ℝ Theta (atPoint (k := 3) D.φ x) (atPoint (k := 3) (c • a) x) : Alt 4) := by
    funext x
    exact (map_smul (fderiv ℝ Theta (atPoint (k := 3) D.φ x)) c (atPoint (k := 3) a x)).symm
  have h2 := TauCeti.mextDeriv_smul c F4
  rw [h] at h2
  exact h2

/-- `𝔤*(𝖳(c • η)) = c • 𝔤*(𝖳η)` for `C¹` `η`. -/
theorem ued_gaugeT_smul (c : ℝ) (a : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (ha : TauCeti.IsSmoothForm 𝓘₇ 1 a) : D.gaugeT (c • a) = c • D.gaugeT a := by
  funext x
  have e : ∀ i, gaugeFun D.φ (fun y => opTφ (D.φ y) ((c • a) y)) x (E7.e i) =
      c * gaugeFun D.φ (fun y => opTφ (D.φ y) (a y)) x (E7.e i) :=
    fun i => ued_gaugeFun_opT_smul D c a ha x _
  unfold gaugeT gaugeForm
  simp only [e, mul_smul]
  simp only [Pi.smul_apply]
  exact (Finset.smul_sum (r := c)).symm

/-- `Π_K (c • η) = c • Π_K η`. -/
theorem ued_PiK_smul (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (c : ℝ)
    (a : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) : D.PiK κ (c • a) = c • D.PiK κ a := by
  refine PiLp.ext fun b => ?_
  simp only [PiK, PiLp.smul_apply, smul_eq_mul]
  have e : ∀ z : TauCeti.WithMetric (formMetric D),
      inner3φ (D.φ z.ofWithMetric) ((c • a) z.ofWithMetric) (κ b z.ofWithMetric) =
      c * inner3φ (D.φ z.ofWithMetric) (a z.ofWithMetric) (κ b z.ofWithMetric) := fun z =>
    csn_inner3φ_smul_left _ _ _ c
  simp only [e, integral_const_mul]

end G2Datum

/-- Scaling of the norms entering `ED_contra_seq` under `η ↦ c • η`, `c > 0`, for a `C¹` form. -/
theorem ued_scale_data (H : L2Hyps D α δ) (i : ℕ) (η : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 3)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (c : ℝ) (hc : 0 < c) :
    (H.G.atlas i).weightedNorm 1 δ 0 (c • η) = ENNReal.ofReal c * (H.G.atlas i).weightedNorm 1 δ 0 η ∧
    (H.G.atlas i).weightedNorm 0 δ 1 ((D i).P (c • η)) =
      ENNReal.ofReal c * (H.G.atlas i).weightedNorm 0 δ 1 ((D i).P η) ∧
    (H.G.atlas i).weightedNorm 0 δ 1 ((D i).dThetaPrime (c • η)) =
      ENNReal.ofReal c * (H.G.atlas i).weightedNorm 0 δ 1 ((D i).dThetaPrime η) ∧
    (H.G.atlas i).weightedNorm 0 δ 1 ((D i).gaugeT (c • η)) =
      ENNReal.ofReal c * (H.G.atlas i).weightedNorm 0 δ 1 ((D i).gaugeT η) ∧
    ENNReal.ofReal ‖(D i).PiK (H.κ i) (c • η)‖ =
      ENNReal.ofReal c * ENNReal.ofReal ‖(D i).PiK (H.κ i) η‖ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [(H.G.atlas i).weightedNorm_one_smul δ 0 c η hη, abs_of_pos hc]
  · rw [(D i).ued_P_smul, (H.G.atlas i).weightedNorm_zero_smul, abs_of_pos hc]
  · rw [(D i).ued_dThetaPrime_smul, (H.G.atlas i).weightedNorm_zero_smul, abs_of_pos hc]
  · rw [(D i).ued_gaugeT_smul c η hη, (H.G.atlas i).weightedNorm_zero_smul, abs_of_pos hc]
  · rw [(D i).ued_PiK_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      ENNReal.ofReal_mul hc.le]

end Existence
end EinsteinSmallDiameter
