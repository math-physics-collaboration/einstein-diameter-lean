import EinsteinSmallDiameter.Existence.SpacesWeighted
import EinsteinSmallDiameter.Existence.GaugeOperators
import EinsteinSmallDiameter.Existence.CoreLiouville
import EinsteinSmallDiameter.Existence.SpacesLeavesAux
import EinsteinSmallDiameter.Existence.SpacesLeavesAux2
import EinsteinSmallDiameter.Existence.SpacesLeavesAux4

/-!
# Geometric lemmas of the construction of the spaces

The statements below are the geometric inputs of
`exists_spaces` that are not routine Euclidean analysis. Each is TRUE for the data of
`G2Datum`/`ScaleAtlas`.

* G1 (smooth forms have finite weighted norms) is the hypothesis `ScaleAtlas.SmoothFinite`;
* G2 `gaugeCondT_add`, `gaugeCondT_smul`, `codiff1_add`, `codiff1_smul`: the gauge condition
  and `d*` are linear on `C¹` forms;
* G3 `gaugeCondT_of_tendsto`, `codiff1_of_tendsto`: they pass to limits in `C^{1,α}_δ`;
* G5 `isSmoothForm_flatφ`, `exists_flatφ_eq`: `V ↦ V♭` preserves smoothness and is onto.
-/

open Metric Set Filter
open scoped NNReal ENNReal Manifold ContDiff Topology

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **Lemma G2 (the gauge functional is additive on `C¹` forms).** Proof: `y ↦ ∗_φ𝖳_φη(y)` is a
`C¹` form for `C¹` `η` (pointwise linear in `η(y)` with coefficients smooth in `φ(y)`: smoothness
of `w ↦ starφ w ∘ opTφ w` on positive forms from `exists_local_frame` and the frame independence
of `transport3`/`starφ` (`G2Frame.lean`)), so `TauCeti.mextDeriv` is additive on these forms
(`mextDeriv_add` for differentiable forms); `opTφ w`, `starφ w`, `inner2φ w`, `inner3φ w` are
linear. -/
theorem gaugeFun_opT_add (D : G2Datum) (η ζ : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) (x : D.M) (Z : E7) :
    gaugeFun D.φ (fun y => opTφ (D.φ y) ((η + ζ) y)) x Z =
      gaugeFun D.φ (fun y => opTφ (D.φ y) (η y)) x Z +
        gaugeFun D.φ (fun y => opTφ (D.φ y) (ζ y)) x Z := by
  have hφ1 : TauCeti.IsSmoothForm 𝓘₇ 1 D.φ := D.smooth.of_le (by simp)
  have hF : ∀ ξ : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ 1 ξ →
      TauCeti.IsSmoothForm 𝓘₇ 1 (slvStarT D.φ ξ) :=
    fun ξ hξ => slv_isSmoothForm_natural
      (fun w β => starφ w three_add_four (opTφ w β)) slv_contDiffOn_starOpT slv_nat_starOpT
      D.φ hφ1 D.positive ξ hξ
  have hd : ∀ ξ : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ 1 ξ →
      DifferentiableWithinAt ℝ (TauCeti.RoughForm.inChartAt (slvStarT D.φ ξ) x)
        (Set.range 𝓘₇) (extChartAt 𝓘₇ x x) :=
    fun ξ hξ => ((hF ξ hξ).contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)
  have hmd : TauCeti.mextDeriv (slvStarT D.φ (η + ζ)) x =
      TauCeti.mextDeriv (slvStarT D.φ η) x + TauCeti.mextDeriv (slvStarT D.φ ζ) x := by
    rw [slvStarT_add]; exact TauCeti.mextDeriv_add (hd η hη) (hd ζ hζ)
  rw [slv_gaugeFun_eq, slv_gaugeFun_eq, slv_gaugeFun_eq]
  have hmd' : atPoint (k := 5) (TauCeti.mextDeriv (slvStarT D.φ (η + ζ))) x =
      atPoint (k := 5) (TauCeti.mextDeriv (slvStarT D.φ η)) x +
        atPoint (k := 5) (TauCeti.mextDeriv (slvStarT D.φ ζ)) x := hmd
  rw [hmd']
  exact slvGaugeAlg_add _ Z _ _ _ (atPoint (k := 3) η x) (atPoint (k := 3) ζ x)

/-- **Lemma G2 (the gauge functional is homogeneous).** As `gaugeFun_opT_add` (for `c • η` the
`C¹` hypothesis is needed for `mextDeriv (c • β) = c • mextDeriv β` only through the same
smoothness of `∗_φ𝖳_φη`). -/
theorem gaugeFun_opT_smul (D : G2Datum) (c : ℝ) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (x : D.M) (Z : E7) :
    gaugeFun D.φ (fun y => opTφ (D.φ y) ((c • η) y)) x Z =
      c * gaugeFun D.φ (fun y => opTφ (D.φ y) (η y)) x Z := by
  rw [slv_gaugeFun_eq, slv_gaugeFun_eq, slvStarT_smul, TauCeti.mextDeriv_smul]
  have h1 : atPoint (k := 5) (c • TauCeti.mextDeriv (slvStarT D.φ η)) x =
      c • atPoint (k := 5) (TauCeti.mextDeriv (slvStarT D.φ η)) x := rfl
  rw [h1]
  exact slvGaugeAlg_smul _ Z c _ _ (atPoint (k := 3) η x)

/-- **Lemma G2 (`d*` is additive on `C¹` 1-forms).** As `gaugeCondT_add`, with
`w ↦ starφ w` (degree 1) smooth on positive forms. -/
theorem codiff1_add (D : G2Datum) (a b : TauCeti.RoughForm 𝓘₇ D.M ℝ 1)
    (ha : TauCeti.IsSmoothForm 𝓘₇ 1 a) (hb : TauCeti.IsSmoothForm 𝓘₇ 1 b) (x : D.M) :
    codiff1 D.φ (a + b) x = codiff1 D.φ a x + codiff1 D.φ b x := by
  have hφ1 : TauCeti.IsSmoothForm 𝓘₇ 1 D.φ := D.smooth.of_le (by simp)
  have hF : ∀ ξ : TauCeti.RoughForm 𝓘₇ D.M ℝ 1, TauCeti.IsSmoothForm 𝓘₇ 1 ξ →
      TauCeti.IsSmoothForm 𝓘₇ 1 (slvStar1 D.φ ξ) :=
    fun ξ hξ => slv_isSmoothForm_natural
      (fun w β => starφ w one_add_six β) (slv_contDiffOn_starφ one_add_six)
      (slv_nat_starφ one_add_six) D.φ hφ1 D.positive ξ hξ
  have hd : ∀ ξ : TauCeti.RoughForm 𝓘₇ D.M ℝ 1, TauCeti.IsSmoothForm 𝓘₇ 1 ξ →
      DifferentiableWithinAt ℝ (TauCeti.RoughForm.inChartAt (slvStar1 D.φ ξ) x)
        (Set.range 𝓘₇) (extChartAt 𝓘₇ x x) :=
    fun ξ hξ => ((hF ξ hξ).contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)
  have hmd : TauCeti.mextDeriv (slvStar1 D.φ (a + b)) x =
      TauCeti.mextDeriv (slvStar1 D.φ a) x + TauCeti.mextDeriv (slvStar1 D.φ b) x := by
    rw [slvStar1_add]; exact TauCeti.mextDeriv_add (hd a ha) (hd b hb)
  have hmd' : atPoint (k := 7) (TauCeti.mextDeriv (slvStar1 D.φ (a + b))) x =
      atPoint (k := 7) (TauCeti.mextDeriv (slvStar1 D.φ a)) x +
        atPoint (k := 7) (TauCeti.mextDeriv (slvStar1 D.φ b)) x := hmd
  show slvCod1 (atPoint (k := 3) D.φ x)
        (atPoint (k := 7) (TauCeti.mextDeriv (slvStar1 D.φ (a + b))) x) =
    slvCod1 (atPoint (k := 3) D.φ x) (atPoint (k := 7) (TauCeti.mextDeriv (slvStar1 D.φ a)) x) +
    slvCod1 (atPoint (k := 3) D.φ x) (atPoint (k := 7) (TauCeti.mextDeriv (slvStar1 D.φ b)) x)
  rw [hmd']
  exact slvCod1_add _ _ _

/-- **Lemma G2 (`d*` is homogeneous on `C¹` 1-forms).** -/
theorem codiff1_smul (D : G2Datum) (c : ℝ) (a : TauCeti.RoughForm 𝓘₇ D.M ℝ 1)
    (ha : TauCeti.IsSmoothForm 𝓘₇ 1 a) (x : D.M) :
    codiff1 D.φ (c • a) x = c * codiff1 D.φ a x := by
  show slvCod1 (atPoint (k := 3) D.φ x)
        (atPoint (k := 7) (TauCeti.mextDeriv (slvStar1 D.φ (c • a))) x) =
    c * slvCod1 (atPoint (k := 3) D.φ x) (atPoint (k := 7) (TauCeti.mextDeriv (slvStar1 D.φ a)) x)
  rw [slvStar1_smul, TauCeti.mextDeriv_smul]
  have h1 : atPoint (k := 7) (c • TauCeti.mextDeriv (slvStar1 D.φ a)) x =
      c • atPoint (k := 7) (TauCeti.mextDeriv (slvStar1 D.φ a)) x := rfl
  rw [h1]
  exact slvCod1_smul _ _ _

/-- **Lemma G5 (`V♭` of a smooth vector field is a smooth form).** Proof: `V♭ = g_φ(V, ·)` with
`g_φ` smooth (`exists_local_frame`, frame independence of the metric `norm_frame_apply_eq`),
`V` smooth as a section of the tangent bundle. -/
theorem isSmoothForm_flatφ (D : G2Datum) (V : (x : D.M) → TangentSpace 𝓘₇ x)
    (hV : ContMDiff 𝓘₇ (𝓘(ℝ, E7).prod 𝓘(ℝ, E7)) ∞
      (fun x => (⟨x, V x⟩ : TangentBundle 𝓘₇ D.M))) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (flatφ D.φ V) :=
  slv_isSmoothForm_flatφ D V hV

namespace ScaleAtlas

variable {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)

/- Lemma G1 ("every smooth form has finite weighted norm") is not stated here: it is the
hypothesis `ScaleAtlas.SmoothFinite` (`Existence/AtlasSmoothFinite.lean`), a field of `L2Hyps`, supplied for the
concrete atlas by `Approx.fam_smoothFinite`. -/

/-- **Lemma G3 (the gauge condition is closed in `C^{1,α}_δ`).** If `C¹` forms `u n` satisfy
`𝔤*_φ(𝖳_φ u_n) = 0` and `‖l - u n‖_{C^{1,α}_δ} → 0` with `l` a `C¹` form, then `l` satisfies it.
Proof: fix `x`; the weight at `x` is a positive constant, so the scaled readings
`ρ(x)^{-3}Φ_x^*(l - u_n)` and their first derivatives tend to `0` uniformly on `B`, in particular
at `p = 0`. By `chartReading_mextDeriv` (with `Φ_x(0) = x`, `DΦ_x(0)` invertible) the value
`gaugeFun φ (𝖳η) x Z` is a fixed continuous function of the 1-jet at `0` of the reading of `η`
(linear in it, with coefficients built from the 1-jet of the reading of the smooth `φ`:
`∗_{w}`, `𝖳_{w}`, `g_w` are smooth in positive `w`, by `exists_local_frame` and frame
independence). Hence `gaugeFun φ (𝖳 u_n) x Z → gaugeFun φ (𝖳 l) x Z`, and the limit of zeros is
zero. Needs G2 (linearity, to write `gaugeFun(𝖳l) - gaugeFun(𝖳u_n) = gaugeFun(𝖳(l - u_n))`). -/
theorem gaugeCondT_of_tendsto (hc₀ : 0 < c₀) (δ : ℝ) (u : ℕ → TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (l : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hu : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (u n))
    (hl : TauCeti.IsSmoothForm 𝓘₇ 1 l) (hg : ∀ n, GaugeCondT D.φ (u n))
    (ht : Tendsto (fun n => A.weightedNorm 1 δ 0 (l - u n)) atTop (𝓝 0)) :
    GaugeCondT D.φ l := by
  intro x Z
  obtain ⟨Ξ, hΞc, hΞ⟩ := A.slv_gauge_jet hc₀ x Z
  have hwC : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (l - u n) := fun n => by
    have := hl.add (hu n).neg
    rwa [← sub_eq_add_neg] at this
  have hsum : ∀ n, gaugeFun D.φ (fun y => opTφ (D.φ y) (l y)) x Z =
      Ξ (chartReading (A.chart x) (l - u n) 0, fderiv ℝ (chartReading (A.chart x) (l - u n)) 0) := by
    intro n
    have h := gaugeFun_opT_add D (u n) (l - u n) (hu n) (hwC n) x Z
    have e : u n + (l - u n) = l := add_sub_cancel _ _
    rw [e, hg n x Z, zero_add, hΞ _ (hwC n)] at h
    exact h
  have hlim := (hΞc.tendsto (0, 0)).comp (A.slv_jet_tendsto hc₀ δ 0 (fun n => l - u n) hwC ht x)
  have hΞ0 : Ξ (0, 0) = 0 := by
    have h2 := hΞ ((0 : ℝ) • l) (hl.smul 0)
    rw [gaugeFun_opT_smul D 0 l hl x Z, zero_mul] at h2
    have e1 : chartReading (A.chart x) ((0 : ℝ) • l) = 0 := by
      funext p; rw [chartReading_smul]; simp
    rw [e1] at h2
    simpa using h2.symm
  have hconst : Tendsto (fun _ : ℕ => gaugeFun D.φ (fun y => opTφ (D.φ y) (l y)) x Z) atTop
      (𝓝 (gaugeFun D.φ (fun y => opTφ (D.φ y) (l y)) x Z)) := tendsto_const_nhds
  have := tendsto_nhds_unique (hconst.congr (fun n => hsum n)) (hΞ0 ▸ hlim)
  exact this

/-- **Lemma G3' (`d*V♭ = 0` is closed in `C^{1,α}_δ`).** As `gaugeCondT_of_tendsto`, for the
codifferential of 1-forms. -/
theorem codiff1_of_tendsto (hc₀ : 0 < c₀) (δ : ℝ) (u : ℕ → TauCeti.RoughForm 𝓘₇ D.M ℝ 1)
    (l : TauCeti.RoughForm 𝓘₇ D.M ℝ 1) (hu : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (u n))
    (hl : TauCeti.IsSmoothForm 𝓘₇ 1 l) (hg : ∀ n x, codiff1 D.φ (u n) x = 0)
    (ht : Tendsto (fun n => A.weightedNorm 1 δ 0 (l - u n)) atTop (𝓝 0)) :
    ∀ x, codiff1 D.φ l x = 0 := by
  intro x
  obtain ⟨Ξ, hΞc, hΞ⟩ := A.slv_cod_jet hc₀ x
  have hwC : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (l - u n) := fun n => by
    have := hl.add (hu n).neg
    rwa [← sub_eq_add_neg] at this
  have hsum : ∀ n, codiff1 D.φ l x =
      Ξ (chartReading (A.chart x) (l - u n) 0, fderiv ℝ (chartReading (A.chart x) (l - u n)) 0) := by
    intro n
    have h := codiff1_add D (u n) (l - u n) (hu n) (hwC n) x
    have e : u n + (l - u n) = l := add_sub_cancel _ _
    rw [e, hg n x, zero_add, hΞ _ (hwC n)] at h
    exact h
  have hlim := (hΞc.tendsto (0, 0)).comp (A.slv_jet_tendsto hc₀ δ 0 (fun n => l - u n) hwC ht x)
  have hΞ0 : Ξ (0, 0) = 0 := by
    have h2 := hΞ ((0 : ℝ) • l) (hl.smul 0)
    rw [codiff1_smul D 0 l hl x, zero_mul] at h2
    have e1 : chartReading (A.chart x) ((0 : ℝ) • l) = 0 := by
      funext p; rw [chartReading_smul]; simp
    rw [e1] at h2
    simpa using h2.symm
  have hconst : Tendsto (fun _ : ℕ => codiff1 D.φ l x) atTop (𝓝 (codiff1 D.φ l x)) :=
    tendsto_const_nhds
  exact tendsto_nhds_unique (hconst.congr (fun n => hsum n)) (hΞ0 ▸ hlim)

end ScaleAtlas

end Existence
end EinsteinSmallDiameter
