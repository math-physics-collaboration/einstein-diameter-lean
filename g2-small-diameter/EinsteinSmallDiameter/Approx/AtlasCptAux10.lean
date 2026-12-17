import EinsteinSmallDiameter.Approx.AtlasCptAux8
import EinsteinSmallDiameter.Approx.PointRefChartsBase

/-!
# Core compact pieces: a finite family of normalised charts covering a sublevel set of `r_Y`

`CptYData AH ρ η δ C` (a Prop depending only on the package, so that it transports along `(Is N).AH = Yc.ah`) and
`acpt_ydata`: for every `ρ`, `η > 0` there are `δ > 0`, `C` with `CptYData AH ρ η δ C`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Phi1RR2

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The normalised chart `z ↦ (extChartAt yc).symm (ext yc yc + A z)` centred at `yc`. -/
noncomputable def cptF (AH : AtiyahHitchinData) (yc : AH.Y) (A : E4 ≃L[ℝ] E4) (z : E4) : AH.Y :=
  (extChartAt 𝓘₄ yc).symm (extChartAt 𝓘₄ yc yc + A z)

/-- Finitely many good normalised charts, with radii `≥ δ` (the good balls have radius `3δᵢ`), `C³` bound `C` of the readings of `W`,
`r_Y < ρ + η` on the good balls, covering `{r_Y ≤ ρ}` by the balls of radius `δᵢ`. -/
def CptYData (AH : AtiyahHitchinData) (ρ η δmin C : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (yc : ι → AH.Y) (A : ι → (E4 ≃L[ℝ] E4)) (δ : ι → ℝ),
    (∀ i, δmin ≤ δ i) ∧
    (∀ i, ∀ z ∈ closedBall (0 : E4) (3 * δ i),
      extChartAt 𝓘₄ (yc i) (yc i) + A i z ∈ (extChartAt 𝓘₄ (yc i)).target ∧
      AH.r (cptF AH (yc i) (A i) z) < ρ + η ∧
      (∀ w : E4, (1 / 2) * ‖w‖ ^ 2 ≤ ‖mfderiv 𝓘₄ 𝓘₄ (cptF AH (yc i) (A i)) z w‖ ^ 2 ∧
        ‖mfderiv 𝓘₄ 𝓘₄ (cptF AH (yc i) (A i)) z w‖ ^ 2 ≤ 2 * ‖w‖ ^ 2) ∧
      ∀ l : Fin 3, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (cptWReadG AH (cptF AH (yc i) (A i)) l) z‖ ≤ C) ∧
    (∀ y : AH.Y, AH.r y ≤ ρ → ∃ i, ∃ z : E4, ‖z‖ < δ i ∧ cptF AH (yc i) (A i) z = y)

theorem acpt_ydata (AH : AtiyahHitchinData) (ρ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δmin : ℝ, 0 < δmin ∧ ∃ C : ℝ, 0 ≤ C ∧ CptYData AH ρ η δmin C := by
  classical
  have hpt : ∀ y : AH.Y, ∃ A : E4 ≃L[ℝ] E4, ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
      cptF AH y A 0 = y ∧ ∀ z ∈ closedBall (0 : E4) δ,
        extChartAt 𝓘₄ y y + A z ∈ (extChartAt 𝓘₄ y).target ∧
        |AH.r (cptF AH y A z) - AH.r y| < η ∧
        (∀ w : E4, (1 / 2) * ‖w‖ ^ 2 ≤ ‖mfderiv 𝓘₄ 𝓘₄ (cptF AH y A) z w‖ ^ 2 ∧
          ‖mfderiv 𝓘₄ 𝓘₄ (cptF AH y A) z w‖ ^ 2 ≤ 2 * ‖w‖ ^ 2) ∧
        ∀ l : Fin 3, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (cptWReadG AH (cptF AH y A) l) z‖ ≤ C :=
    fun y => acpt_point_chart AH y y (mem_extChartAt_source y) hη
  choose A δ hδ C hC0 h0 hgood using hpt
  set N : AH.Y → Set AH.Y := fun y =>
    {y' | y' ∈ (extChartAt 𝓘₄ y).source ∧ ‖(A y).symm (extChartAt 𝓘₄ y y' - extChartAt 𝓘₄ y y)‖ < δ y / 3}
    with hN
  have hNo : ∀ y, IsOpen (N y) := by
    intro y
    have hc : ContinuousOn (fun y' => ‖(A y).symm (extChartAt 𝓘₄ y y' - extChartAt 𝓘₄ y y)‖)
        (extChartAt 𝓘₄ y).source :=
      (continuous_norm.comp ((A y).symm.continuous.comp
        (continuous_id.sub continuous_const))).comp_continuousOn (continuousOn_extChartAt y)
    have := hc.isOpen_inter_preimage (isOpen_extChartAt_source y) (isOpen_Iio (a := δ y / 3))
    simpa [hN, Set.inter_def, and_comm] using this
  have hNm : ∀ y, y ∈ N y := fun y => ⟨mem_extChartAt_source y, by simp [hδ y]⟩
  have hK := AHEndAux.sublevel_compact AH ρ
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover N (fun y _ => (hNo y).mem_nhds (hNm y))
  obtain ⟨δmin, hδmin, hle⟩ : ∃ δmin : ℝ, 0 < δmin ∧ ∀ i ∈ t, δmin ≤ δ i / 3 := by
    by_cases ht : t.Nonempty
    · obtain ⟨i0, hi0, hmin⟩ := t.exists_min_image (fun i => δ i / 3) ht
      exact ⟨δ i0 / 3, by linarith [hδ i0], hmin⟩
    · exact ⟨1, one_pos, fun i hi => (ht ⟨i, hi⟩).elim⟩
  refine ⟨δmin, hδmin, ∑ i ∈ t, C i, Finset.sum_nonneg fun i _ => hC0 i, ?_⟩
  refine ⟨↥t, inferInstance, fun i => (i : AH.Y), fun i => A i, fun i => δ i / 3, fun i => hle i i.2, ?_, ?_⟩
  · intro i z hz
    have hz' : z ∈ closedBall (0 : E4) (δ i) := by
      refine closedBall_subset_closedBall (le_of_eq ?_) hz
      ring
    obtain ⟨h1, h2, h3, h4⟩ := hgood i z hz'
    refine ⟨h1, ?_, h3, fun l j hj => (h4 l j hj).trans ?_⟩
    · have hr : AH.r (i : AH.Y) ≤ ρ := htK i i.2
      have := (abs_lt.1 h2).2
      linarith
    · exact Finset.single_le_sum (f := C) (fun j _ => hC0 j) i.2
  · intro y hy
    have := hcov hy
    simp only [Set.mem_iUnion] at this
    obtain ⟨i, hi, hyN⟩ := this
    refine ⟨⟨i, hi⟩, (A i).symm (extChartAt 𝓘₄ i y - extChartAt 𝓘₄ i i), hyN.2, ?_⟩
    show (extChartAt 𝓘₄ i).symm (extChartAt 𝓘₄ i i + A i ((A i).symm (extChartAt 𝓘₄ i y - extChartAt 𝓘₄ i i))) = y
    rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
    exact (extChartAt 𝓘₄ i).left_inv hyN.1

end Approx
end EinsteinSmallDiameter
