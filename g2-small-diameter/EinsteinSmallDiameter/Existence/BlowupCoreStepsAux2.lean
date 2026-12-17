import EinsteinSmallDiameter.Existence.BlowupCoreSteps

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

/-!
# Helpers of `BlowupCoreSteps.lean` (2): the core bridge for `phiNκ` and a translated chart

`bcsb_core_bridge`: `coreReading m y p = chartReading (q ↦ (t₀ + tProj q, chartY y (wProj q))) (phiNκ Y m.κ) p`
(generalisation of `core_bridge` to any `κ` and any translation `t₀`).
-/

namespace EinsteinSmallDiameter
namespace Existence
open Models Construction
local notation "𝓘₇" => 𝓘(ℝ, E7)
open ContinuousAlternatingMap

/-- Helper for `bcsb_core_bridge`. -/
theorem bcsb_mfderiv_coreChart (Y : CoreY) (m : CoreModel Y.ah) (t₀ : E3) (y : Y.ah.Y) (p w : E7) :
    mfderiv 𝓘₇ 𝓘₇ (fun q : E7 => (t₀ + (tProj q : E3), m.chartY y (wProj q))) p w =
      e37 (tProj w, (show E4 →L[ℝ] E4 from mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (m.chartY y) (wProj p)) (wProj w)) := by
  set M : E4 →L[ℝ] E4 := mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (m.chartY y) (wProj p) with hM
  set Φ : E7 → E3 × Y.ah.Y := fun q : E7 => (t₀ + (tProj q : E3), m.chartY y (wProj q)) with hΦ
  have hsm : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) (m.chartY y) (wProj p) :=
    ((m.chartY_smooth y).mdifferentiableAt (by simp))
  have hcont : ContinuousAt Φ p := by
    have h1 : Continuous (m.chartY y) := (m.chartY_smooth y).continuous
    have : Continuous Φ := by
      refine Continuous.prodMk (continuous_const.add tProj.continuous) (h1.comp wProj.continuous)
    exact this.continuousAt
  have hMd : HasFDerivAt (fun v : E4 => chartAt E4 (m.chartY y (wProj p)) (m.chartY y v)) M (wProj p) := by
    have h := hsm.hasMFDerivAt
    obtain ⟨-, h2⟩ := h
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h2
    have h3 : (↑(chartAt E4 (m.chartY y (wProj p))) ∘ m.chartY y) = (fun v : E4 => chartAt E4 (m.chartY y (wProj p)) (m.chartY y v)) := rfl
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, extChartAt, PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id, id_eq] at h2
    exact h2
  have hq := extChartAt_comp (I := 𝓘₇) (H' := ModelProd E3 E4) (M' := E3 × Y.ah.Y) (H := E7) (Φ p)
  have hw : ∀ z : E7, writtenInExtChartAt 𝓘₇ 𝓘₇ p Φ z =
      e37 (t₀ + tProj z, chartAt E4 (m.chartY y (wProj p)) (m.chartY y (wProj z))) := by
    intro z
    simp only [writtenInExtChartAt, Function.comp]
    rw [hq]
    simp [hΦ, chartedSpace_E34, Topology.IsOpenEmbedding.singletonChartedSpace, extChartAt_model_space_eq_id]
  let L : E7 →L[ℝ] E7 := (e37 : E3 × E4 →L[ℝ] E7).comp (tProj.prod (M.comp wProj))
  have hL : HasFDerivAt (fun z : E7 => e37 (t₀ + tProj z, chartAt E4 (m.chartY y (wProj p)) (m.chartY y (wProj z)))) L p := by
    have h1 : HasFDerivAt (fun z : E7 => (t₀ + tProj z, chartAt E4 (m.chartY y (wProj p)) (m.chartY y (wProj z))))
        (tProj.prod (M.comp wProj)) p :=
      (tProj.hasFDerivAt.const_add t₀).prodMk (hMd.comp p wProj.hasFDerivAt)
    exact (e37 : E3 × E4 →L[ℝ] E7).hasFDerivAt.comp p h1
  have hmf : HasMFDerivAt 𝓘₇ 𝓘₇ Φ p L := by
    refine ⟨hcont, ?_⟩
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
    have : writtenInExtChartAt 𝓘₇ 𝓘₇ p Φ = fun z : E7 => e37 (t₀ + tProj z, chartAt E4 (m.chartY y (wProj p)) (m.chartY y (wProj z))) := funext hw
    rw [this]
    exact hL
  rw [hmf.mfderiv]
  rfl



set_option maxHeartbeats 800000 in
/-- Core bridge. -/
theorem bcsb_core_bridge (Y : CoreY) (m : CoreModel Y.ah) (t₀ : E3) (y : Y.ah.Y) (p : E7) :
    coreReading m y p = chartReading (fun q : E7 => (t₀ + (tProj q : E3), m.chartY y (wProj q)))
      (phiNκ Y m.κ) p := by
  set Φ : E7 → E3 × Y.ah.Y := fun q : E7 => (t₀ + (tProj q : E3), m.chartY y (wProj q)) with hΦ
  set M : E4 →L[ℝ] E4 := mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (m.chartY y) (wProj p) with hM
  have hD : ∀ w, mfderiv 𝓘₇ 𝓘₇ Φ p w = e37 (tProj w, M (wProj w)) := fun w => bcsb_mfderiv_coreChart Y m t₀ y p w
  have hΦp : Φ p = (t₀ + tProj p, m.chartY y (wProj p)) := rfl
  -- the three `dx` forms
  have P1 : ∀ i : Fin 3, (atPoint (dxN Y i) (Φ p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ p) =
      elemForm (k := 1) ![![1, 2, 3] i] := by
    intro i
    ext v
    have hv : (fun j : Fin 1 => mfderiv 𝓘₇ 𝓘₇ Φ p (v j)) = ![mfderiv 𝓘₇ 𝓘₇ Φ p (v 0)] := by
      funext j; fin_cases j; rfl
    show TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction (F := ℝ) 𝓘₇ (fun q : E3 × Y.ah.Y => q.1 i)) (Φ p)
      (fun j => mfderiv 𝓘₇ 𝓘₇ Φ p (v j)) = _
    rw [hv, TauCeti.mextDeriv_ofFunction_apply]
    have h1 : ∀ w : E7, mfderiv 𝓘₇ 𝓘(ℝ, ℝ) (fun q : E3 × Y.ah.Y => q.1 i) (Φ p)
        (mfderiv 𝓘₇ 𝓘₇ Φ p w) = tProj w i := by
      intro w
      refine (mfderiv_coordFn Y (Φ p) i (mfderiv 𝓘₇ 𝓘₇ Φ p w)).trans ?_
      erw [hD w]
      rw [ContinuousLinearEquiv.symm_apply_apply]
    refine (h1 (v 0)).trans ?_
    exact (tProj_apply' (v 0) i).trans (elemForm_one' _ v).symm
  have P2 : ∀ i : Fin 3, (atPoint (WN Y i) (Φ p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ p) =
      ((Y.ah.W i).val (m.chartY y (wProj p))).compContinuousLinearMap (M.comp wProj) := by
    intro i
    ext v
    have h2 : ∀ w : E7, mfderiv 𝓘₇ 𝓘(ℝ, E4) (Prod.snd : E3 × Y.ah.Y → Y.ah.Y) (Φ p)
        (mfderiv 𝓘₇ 𝓘₇ Φ p w) = M (wProj w) := by
      intro w
      refine (mfderiv_sndCore Y (Φ p) (mfderiv 𝓘₇ 𝓘₇ Φ p w)).trans ?_
      erw [hD w]
      rw [ContinuousLinearEquiv.symm_apply_apply]
    show TauCeti.mpullback 𝓘₇ 𝓘(ℝ, E4) Prod.snd (Y.ah.W i).val (Φ p)
      (fun j => mfderiv 𝓘₇ 𝓘₇ Φ p (v j)) = ((Y.ah.W i).val (m.chartY y (wProj p)))
      (fun j => M (wProj (v j)))
    rw [TauCeti.mpullback_apply]
    congr 1
    funext j
    exact h2 (v j)
  have P3 : elemForm ![1, 2, 3] = (wedge (wedge (elemForm (k := 1) ![1]) (elemForm (k := 1) ![2]))
      (elemForm (k := 1) ![3]) : Alt 3) := by
    ext v
    rw [wedge3_apply, elemForm_apply3]
    simp only [elemForm_one', Matrix.cons_val_zero]
    ring
  set D : E7 →L[ℝ] E7 := mfderiv 𝓘₇ 𝓘₇ Φ p with hDdef
  have Pw : ∀ (a : E7 [⋀^Fin 1]→L[ℝ] ℝ) (b : E7 [⋀^Fin 2]→L[ℝ] ℝ),
      (wedge a b : Alt 3).compContinuousLinearMap D =
        wedge (a.compContinuousLinearMap D) (b.compContinuousLinearMap D) :=
    fun a b => (wedge_compContinuousLinearMap D a b).symm
  have Pw2 : ∀ (a : E7 [⋀^Fin 1]→L[ℝ] ℝ) (b : E7 [⋀^Fin 1]→L[ℝ] ℝ),
      (wedge a b : E7 [⋀^Fin 2]→L[ℝ] ℝ).compContinuousLinearMap D =
        wedge (a.compContinuousLinearMap D) (b.compContinuousLinearMap D) :=
    fun a b => (wedge_compContinuousLinearMap D a b).symm
  have hphi : phiNκ Y m.κ (Φ p) = (wedge (wedge (atPoint (dxN Y 0) (Φ p)) (atPoint (dxN Y 1) (Φ p)))
      (atPoint (dxN Y 2) (Φ p)) : Alt 3) +
      ∑ i, (m.κ ^ 2) • (wedge (atPoint (dxN Y i) (Φ p)) (atPoint (WN Y i) (Φ p)) : Alt 3) := rfl
  have hcr : chartReading Φ (phiNκ Y m.κ) p = (phiNκ Y m.κ (Φ p)).compContinuousLinearMap D := rfl
  have hsmul : ∀ (c : ℝ) (a : Alt 3), (c • a).compContinuousLinearMap D =
      c • a.compContinuousLinearMap D :=
    fun c a => map_smul (ContinuousAlternatingMap.compContinuousLinearMapₗ D) c a
  have Pg : ∀ {k l : ℕ} (a : E7 [⋀^Fin k]→L[ℝ] ℝ) (b : E7 [⋀^Fin l]→L[ℝ] ℝ),
      (wedge a b).compContinuousLinearMap D =
        wedge (a.compContinuousLinearMap D) (b.compContinuousLinearMap D) :=
    fun a b => (wedge_compContinuousLinearMap D a b).symm
  have hadd : ∀ (a b : Alt 3), (a + b).compContinuousLinearMap D =
      a.compContinuousLinearMap D + b.compContinuousLinearMap D :=
    fun a b => map_add (ContinuousAlternatingMap.compContinuousLinearMapₗ D) a b
  have hsum : ∀ (f : Fin 3 → Alt 3), (∑ i, f i).compContinuousLinearMap D =
      ∑ i, (f i).compContinuousLinearMap D :=
    fun f => map_sum (ContinuousAlternatingMap.compContinuousLinearMapₗ D) f _
  have e0 : (atPoint (dxN Y 0) (Φ p)).compContinuousLinearMap D = elemForm (k := 1) ![1] := P1 0
  have e1 : (atPoint (dxN Y 1) (Φ p)).compContinuousLinearMap D = elemForm (k := 1) ![2] := P1 1
  have e2 : (atPoint (dxN Y 2) (Φ p)).compContinuousLinearMap D = elemForm (k := 1) ![3] := P1 2
  rw [hcr, hphi]
  erw [hadd, hsum]
  simp only [hsmul]
  unfold coreReading
  congr 1
  · rw [Pg, Pg, e0, e1, e2, ← P3]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pg]
    erw [P1 i, P2 i]
    simp
    rfl


end Existence
end EinsteinSmallDiameter
