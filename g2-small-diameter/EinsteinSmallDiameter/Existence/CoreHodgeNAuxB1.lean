import EinsteinSmallDiameter.Existence.CoreFrame
import EinsteinSmallDiameter.Existence.CoreProduct
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity

/-!
# Helpers for `CoreHodgeN.lean`, second group

Slices of forms on `N = ℝ³ × Y`: the pointwise norm bound `slice_inner_le_aux`, the continuity of the
norm of a slice `slice_inner_continuous_aux`, and the chart formula `mfderiv_chart_incl`.
This file does not import `CoreHodgeN.lean`.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreHodgeNAuxB
open Construction CoreProduct CoreFrame

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)


theorem adaptedCoords_incYL (p : E3 × Y.ah.Y) (j : Fin 7) (v : TangentSpace 𝓘₄ p.2) :
    adaptedCoords Y p j (incYL v) =
      if h : (j : ℕ) < 3 then 0 else
        ⟪adaptedBasis Y p.2 ⟨j - 3, by have := j.2; omega⟩, v⟫_ℝ := by
  unfold adaptedCoords
  have h0 : incYL v = e37 ((0 : E3), v) := rfl
  have : e37.symm (incYL v) = (0, v) := by
    rw [h0]; exact e37.symm_apply_apply _
  split_ifs <;> simp [this]

theorem norm_adaptedMap_incYL_le (p : E3 × Y.ah.Y) (a : Fin 4) :
    ‖adaptedMap Y p (incYL (adaptedBasis Y p.2 a))‖ ≤ 1 := by
  have hc : ∀ j : Fin 7, adaptedCoords Y p j (incYL (adaptedBasis Y p.2 a)) =
      if (j : ℕ) = a + 3 then 1 else 0 := by
    intro j
    rw [adaptedCoords_incYL]
    split_ifs with h1 h2 h2
    · omega
    · rfl
    · have := orthonormal_iff_ite.mp (adaptedBasis Y p.2).orthonormal (⟨j - 3, by have := j.2; omega⟩ : Fin 4) a
      rw [this]
      rw [if_pos (by simp [Fin.ext_iff]; omega)]
    · have := orthonormal_iff_ite.mp (adaptedBasis Y p.2).orthonormal (⟨j - 3, by have := j.2; omega⟩ : Fin 4) a
      rw [this]
      rw [if_neg (by simp [Fin.ext_iff]; omega)]
  have hsq : ‖adaptedMap Y p (incYL (adaptedBasis Y p.2 a))‖ ^ 2 ≤ 1 := by
    rw [E7.norm_sq_eq]
    simp only [adaptedMap_apply, adaptedFun, E7.coord_ofFun, Fin.sum_univ_seven]
    simp only [hc]
    fin_cases a <;> simp [signN, permN]
  nlinarith [norm_nonneg (adaptedMap Y p (incYL (adaptedBasis Y p.2 a)))]

theorem slice_inner_le_aux (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k) (x : E3)
    (y : Y.ah.Y), TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) k (sliceY Y ζ x y)
      (sliceY Y ζ x y) ≤ (K * formNorm (phiN Y (x, y)) (ζ (x, y))) ^ 2 := by
  refine ⟨4, by norm_num, fun ζ x y => ?_⟩
  set N := formNorm (phiN Y (x, y)) (ζ (x, y)) with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have key : ∀ s : Set.powersetCard (Fin 4) k,
      (sliceY Y ζ x y (adaptedBasis Y y ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) ^ 2 ≤ N ^ 2 := by
    intro s
    have h1 : sliceY Y ζ x y (adaptedBasis Y y ∘ Set.powersetCard.ofFinEmbEquiv.symm s) =
        (pullAlt (((adaptedMap Y (x, y)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (atPoint ζ (x, y) : Alt k))
          (fun i => adaptedMap Y (x, y) (incYL (adaptedBasis Y y
            (Set.powersetCard.ofFinEmbEquiv.symm s i)))) := by
      rw [pullAlt_apply]
      simp [sliceY, atPoint]
      rfl
    have h2 := (pullAlt (((adaptedMap Y (x, y)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (atPoint ζ (x, y) : Alt k)).le_opNorm
      (fun i => adaptedMap Y (x, y) (incYL (adaptedBasis Y y
            (Set.powersetCard.ofFinEmbEquiv.symm s i))))
    have h3 : ∏ i, ‖adaptedMap Y (x, y) (incYL (adaptedBasis Y y
            (Set.powersetCard.ofFinEmbEquiv.symm s i)))‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_adaptedMap_incYL_le Y (x, y) _)
    rw [h1]
    have h4 : |(pullAlt (((adaptedMap Y (x, y)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (atPoint ζ (x, y) : Alt k))
          (fun i => adaptedMap Y (x, y) (incYL (adaptedBasis Y y
            (Set.powersetCard.ofFinEmbEquiv.symm s i))))| ≤ N := by
      rw [← Real.norm_eq_abs]
      refine h2.trans ?_
      have hf : N = ‖pullAlt (((adaptedMap Y (x, y)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (atPoint ζ (x, y) : Alt k)‖ :=
        formNorm_phiN Y (x, y) _
      rw [hf]
      calc _ ≤ ‖pullAlt (((adaptedMap Y (x, y)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (atPoint ζ (x, y) : Alt k)‖ * 1 :=
            mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ = _ := mul_one _
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg hN0])
  rw [TauCeti.alternatingFormInner_eq_sum (adaptedBasis Y y)]
  calc _ ≤ ∑ s : Set.powersetCard (Fin 4) k, N ^ 2 := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [← sq]; exact key s
    _ = (Fintype.card (Set.powersetCard (Fin 4) k) : ℝ) * N ^ 2 := by simp
    _ ≤ 16 * N ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have : Fintype.card (Set.powersetCard (Fin 4) k) ≤ 16 := by
          have := Fintype.card_le_of_injective
            (fun s : Set.powersetCard (Fin 4) k => (s : Finset (Fin 4))) Subtype.val_injective
          simpa [Fintype.card_finset] using this
        exact_mod_cast this
    _ = _ := by ring



theorem mem_extChartAt_source_cp (q0 p : E3 × Y.ah.Y) :
    p ∈ (extChartAt 𝓘₇ q0).source ↔ p.2 ∈ (chartAt E4 q0.2).source := by
  have hq := extChartAt_comp (I := 𝓘₇) (H' := ModelProd E3 E4) (M' := E3 × Y.ah.Y) (H := E7) q0
  rw [hq]
  simp [chartedSpace_E34, Topology.IsOpenEmbedding.singletonChartedSpace, extChartAt_model_space_eq_id]

theorem mfderiv_chart_incl (q0 : E3 × Y.ah.Y) (x : E3) (y : Y.ah.Y)
    (hy : y ∈ (chartAt E4 q0.2).source) (v : TangentSpace 𝓘₄ y) :
    mfderiv 𝓘₇ 𝓘₇ (extChartAt 𝓘₇ q0) (x, y) (incYL v) =
      e37 ((0 : E3), mfderiv 𝓘₄ 𝓘₄ (extChartAt 𝓘₄ q0.2) y v) := by
  have hA : MDifferentiableAt 𝓘₇ 𝓘₇ (extChartAt 𝓘₇ q0) (incl Y x y) := by
    refine (contMDiffAt_extChartAt' (I := 𝓘₇) (n := ∞) ?_).mdifferentiableAt (by simp)
    have := (mem_extChartAt_source_cp Y q0 (incl Y x y)).2 hy
    simpa [extChartAt] using this
  have hI : MDifferentiableAt 𝓘₄ 𝓘₇ (incl Y x) y :=
    ((contMDiff_incl_aux Y x) y).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (I := 𝓘₄) (I' := 𝓘₇) (I'' := 𝓘₇) y hA hI
  have hc' := congrArg (fun L => L v) hc
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at hc'
  have hi := mfderiv_incl Y x y v
  rw [hi] at hc'
  have hfun : (extChartAt 𝓘₇ q0 ∘ incl Y x) = fun y => e37 (x, extChartAt 𝓘₄ q0.2 y) := by
    funext y'
    simp only [Function.comp, incl]
    rw [extChartAt_cp]
    rfl
  have hE : MDifferentiableAt 𝓘₄ 𝓘₄ (extChartAt 𝓘₄ q0.2) y :=
    (contMDiffAt_extChartAt' (I := 𝓘₄) (n := ∞) (by simpa using hy)).mdifferentiableAt (by simp)
  have hg : HasFDerivAt (fun z : E4 => e37 (x, z)) incYL (extChartAt 𝓘₄ q0.2 y) := by
    have h1 : HasFDerivAt (fun z : E4 => ((x, z) : E3 × E4)) (ContinuousLinearMap.inr ℝ E3 E4) (extChartAt 𝓘₄ q0.2 y) :=
      (hasFDerivAt_const x _).prodMk (hasFDerivAt_id _)
    exact (e37 : E3 × E4 →L[ℝ] E7).hasFDerivAt.comp _ h1
  have hm := (hg.hasMFDerivAt).comp y hE.hasMFDerivAt
  have hm2 : HasMFDerivAt 𝓘₄ 𝓘₇ (extChartAt 𝓘₇ q0 ∘ incl Y x) y
      (incYL ∘SL mfderiv 𝓘₄ 𝓘₄ (extChartAt 𝓘₄ q0.2) y) := by
    rw [hfun]; exact hm
  rw [hm2.mfderiv] at hc'
  exact hc'.symm

theorem triv_snd_tangent {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (q0 q : M) (w : TangentSpace I q) (hq : q ∈ (chartAt H q0).source) :
    (trivializationAt E (TangentSpace I) q0 ⟨q, w⟩).2 = mfderiv I 𝓘(ℝ, E) (extChartAt I q0) q w := by
  rw [TangentBundle.trivializationAt_apply]
  have hd : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I q0) q :=
    (contMDiffAt_extChartAt' (I := I) (n := ∞) hq).mdifferentiableAt (by simp)
  rw [mfderiv, if_pos hd]
  simp [writtenInExtChartAt, extChartAt_model_space_eq_id]
  rfl

theorem slice_inner_continuous_aux {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) :
    Continuous fun q : E3 × Y.ah.Y =>
      TauCeti.alternatingFormInner (TangentSpace 𝓘₄ q.2) 1 (sliceY Y ζ q.1 q.2)
        (sliceY Y ζ q.1 q.2) := by
  refine continuous_iff_continuousAt.2 fun q0 => ?_
  obtain ⟨e, he1, he2, -, -⟩ := TauCeti.Manifold.exists_contMDiff_geodesicFrame (I := 𝓘₄)
    (M := Y.ah.Y) (adaptedBasis Y q0.2)
  have hζ0 : TauCeti.IsSmoothForm 𝓘₇ 0 ζ := hζ.of_le (by simp)
  have hev : ∀ᶠ q : E3 × Y.ah.Y in 𝓝 q0, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ q.2) 1
      (sliceY Y ζ q.1 q.2) (sliceY Y ζ q.1 q.2) =
      ∑ s : Set.powersetCard (Fin 4) 1,
        (atPoint ζ q (fun j => incYL (e (Set.powersetCard.ofFinEmbEquiv.symm s j) q.2))) ^ 2 := by
    filter_upwards [continuous_snd.continuousAt.eventually he2] with q ⟨b', hb'⟩
    rw [TauCeti.alternatingFormInner_eq_sum b']
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : sliceY Y ζ q.1 q.2 (b' ∘ Set.powersetCard.ofFinEmbEquiv.symm s) =
        atPoint ζ q (fun j => incYL (e (Set.powersetCard.ofFinEmbEquiv.symm s j) q.2)) := by
      have hf : (fun j => incYL (b' (Set.powersetCard.ofFinEmbEquiv.symm s j))) =
          fun j => incYL (e (Set.powersetCard.ofFinEmbEquiv.symm s j) q.2) :=
        funext fun j => by simp only [hb']
      rw [← hf]
      rfl
    rw [h1, sq]
  refine ContinuousAt.congr ?_ (hev.mono fun q hq => hq.symm)
  refine tendsto_finsetSum _ fun s _ => ContinuousAt.pow ?_ 2
  set t := Set.powersetCard.ofFinEmbEquiv.symm s with ht
  have hsrc : ∀ᶠ q : E3 × Y.ah.Y in 𝓝 q0, q.2 ∈ (chartAt E4 q0.2).source :=
    continuous_snd.continuousAt.eventually ((chartAt E4 q0.2).open_source.mem_nhds (mem_chart_source E4 q0.2))
  have hv : ∀ j, Filter.Tendsto (fun q : E3 × Y.ah.Y =>
      (⟨q, incYL (e (t j) q.2)⟩ : TangentBundle 𝓘₇ (E3 × Y.ah.Y))) (𝓝 q0)
      (𝓝 ⟨q0, incYL (e (t j) q0.2)⟩) := by
    intro j
    have hcs : ContinuousAt (fun y : Y.ah.Y => (⟨y, e (t j) y⟩ : TangentBundle 𝓘₄ Y.ah.Y)) q0.2 :=
      (he1 (t j)).continuous.continuousAt
    have hcs2 := (FiberBundle.continuousAt_section E4 (E := TangentSpace 𝓘₄) (s := fun y => e (t j) y) q0.2).1 hcs
    refine (FiberBundle.continuousAt_section E7 (E := TangentSpace 𝓘₇)
      (s := fun q : E3 × Y.ah.Y => incYL (e (t j) q.2)) q0).2 ?_
    have hc : ContinuousAt (fun q : E3 × Y.ah.Y => e37 ((0 : E3),
        (trivializationAt E4 (TangentSpace 𝓘₄) q0.2 ⟨q.2, e (t j) q.2⟩).2)) q0 :=
      ((e37 : E3 × E4 →L[ℝ] E7).continuous.continuousAt).comp
        (continuousAt_const.prodMk (hcs2.comp continuous_snd.continuousAt))
    refine hc.congr ?_
    filter_upwards [hsrc] with q hq
    have hqs : q ∈ (chartAt E7 q0).source := by
      have := (mem_extChartAt_source_cp Y q0 q).2 hq
      simpa [extChartAt] using this
    have h1 := triv_snd_tangent (I := 𝓘₇) q0 q (incYL (e (t j) q.2)) hqs
    have h2 := triv_snd_tangent (I := 𝓘₄) q0.2 q.2 (e (t j) q.2) hq
    have h3 := mfderiv_chart_incl Y q0 q.1 q.2 hq (e (t j) q.2)
    exact (congrArg (fun z => e37 ((0 : E3), z)) h2).trans (h3.symm.trans h1.symm)
  have := hζ0.tendsto_apply (x := id) (x₀ := q0) (l := 𝓝 q0) (v := fun q j => incYL (e (t j) q.2))
    (v₀ := fun j => incYL (e (t j) q0.2)) Filter.tendsto_id hv
  exact this

end CoreHodgeNAuxB
end Existence
end EinsteinSmallDiameter
