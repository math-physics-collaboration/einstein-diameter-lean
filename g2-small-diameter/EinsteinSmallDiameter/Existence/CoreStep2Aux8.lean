import EinsteinSmallDiameter.Existence.CoreHodgeNAuxB1
import EinsteinSmallDiameter.Existence.CoreStep2Aux3
import EinsteinSmallDiameter.Existence.CoreStep2Aux5
import EinsteinSmallDiameter.Existence.CoreStep2Aux7

/-!
# Continuity of `|sliceY ζ|²` for forms of any degree (helper of `CoreStep2.lean`)

Copy of `CoreHodgeNAuxB.slice_inner_continuous_aux` (degree 1 there) for every degree `k`.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle Module
set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep2Aux
open Construction CoreProduct CoreFrame CoreHodgeNAuxB CoreHodgeN

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)

theorem slice_pair_continuous {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (wf : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ k) :
    Continuous fun q : E3 × Y.ah.Y =>
      TauCeti.alternatingFormInner (TangentSpace 𝓘₄ q.2) k (sliceY Y ζ q.1 q.2) (wf.val q.2) := by
  refine continuous_iff_continuousAt.2 fun q0 => ?_
  obtain ⟨e, he1, he2, -, -⟩ := TauCeti.Manifold.exists_contMDiff_geodesicFrame (I := 𝓘₄)
    (M := Y.ah.Y) (adaptedBasis Y q0.2)
  have hζ0 : TauCeti.IsSmoothForm 𝓘₇ 0 ζ := hζ.of_le (by simp)
  have hev : ∀ᶠ q : E3 × Y.ah.Y in 𝓝 q0, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ q.2) k
      (sliceY Y ζ q.1 q.2) (wf.val q.2) =
      ∑ s : Set.powersetCard (Fin 4) k,
        (atPoint ζ q (fun j => incYL (e (Set.powersetCard.ofFinEmbEquiv.symm s j) q.2))) *
          wf.val q.2 (fun j => e (Set.powersetCard.ofFinEmbEquiv.symm s j) q.2) := by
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
    have h2 : wf.val q.2 (b' ∘ Set.powersetCard.ofFinEmbEquiv.symm s) =
        wf.val q.2 (fun j => e (Set.powersetCard.ofFinEmbEquiv.symm s j) q.2) := by
      congr 1; funext j; simp only [Function.comp_apply, hb']
    rw [h1, h2]
  refine ContinuousAt.congr ?_ (hev.mono fun q hq => hq.symm)
  refine tendsto_finsetSum _ fun s _ => ContinuousAt.mul ?_ ?_
  swap
  · set t := Set.powersetCard.ofFinEmbEquiv.symm s with ht
    have hwf0 : TauCeti.IsSmoothForm 𝓘₄ 0 wf.val := wf.isSmoothForm.of_le (by simp)
    have hv : ∀ j, Filter.Tendsto (fun q : E3 × Y.ah.Y =>
        (⟨q.2, e (t j) q.2⟩ : TangentBundle 𝓘₄ Y.ah.Y)) (𝓝 q0)
        (𝓝 ⟨q0.2, e (t j) q0.2⟩) := fun j =>
      ((he1 (t j)).continuous.continuousAt.tendsto).comp (continuous_snd.tendsto q0)
    exact hwf0.tendsto_apply (x := fun q : E3 × Y.ah.Y => q.2) (x₀ := q0.2) (l := 𝓝 q0)
      (v := fun q j => e (t j) q.2) (v₀ := fun j => e (t j) q0.2) (continuous_snd.tendsto q0) hv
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


/-- `∗(ν ∧ W_j)` at `y` is the pointwise inner product `⟨ν_y, (W_j)_y⟩`. -/
theorem star_wedge_W_val (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2) (y : Y.ah.Y) (j : Fin 3) :
    (TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 + 0 = 4 by norm_num)
      (TauCeti.SmoothForm.wedge ν (Y.ah.W j))).val y ![] =
      TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 (ν.val y) ((Y.ah.W j).val y) := by
  letI := Y.ah.orientation.fact_finrank_tangentSpace y
  have hkl : 2 + 2 = finrank ℝ (TangentSpace 𝓘₄ y) :=
    (Y.ah.orientation.fact_finrank_tangentSpace y).out.symm
  have e := (Y.ah.orientation.orientationAt y).formHodgeStar_wedge_formHodgeStar_apply_zero hkl
    (show (2 + 2) + 0 = finrank ℝ (TangentSpace 𝓘₄ y) by omega) (ν.val y) ((Y.ah.W j).val y)
  rw [star_W_Y Y y j] at e
  rw [← e]
  rw [TauCeti.SmoothForm.coe_hodgeStar, TauCeti.RoughForm.hodgeStar_apply,
    TauCeti.SmoothForm.coe_wedge_apply]
  rfl


/-- `⟨W_j, W_j⟩ = 2` pointwise. -/
theorem W_inner_self (y : Y.ah.Y) (j : Fin 3) :
    TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 ((Y.ah.W j).val y) ((Y.ah.W j).val y) = 2 := by
  letI := Y.ah.orientation.fact_finrank_tangentSpace y
  obtain ⟨w0, w1, w2⟩ := W_decomp_Y Y y
  set F := adaptedBasis Y y
  have ee : ∀ a b c d : Fin 4, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2
      (AsdAux.E2 ![F a, F b]) (AsdAux.E2 ![F c, F d]) =
      (if a = c then 1 else 0) * (if b = d then 1 else 0) -
        (if a = d then 1 else 0) * (if b = c then 1 else 0) := fun a b c d => by
    rw [AsdAux.inner_E2, AsdAux.E2_apply]
  fin_cases j
  · show TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 ((Y.ah.W 0).val y) ((Y.ah.W 0).val y) = 2
    rw [w0]; simp only [map_sub, LinearMap.sub_apply, ee]; norm_num
  · show TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 ((Y.ah.W 1).val y) ((Y.ah.W 1).val y) = 2
    rw [w1]; simp only [map_add, LinearMap.add_apply, ee]; norm_num
  · show TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 ((Y.ah.W 2).val y) ((Y.ah.W 2).val y) = 2
    rw [w2]; simp only [map_sub, LinearMap.sub_apply, ee]; norm_num

/-- Cauchy–Schwarz for `alternatingFormInner`. -/
theorem cs_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} (a b : V [⋀^Fin k]→L[ℝ] ℝ) :
    (TauCeti.alternatingFormInner V k a b) ^ 2 ≤
      TauCeti.alternatingFormInner V k a a * TauCeti.alternatingFormInner V k b b := by
  rw [TauCeti.alternatingFormInner_apply, TauCeti.alternatingFormInner_apply,
    TauCeti.alternatingFormInner_apply, sq]
  exact real_inner_mul_inner_self_le _ _


/-- The scalar `⟨ν_x(y), (W_j)_y⟩` built from the slices of a 2-form on `N`. -/
noncomputable def uW (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 2) (j : Fin 3) (x : E3)
    (y : Y.ah.Y) : ℝ :=
  TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 (sliceY Y ζ x y) ((Y.ah.W j).val y)

set_option maxRecDepth 8000 in
/-- **Assembly of `CoreStep2.harmonic2_slice_asd`** from the Kähler-commutation lemma (`hW5`) and the
pointwise lemma `asd_of_wedge_W` (`hasd`). -/
theorem harm2_slice_asd_of
    (hW5 : ∀ (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2) (j : Fin 3),
      TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 + 0 = 4 by norm_num)
        (TauCeti.SmoothForm.wedge
          (TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 2 + 2 = 4 by norm_num) ν)
          (Y.ah.W j)) =
      TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 0 + 4 = 4 by norm_num)
        (TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 + 0 = 4 by norm_num)
          (TauCeti.SmoothForm.wedge ν (Y.ah.W j))))
    (hasd : ∀ (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2) (y : Y.ah.Y),
      (∀ j, (TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 + 0 = 4 by norm_num)
        (TauCeti.SmoothForm.wedge ν (Y.ah.W j))).val y ![] = 0) →
      (TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 = 4 by norm_num) ν).val y =
        -ν.val y)
    {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 2}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (hΔ : laplacianN2 Y ζ = 0) {C δ : ℝ} (hδ : δ < 0)
    (hdec : ∀ p, formNorm (phiN Y p) (ζ p) ≤ C * (1 + Y.ah.r p.2) ^ δ) (x : E3) :
    TauCeti.RoughForm.hodgeStar Y.ah.orientation (show 2 + 2 = 4 by norm_num) (sliceY Y ζ x) =
      -sliceY Y ζ x := by
  obtain ⟨K, hK0, hK⟩ := slice_inner_le Y 2
  have hz : ∀ j : Fin 3, ∀ x y, uW Y ζ j x y = 0 := by
    intro j
    -- the 0-form `⟨ν_x, W_j⟩` and its star-form
    have hF : ∀ x, TauCeti.SmoothForm.innerZeroForm (k := 2) (l := 2) Y.ah.orientation (sliceS Y hζ x) (Y.ah.W j) =
        TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 + 0 = 4 by norm_num)
          (TauCeti.SmoothForm.wedge (sliceS Y hζ x) (Y.ah.W j)) := by
      intro x
      have hsW : TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 = 4 by norm_num)
          (Y.ah.W j) = Y.ah.W j := by
        apply Subtype.ext; funext y
        letI := Y.ah.orientation.fact_finrank_tangentSpace y
        rw [TauCeti.SmoothForm.coe_hodgeStar, TauCeti.RoughForm.hodgeStar_apply]
        exact star_W_Y Y y j
      rw [TauCeti.SmoothForm.innerZeroForm_def]
      congr 2
    have hFv : ∀ x y, (TauCeti.SmoothForm.innerZeroForm (k := 2) (l := 2) Y.ah.orientation (sliceS Y hζ x)
        (Y.ah.W j)).val y 0 = uW Y ζ j x y := by
      intro x y
      have := TauCeti.SmoothForm.innerZeroForm_apply (k := 2) (l := 2) Y.ah.orientation (sliceS Y hζ x) (Y.ah.W j) y 0
      rw [this, sliceS_val]
      rfl
    have hjoint : Continuous fun q : E3 × Y.ah.Y => uW Y ζ j q.1 q.2 :=
      slice_pair_continuous Y hζ (Y.ah.W j)
    have hux : ∀ y, ContDiff ℝ 2 (fun x => uW Y ζ j x y) := fun y =>
      ((lin_slice Y hζ y ((Y.ah.W j).val y)).1).of_le (by simp)
    have huy : ∀ x, ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) 2 (uW Y ζ j x) := by
      intro x
      have := (TauCeti.SmoothForm.innerZeroForm (k := 2) (l := 2) Y.ah.orientation (sliceS Y hζ x)
        (Y.ah.W j)).contMDiff_apply_zero
      have e : (fun y => (TauCeti.SmoothForm.innerZeroForm (k := 2) (l := 2) Y.ah.orientation (sliceS Y hζ x)
          (Y.ah.W j)).val y 0) = uW Y ζ j x := funext fun y => hFv x y
      rw [e] at this
      exact this.of_le (by simp)
    have hΔu : ∀ x y, prodLaplacian Y (uW Y ζ j) x y = 0 := by
      intro x y
      unfold prodLaplacian
      have hG : ∀ w, ∑ i, iteratedFDeriv ℝ 2 (fun x' => sliceY Y ζ x' y w) x
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] =
          (TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 2 + 2 = 4 by norm_num)
            (sliceS Y hζ x)).val y w := by
        intro w
        have := slice_laplacianN2 Y hζ x y w
        rw [hΔ] at this
        have z : sliceY Y (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 2) x y w = 0 := rfl
        rw [z] at this
        linarith
      have h1 : ∑ i, iteratedFDeriv ℝ 2 (fun x' => uW Y ζ j x' y) x
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] =
          TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2
            ((TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 2 + 2 = 4 by norm_num)
              (sliceS Y hζ x)).val y) ((Y.ah.W j).val y) :=
        (lin_slice Y hζ y ((Y.ah.W j).val y)).2 x _ hG
      have h3 := congrFun (TauCeti.SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami
        Y.ah.orientation (show 0 + 4 = 4 by norm_num)
        (TauCeti.SmoothForm.innerZeroForm (k := 2) (l := 2) Y.ah.orientation (sliceS Y hζ x)
          (Y.ah.W j))) y
      have e0 : (fun y => (TauCeti.SmoothForm.innerZeroForm (k := 2) (l := 2) Y.ah.orientation
          (sliceS Y hζ x) (Y.ah.W j)).val y 0) = uW Y ζ j x := funext fun y => hFv x y
      rw [e0] at h3
      have h4 : ((TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 0 + 4 = 4 by norm_num)
          (TauCeti.SmoothForm.innerZeroForm (k := 2) (l := 2) Y.ah.orientation (sliceS Y hζ x)
            (Y.ah.W j))).val y) ![] = -TauCeti.Manifold.laplaceBeltrami 𝓘₄ (uW Y ζ j x) y := by
        have := congrArg (fun f : (E4 [⋀^Fin 0]→L[ℝ] ℝ) => f ![]) h3
        exact this
      have h5 : ((TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 0 + 4 = 4 by norm_num)
          (TauCeti.SmoothForm.innerZeroForm (k := 2) (l := 2) Y.ah.orientation (sliceS Y hζ x)
            (Y.ah.W j))).val y) ![] =
          TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2
            ((TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 2 + 2 = 4 by norm_num)
              (sliceS Y hζ x)).val y) ((Y.ah.W j).val y) := by
        rw [hF x, ← hW5, star_wedge_W_val]
      linarith
    have hdecu : ∀ x y, |uW Y ζ j x y| ≤ (2 * K * C) * (1 + Y.ah.r y) ^ δ := by
      intro x y
      have hcs := cs_sq (sliceY Y ζ x y) ((Y.ah.W j).val y)
      rw [W_inner_self] at hcs
      have h1 := hK ζ x y
      have hf0 : 0 ≤ formNorm (phiN Y (x, y)) (ζ (x, y)) := norm_nonneg _
      have h2 : K * formNorm (phiN Y (x, y)) (ζ (x, y)) ≤ K * C * (1 + Y.ah.r y) ^ δ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hdec (x, y)) hK0
      have h3 : 0 ≤ K * formNorm (phiN Y (x, y)) (ζ (x, y)) := mul_nonneg hK0 hf0
      have h4 : (uW Y ζ j x y) ^ 2 ≤ (2 * K * formNorm (phiN Y (x, y)) (ζ (x, y))) ^ 2 := by
        have : (uW Y ζ j x y) ^ 2 ≤ 2 * ((K * formNorm (phiN Y (x, y)) (ζ (x, y))) ^ 2) := by
          unfold uW; nlinarith
        nlinarith [sq_nonneg (K * formNorm (phiN Y (x, y)) (ζ (x, y)))]
      have h5 := abs_le_of_sq_le_sq h4 (by positivity)
      refine h5.trans ?_
      calc 2 * K * formNorm (phiN Y (x, y)) (ζ (x, y)) = 2 * (K * formNorm (phiN Y (x, y)) (ζ (x, y))) := by ring
        _ ≤ 2 * (K * C * (1 + Y.ah.r y) ^ δ) := by linarith
        _ = _ := by ring
    exact prodHarmonic_eq_zero Y (uW Y ζ j) hjoint hux huy hΔu hδ hdecu
  funext y
  have hy : ∀ j, (TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 + 0 = 4 by norm_num)
      (TauCeti.SmoothForm.wedge (sliceS Y hζ x) (Y.ah.W j))).val y ![] = 0 := by
    intro j
    rw [star_wedge_W_val, sliceS_val]
    exact hz j x y
  have h := hasd (sliceS Y hζ x) y hy
  rw [TauCeti.SmoothForm.coe_hodgeStar, sliceS_val] at h
  exact h

end CoreStep2Aux
end Existence
end EinsteinSmallDiameter
