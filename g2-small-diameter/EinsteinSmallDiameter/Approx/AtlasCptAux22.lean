import EinsteinSmallDiameter.Approx.AtlasCptAux16

/-!
# Chart readings: dilation at a point of differentiability, and passage through `CoreCover → E3 × Y`
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Bundle Set

namespace EinsteinSmallDiameter
namespace Approx
namespace AtlasCpt22

open Construction Existence Nil AHEndModel Models Phi1RR2

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem pullAlt_dil_aux {k : ℕ} (l : ℝ) (M : E7 →L[ℝ] E7) (w : Alt k) :
    pullAlt (M.comp (l • ContinuousLinearMap.id ℝ E7)) w = l ^ k • pullAlt M w := by
  have h2 : M.comp (l • ContinuousLinearMap.id ℝ E7) = l • M := by
    ext v; simp
  rw [h2]
  exact pullAlt_smul' l _ _

/-- `(Φ ∘ (l·))^* u = l^k (Φ^* u)(l ·)` at a point where `Φ` is differentiable (pointwise form of `apa_reading_dil`). -/
theorem reading_dil_at {X : Type} [TopologicalSpace X] [ChartedSpace E7 X] (Φ : E7 → X) {k : ℕ}
    (u : TauCeti.RoughForm 𝓘₇ X ℝ k) (l : ℝ) (y : E7) (hΦ : MDifferentiableAt 𝓘₇ 𝓘₇ Φ (l • y)) :
    chartReading (fun p => Φ (l • p)) u y = l ^ k • chartReading Φ u (l • y) := by
  have hd : MDifferentiableAt 𝓘₇ 𝓘₇ (fun p : E7 => l • p) y := (differentiableAt_id.const_smul l).mdifferentiableAt
  have hc := mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘₇) y hΦ hd
  have hl : mfderiv 𝓘₇ 𝓘₇ (fun p : E7 => l • p) y = l • ContinuousLinearMap.id ℝ E7 := by
    rw [mfderiv_eq_fderiv]; exact ((hasFDerivAt_id y).const_smul l).fderiv
  have e : (fun p => Φ (l • p)) = Φ ∘ (fun p : E7 => l • p) := rfl
  unfold chartReading
  rw [e, hc, hl]
  exact pullAlt_dil_aux l (mfderiv 𝓘₇ 𝓘₇ Φ (l • y)) (u (Φ (l • y)))

/-- The reading of `φ_prod` through a chart into the core cover is the reading of `φ_prod` (on `E3 × Y`) through the underlying chart. -/
theorem reading_val_phiProd (P : Params) (AH : AtiyahHitchinData) (Φ : E7 → CoreCover P AH) (p : E7)
    (hΦ : MDifferentiableAt 𝓘₇ 𝓘₇ Φ p) :
    chartReading Φ (phiProd P AH) p = chartReading (fun v => (Φ v).1) (phiProdX P AH) p := by
  have hv : MDifferentiableAt 𝓘₇ 𝓘₇ (Subtype.val : CoreCover P AH → E3 × AH.Y) (Φ p) :=
    ((contMDiff_subtypeVal (I := 𝓘₇) (n := ∞)).mdifferentiable (by simp)) _
  have hc := mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘₇) p hv hΦ
  have e : (fun v => (Φ v).1) = (Subtype.val : CoreCover P AH → E3 × AH.Y) ∘ Φ := rfl
  unfold chartReading
  rw [e, hc, phiProd_eq_X]
  ext v
  show (phiProdX P AH (Φ p).1) (fun i => (mfderiv 𝓘₇ 𝓘₇ Φ p) (v i)) =
    (phiProdX P AH (Φ p).1) (fun i => (mfderiv 𝓘₇ 𝓘₇ Subtype.val (Φ p)) ((mfderiv 𝓘₇ 𝓘₇ Φ p) (v i)))
  congr 1
  funext i
  exact (TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘₇) (Φ p) _).symm

end AtlasCpt22
end Approx
end EinsteinSmallDiameter
