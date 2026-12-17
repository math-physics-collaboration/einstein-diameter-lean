import EinsteinSmallDiameter.Existence.SolvInstOpsAux6
import EinsteinSmallDiameter.Existence.PackageSplit2AuxD1
import EinsteinSmallDiameter.Existence.PackageSplit2AuxD3
import EinsteinSmallDiameter.Existence.PackageSplit1AuxC8

/-!
# Helpers of `PackageSplit1.lean`: the scaled reading of `noetherForm`

`hd_rat35_nat`, `hd_rat44_nat`: the ratio operators `sdoRatB35`, `sdoRatB44` are natural under `csnSc B`.
`hd_noether_reading`: `ρ⁻¹Φ^*B(f)(df) = τ₀⁻¹ 𝔅₄₄(φ̃, T̃₁ + τ₀Θ(φ̃)) f̃ - τ₀⁻¹ 𝔅₃₅(φ̃, φ̃) d̃f` (no `ρ` factors:
the scaled readings of `f`, `df`, `T₁` are `ρ⁻⁴Φ^*f`, `ρ⁻⁵Φ^*df`, `ρ⁻⁴Φ^*T₁`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem hd_pullAlt_smul {k : ℕ} (B : E7 →L[ℝ] E7) (c : ℝ) (x : Alt k) :
    pullAlt B (c • x) = c • pullAlt B x := by ext v; rfl

theorem hd_rat44_eq (w : Alt 3) (a b : Alt 4) : sdoRatB44 w a b = hdB w a b := by
  rw [SolvOpsAux.rat44_raw]; rfl

theorem hd_rat35_nat {w : Alt 3} (hw : IsPositive w) (B : E7 ≃L[ℝ] E7) {s : ℝ} (hs0 : s ≠ 0)
    (a : Alt 3) (b : Alt 5) :
    sdoRatB35 (pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) w) (pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) a)
      (pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) b) =
      s • (sdoRatB35 w a b).compContinuousLinearMap (B : E7 →L[ℝ] E7) := by
  have hSZ : ∀ Z, csnSc B hs0 Z = s • B Z := fun Z => by simp [csnSc]
  ext t
  show basisForm (sdoF35 _ _ _) t = (s • (basisForm (sdoF35 w a b)).compContinuousLinearMap
    (B : E7 →L[ℝ] E7)) t
  rw [pcn_basisForm_apply _ (sdoF35_add_Z _ _ _) (sdoF35_smul_Z _ _ _) t,
    sdoF35_nat hw a b (csnSc B hs0) (t 0), hSZ, sdoF35_smul_Z]
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    pcn_basisForm_apply _ (sdoF35_add_Z _ _ _) (sdoF35_smul_Z _ _ _) (⇑(B : E7 →L[ℝ] E7) ∘ t)]
  rfl

theorem hd_rat44_nat {w : Alt 3} (hw : IsPositive w) (B : E7 ≃L[ℝ] E7) {s : ℝ} (hs0 : s ≠ 0)
    (a b : Alt 4) :
    sdoRatB44 (pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) w) (pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) a)
      (pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) b) =
      s • (sdoRatB44 w a b).compContinuousLinearMap (B : E7 →L[ℝ] E7) := by
  have hSZ : ∀ Z, csnSc B hs0 Z = s • B Z := fun Z => by simp [csnSc]
  ext t
  show basisForm (sdoF44 _ _ _) t = (s • (basisForm (sdoF44 w a b)).compContinuousLinearMap
    (B : E7 →L[ℝ] E7)) t
  rw [pcn_basisForm_apply _ (sdoF44_add_Z _ _ _) (sdoF44_smul_Z _ _ _) t,
    sdoF44_nat hw a b (csnSc B hs0) (t 0), hSZ, sdoF44_smul_Z]
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    pcn_basisForm_apply _ (sdoF44_add_Z _ _ _) (sdoF44_smul_Z _ _ _) (⇑(B : E7 →L[ℝ] E7) ∘ t)]
  rfl

theorem hd_lin_comp (X Y : Alt 1) (a b : ℝ) (B : E7 →L[ℝ] E7) (v : Fin 1 → E7) :
    (a • X + b • Y).compContinuousLinearMap B v = a * X (⇑B ∘ v) + b * Y (⇑B ∘ v) := by
  simp

theorem hd_alg (s a b : ℝ) (X Y : Alt 1) (B : E7 →L[ℝ] E7) :
    s • (a • X + b • Y).compContinuousLinearMap B =
      a • (s • X.compContinuousLinearMap B) + b • (s • Y.compContinuousLinearMap B) := by
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
  ring

theorem hd_dphi_eq (G : G2Datum) (y : G.M) :
    atPoint (k := 4) (TauCeti.mextDeriv G.φ) y =
      atPoint (k := 4) G.T₁ y + G.τ₀ • Theta (atPoint (k := 3) G.φ y) := by
  have h : atPoint (k := 4) G.T₁ y = atPoint (k := 4) (TauCeti.mextDeriv G.φ) y -
    G.τ₀ • Theta (atPoint (k := 3) G.φ y) := rfl
  rw [h, sub_add_cancel]

set_option maxRecDepth 200000 in
theorem hd_noether_pt (G : G2Datum) (f : TauCeti.RoughForm 𝓘₇ G.M ℝ 4) (df : TauCeti.RoughForm 𝓘₇ G.M ℝ 5)
    (y : G.M) :
    atPoint (k := 1) (noetherForm G.φ G.τ₀ f df) y =
      G.τ₀⁻¹ • sdoRatB44 (atPoint (k := 3) G.φ y) (atPoint (k := 4) G.T₁ y + G.τ₀ • Theta (atPoint (k := 3) G.φ y))
        (atPoint (k := 4) f y) +
      (-G.τ₀⁻¹) • sdoRatB35 (atPoint (k := 3) G.φ y) (atPoint (k := 3) G.φ y) (atPoint (k := 5) df y) := by
  have h := SolvOpsAux.sdo_noether_eq G f df y
  have h2 : atPoint (k := 1) (noetherForm G.φ G.τ₀ f df) y = noetherForm G.φ G.τ₀ f df y := rfl
  rw [h2, h, ← hd_dphi_eq]
  simp only [SolvOpsAux.sdoB1, SolvOpsAux.sdoB2]
  rfl

set_option maxRecDepth 200000 in
theorem hd_noether_reading (G : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas G c₀ C₀ α)
    (f : TauCeti.RoughForm 𝓘₇ G.M ℝ 4) (df : TauCeti.RoughForm 𝓘₇ G.M ℝ 5) (x : G.M) :
    ∀ p ∈ ball (0 : E7) c₀, A.scaledReading (k := 1) (noetherForm G.φ G.τ₀ f df) x p =
      G.τ₀⁻¹ • sdoRatB44 (A.scaledReading G.φ x p)
        (A.scaledReading (k := 4) G.T₁ x p + G.τ₀ • Theta (A.scaledReading G.φ x p))
        (A.scaledReading f x p) +
      (-G.τ₀⁻¹) • sdoRatB35 (A.scaledReading G.φ x p) (A.scaledReading G.φ x p)
        (A.scaledReading df x p) := by
  intro p hp
  have hρ := G.ρ_pos x
  have hs0 : (G.ρ x)⁻¹ ≠ 0 := (inv_pos.2 hρ).ne'
  obtain ⟨B, hB⟩ := be_exists_B (A.isInvertible x) hp
  have rφ : A.scaledReading G.φ x p = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 3) G.φ (A.chart x p)) := be_scaled (A.chart x) G.φ B hB _ hs0
  have rT : A.scaledReading (k := 4) G.T₁ x p = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 4) G.T₁ (A.chart x p)) := be_scaled (A.chart x) G.T₁ B hB _ hs0
  have rf : A.scaledReading f x p = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 4) f (A.chart x p)) := be_scaled (A.chart x) f B hB _ hs0
  have rdf : A.scaledReading df x p = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 5) df (A.chart x p)) := be_scaled (A.chart x) df B hB _ hs0
  have hw : IsPositive (atPoint (k := 3) G.φ (A.chart x p)) := G.positive _
  have hT : A.scaledReading (k := 4) G.T₁ x p + G.τ₀ • Theta (A.scaledReading G.φ x p) =
      pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
        (atPoint (k := 4) G.T₁ (A.chart x p) + G.τ₀ • Theta (atPoint (k := 3) G.φ (A.chart x p))) := by
    rw [rT, rφ, Theta_pullAlt hw (csnSc B hs0), pullAlt_add, hd_pullAlt_smul]
  rw [hT, rφ, rf, rdf, hd_rat44_nat hw B hs0, hd_rat35_nat hw B hs0]
  have hpt : (noetherForm G.φ G.τ₀ f df (A.chart x p) : Alt 1) =
      G.τ₀⁻¹ • sdoRatB44 (atPoint (k := 3) G.φ (A.chart x p))
        (atPoint (k := 4) G.T₁ (A.chart x p) + G.τ₀ • Theta (atPoint (k := 3) G.φ (A.chart x p)))
        (atPoint (k := 4) f (A.chart x p)) +
      (-G.τ₀⁻¹) • sdoRatB35 (atPoint (k := 3) G.φ (A.chart x p)) (atPoint (k := 3) G.φ (A.chart x p))
        (atPoint (k := 5) df (A.chart x p)) := hd_noether_pt G f df (A.chart x p)
  show ((G.ρ x)⁻¹ ^ 1) • chartReading (A.chart x) (noetherForm G.φ G.τ₀ f df) p = _
  rw [pow_one]
  unfold chartReading
  rw [← hB, hpt]
  exact hd_alg _ _ _ _ _ _

end Existence
end EinsteinSmallDiameter
