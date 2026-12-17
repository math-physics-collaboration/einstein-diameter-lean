import EinsteinSmallDiameter.Existence.PackageSplit1AuxN2
import EinsteinSmallDiameter.Existence.PackageSplit1AuxE
import EinsteinSmallDiameter.Existence.BlowupEquationAux

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- scaled reading of `dζ`: `ρ⁻¹ d(ρ^{-k}Φ^*ζ)`. -/
theorem hj_d_reading (G : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas G c₀ C₀ α) {k : ℕ}
    (ζ : TauCeti.RoughForm 𝓘₇ G.M ℝ k) (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) (x : G.M) :
    ∀ p ∈ ball (0 : E7) c₀, A.scaledReading (k := k + 1) (TauCeti.mextDeriv ζ) x p =
      (G.ρ x)⁻¹ • extDeriv (fun q : E7 => A.scaledReading ζ x q) p := by
  intro p hp
  have hd := TauCeti.mextDeriv_eq_extDeriv (fun q => (G.ρ x)⁻¹ ^ k • chartReading (A.chart x) ζ q) p
  have hΦ : ContMDiffAt 𝓘₇ 𝓘₇ 2 (A.chart x) p :=
    (((A.smooth x).of_le (by norm_num)) : ContMDiff 𝓘₇ 𝓘₇ 2 (A.chart x)).contMDiffAt
  have hs := bcs4a_extDeriv_scaled hΦ ζ hζ ((G.ρ x)⁻¹ ^ k)
  show (G.ρ x)⁻¹ ^ (k + 1) • chartReading (A.chart x) (TauCeti.mextDeriv ζ) p =
    (G.ρ x)⁻¹ • extDeriv (fun q : E7 => (G.ρ x)⁻¹ ^ k • chartReading (A.chart x) ζ q) p
  have key : extDeriv (fun q : E7 => (G.ρ x)⁻¹ ^ k • chartReading (A.chart x) ζ q) p =
      (G.ρ x)⁻¹ ^ k • chartReading (A.chart x) (TauCeti.mextDeriv ζ) p := hd.symm.trans hs
  rw [key, smul_smul, pow_succ']

theorem hj_sr_smul (G : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas G c₀ C₀ α) {k : ℕ} (c : ℝ)
    (ζ : TauCeti.RoughForm 𝓘₇ G.M ℝ k) (x : G.M) (p : E7) :
    A.scaledReading (c • ζ) x p = c • A.scaledReading ζ x p := by
  show (G.ρ x)⁻¹ ^ k • chartReading (A.chart x) (c • ζ) p = c • ((G.ρ x)⁻¹ ^ k • chartReading (A.chart x) ζ p)
  rw [chartReading_smul, smul_comm]

theorem hj_weight_one (G : G2Datum) (δ : ℝ) (x : G.M) :
    ScaleAtlas.weight G δ 1 x = ENNReal.ofReal ((G.w δ x)⁻¹) * ENNReal.ofReal (G.ρ x) := by
  have hρ := G.ρ_pos x
  have hLb : 0 < G.Lb := G.gs_pos.trans (G.gs_lt.trans G.LT_lt)
  have hw : 0 < G.w δ x := Real.rpow_pos_of_pos (div_pos hρ hLb) _
  unfold ScaleAtlas.weight
  rw [Real.rpow_one, ENNReal.ofReal_mul (inv_nonneg.2 hw.le)]

theorem hj_weight_zero (G : G2Datum) (δ : ℝ) (x : G.M) :
    ScaleAtlas.weight G δ 0 x = ENNReal.ofReal ((G.w δ x)⁻¹) := by
  unfold ScaleAtlas.weight
  rw [Real.rpow_zero, mul_one]

/-- chartwise bound `‖dζ‖_{C^{0,α}_{δ;1}} ≤ (k+1)‖ζ‖_{C^{1,α}_δ}`. -/
theorem hj_d_bound (G : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas G c₀ C₀ α) {k : ℕ}
    (ζ : TauCeti.RoughForm 𝓘₇ G.M ℝ k) (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) (δ : ℝ) (x : G.M) :
    ScaleAtlas.weight G δ 1 x * holderENormOn 0 α (ball (0 : E7) c₀)
        (A.scaledReading (k := k + 1) (TauCeti.mextDeriv ζ) x) ≤
      ENNReal.ofReal ((k : ℝ) + 1) * (ScaleAtlas.weight G δ 0 x *
        holderENormOn 1 α (ball (0 : E7) c₀) (A.scaledReading ζ x)) := by
  have hρ := G.ρ_pos x
  have hLb : 0 < G.Lb := G.gs_pos.trans (G.gs_lt.trans G.LT_lt)
  have hw : 0 < G.w δ x := Real.rpow_pos_of_pos (div_pos hρ hLb) _
  have hcong : holderENormOn 0 α (ball (0 : E7) c₀) (A.scaledReading (k := k + 1) (TauCeti.mextDeriv ζ) x) =
      holderENormOn 0 α (ball (0 : E7) c₀) ((G.ρ x)⁻¹ • fun q : E7 => extDeriv (fun q : E7 => A.scaledReading ζ x q) q) :=
    gh_h0_congr α _ (fun p hp => hj_d_reading G A ζ hζ x p hp)
  have hsm := holderENormOn_smul_of 0 α (ball (0 : E7) c₀) ((G.ρ x)⁻¹)
    (fun q : E7 => extDeriv (fun q : E7 => A.scaledReading ζ x q) q)
    (fun j hj y _ => iteratedFDeriv_zero_smul _ _ j hj y (mem_univ y))
  have hn : ‖(G.ρ x)⁻¹‖ₑ = ENNReal.ofReal (G.ρ x)⁻¹ := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ)]
  have hE := gh_h0_extDeriv (k := k) α (ball (0 : E7) c₀) (fun q : E7 => A.scaledReading ζ x q)
  rw [hcong, hsm, hn, hj_weight_one, hj_weight_zero]
  calc ENNReal.ofReal (G.w δ x)⁻¹ * ENNReal.ofReal (G.ρ x) *
        (ENNReal.ofReal (G.ρ x)⁻¹ * holderENormOn 0 α (ball (0 : E7) c₀)
          (fun q : E7 => extDeriv (fun q : E7 => A.scaledReading ζ x q) q))
      = ENNReal.ofReal (G.w δ x)⁻¹ * holderENormOn 0 α (ball (0 : E7) c₀)
          (fun q : E7 => extDeriv (fun q : E7 => A.scaledReading ζ x q) q) := by
        rw [mul_assoc, ← mul_assoc (ENNReal.ofReal (G.ρ x)), ← ENNReal.ofReal_mul hρ.le,
          mul_inv_cancel₀ hρ.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (G.w δ x)⁻¹ * (ENNReal.ofReal ((k : ℝ) + 1) *
          holderENormOn 1 α (ball (0 : E7) c₀) (fun q : E7 => A.scaledReading ζ x q)) := by gcongr
    _ = _ := by ring

theorem hj_d_wnorm (G : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas G c₀ C₀ α) {k : ℕ}
    (ζ : TauCeti.RoughForm 𝓘₇ G.M ℝ k) (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) (δ : ℝ) :
    A.weightedNorm 0 δ 1 (TauCeti.mextDeriv ζ) ≤ ENNReal.ofReal ((k : ℝ) + 1) * A.weightedNorm 1 δ 0 ζ := by
  rw [ScaleAtlas.weightedNorm_eq]
  refine iSup_le fun x => (hj_d_bound G A ζ hζ δ x).trans ?_
  gcongr
  rw [ScaleAtlas.weightedNorm_eq]
  exact le_iSup (fun x => ScaleAtlas.weight G δ 0 x *
    holderENormOn 1 α (ball 0 c₀) (A.scaledReading ζ x)) x

set_option maxRecDepth 200000 in
/-- scaled reading of the form `-𝔅₃₅(φ,η,dψ) - τ⁻¹𝔅₄₄(φ,dη,T₁)`. -/
theorem hj_aP_reading (G : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas G c₀ C₀ α)
    (η : TauCeti.RoughForm 𝓘₇ G.M ℝ 3) (x : G.M) :
    ∀ p ∈ ball (0 : E7) c₀, A.scaledReading (k := 1)
      (fun y => (-1 : ℝ) • sdoRatB35 (atPoint (k := 3) G.φ y) (atPoint (k := 3) η y)
          (atPoint (k := 5) (TauCeti.mextDeriv G.ψ) y) +
        (-G.τ₀⁻¹) • sdoRatB44 (atPoint (k := 3) G.φ y) (atPoint (k := 4) (TauCeti.mextDeriv η) y)
          (atPoint (k := 4) G.T₁ y)) x p =
      (-1 : ℝ) • sdoRatB35 (A.scaledReading G.φ x p) (A.scaledReading η x p)
          (A.scaledReading (k := 5) (TauCeti.mextDeriv G.ψ) x p) +
        (-G.τ₀⁻¹) • sdoRatB44 (A.scaledReading G.φ x p) (A.scaledReading (k := 4) (TauCeti.mextDeriv η) x p)
          (A.scaledReading (k := 4) G.T₁ x p) := by
  intro p hp
  have hρ := G.ρ_pos x
  have hs0 : (G.ρ x)⁻¹ ≠ 0 := (inv_pos.2 hρ).ne'
  obtain ⟨B, hB⟩ := be_exists_B (A.isInvertible x) hp
  have rφ : A.scaledReading G.φ x p = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 3) G.φ (A.chart x p)) := be_scaled (A.chart x) G.φ B hB _ hs0
  have rη : A.scaledReading η x p = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 3) η (A.chart x p)) := be_scaled (A.chart x) η B hB _ hs0
  have rψ : A.scaledReading (k := 5) (TauCeti.mextDeriv G.ψ) x p =
      pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
        (atPoint (k := 5) (TauCeti.mextDeriv G.ψ) (A.chart x p)) :=
    be_scaled (A.chart x) (TauCeti.mextDeriv G.ψ) B hB _ hs0
  have rdη : A.scaledReading (k := 4) (TauCeti.mextDeriv η) x p =
      pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
        (atPoint (k := 4) (TauCeti.mextDeriv η) (A.chart x p)) :=
    be_scaled (A.chart x) (TauCeti.mextDeriv η) B hB _ hs0
  have rT : A.scaledReading (k := 4) G.T₁ x p = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 4) G.T₁ (A.chart x p)) := be_scaled (A.chart x) G.T₁ B hB _ hs0
  have hw : IsPositive (atPoint (k := 3) G.φ (A.chart x p)) := G.positive _
  rw [rφ, rη, rψ, rdη, rT, hd_rat35_nat hw B hs0, hd_rat44_nat hw B hs0]
  show ((G.ρ x)⁻¹ ^ 1) • chartReading (A.chart x) (fun y => (-1 : ℝ) • sdoRatB35 (atPoint (k := 3) G.φ y)
    (atPoint (k := 3) η y) (atPoint (k := 5) (TauCeti.mextDeriv G.ψ) y) +
    (-G.τ₀⁻¹) • sdoRatB44 (atPoint (k := 3) G.φ y) (atPoint (k := 4) (TauCeti.mextDeriv η) y)
      (atPoint (k := 4) G.T₁ y)) p = _
  rw [pow_one]
  unfold chartReading
  rw [← hB]
  exact hd_alg _ _ _ _ _ _

end Existence
end EinsteinSmallDiameter
