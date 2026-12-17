import EinsteinSmallDiameter.Existence.PackageSplit1AuxC8

/-!
# Helpers of `PackageSplit2.lean`: the pointwise form of `diracDiff` and its chart naturality

`ddP w e μ = ι(Θ w - Θ(w+e)) ∧ μ / vol_w` as a 1-form; `diracDiff φ η μ x = ddP (φ x) (η x) (μ x)`;
`ddP_natural`: naturality under `csnSc B` (copy of `pcn_dirac_natural`), `hd_dd_reading`: the scaled
reading of `diracDiff` is `ddP` of the scaled readings (no `ρ` factor).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Pointwise `diracDiff`. -/
noncomputable def ddP (w e : Alt 3) (μ : Alt 4) : Alt 1 :=
  basisForm (pcnF w (Theta w - Theta (w + e)) μ)

theorem hd_ddP_smul (w e : Alt 3) (c : ℝ) (μ : Alt 4) : ddP w e (c • μ) = c • ddP w e μ := by
  have hfun : pcnF w (Theta w - Theta (w + e)) (c • μ) = fun Z => c * pcnF w (Theta w - Theta (w + e)) μ Z := by
    funext Z
    exact pcnF_smul_right w _ μ c Z
  show basisForm (pcnF w (Theta w - Theta (w + e)) (c • μ)) = c • basisForm (pcnF w (Theta w - Theta (w + e)) μ)
  rw [hfun]
  exact sdo_basisForm_smul _ _

theorem hd_ddP_natural {w e : Alt 3} (hw : IsPositive w) (hwe : IsPositive (w + e)) (B : E7 ≃L[ℝ] E7)
    {s : ℝ} (hs0 : s ≠ 0) (μ : Alt 4) :
    ddP (pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) w) (pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) e)
      (s⁻¹ • pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) μ) = (ddP w e μ).compContinuousLinearMap (B : E7 →L[ℝ] E7) := by
  have hSZ : ∀ Z, csnSc B hs0 Z = s • B Z := fun Z => by simp [csnSc]
  have hadd : pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) w + pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) e =
      pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) (w + e) := (pullAlt_add _ _ _).symm
  have hF : ∀ Z, pcnF (pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) w)
      (Theta (pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) w) - Theta (pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) w +
        pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) e))
      (s⁻¹ • pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) μ) Z = pcnF w (Theta w - Theta (w + e)) μ (B Z) := by
    intro Z
    rw [hadd, Theta_pullAlt hw (csnSc B hs0), Theta_pullAlt hwe (csnSc B hs0), ← pullAlt_sub,
      pcnF_smul_right, pcnF_pullAlt hw, hSZ, pcnF_smul]
    field_simp
  ext t
  have h1 := pcn_basisForm_apply (pcnF (pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) w)
      (Theta (pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) w) - Theta (pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) w +
        pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) e))
      (s⁻¹ • pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) μ))
    (pcnF_add _ _ _) (pcnF_smul _ _ _) t
  have h2 := pcn_basisForm_apply (pcnF w (Theta w - Theta (w + e)) μ) (pcnF_add _ _ _) (pcnF_smul _ _ _)
    (fun i => B (t i))
  show basisForm _ t = basisForm (pcnF w (Theta w - Theta (w + e)) μ) (fun i => B (t i))
  rw [h1, h2, hF]

theorem hd_pos_of_pull {v : Alt 3} (S : E7 ≃L[ℝ] E7) (h : IsPositive (pullAlt (S : E7 →L[ℝ] E7) v)) :
    IsPositive v := by
  have := csAux_isPositive_pullAlt h S.symm
  rwa [← pullAlt_comp, ContinuousLinearEquiv.coe_comp_coe_symm, pullAlt_id] at this

/-- The scaled reading of `x ↦ ddP (φ x) (η x) (μ x)` is `ddP` of the scaled readings. -/
theorem hd_dd_reading (G : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas G c₀ C₀ α)
    (η : TauCeti.RoughForm 𝓘₇ G.M ℝ 3) (μ : TauCeti.RoughForm 𝓘₇ G.M ℝ 4) (x : G.M) :
    ∀ p ∈ ball (0 : E7) c₀,
      IsPositive (A.scaledReading G.φ x p + A.scaledReading η x p) →
      A.scaledReading (k := 1) (fun y => ddP (atPoint (k := 3) G.φ y) (atPoint (k := 3) η y)
        (atPoint (k := 4) μ y)) x p =
      ddP (A.scaledReading G.φ x p) (A.scaledReading η x p) (A.scaledReading μ x p) := by
  intro p hp hpos
  have hρ := G.ρ_pos x
  have hs0 : (G.ρ x)⁻¹ ≠ 0 := (inv_pos.2 hρ).ne'
  obtain ⟨B, hB⟩ := be_exists_B (A.isInvertible x) hp
  have e3φ := be_scaled (A.chart x) G.φ B hB _ hs0
  have e3η := be_scaled (A.chart x) η B hB _ hs0
  have e4μ := be_scaled (A.chart x) μ B hB _ hs0
  have rφ : A.scaledReading G.φ x p = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 3) G.φ (A.chart x p)) := e3φ
  have rη : A.scaledReading η x p = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 3) η (A.chart x p)) := e3η
  have rμ : A.scaledReading μ x p = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 4) μ (A.chart x p)) := e4μ
  have hw : IsPositive (atPoint (k := 3) G.φ (A.chart x p)) := G.positive _
  have hwe : IsPositive (atPoint (k := 3) G.φ (A.chart x p) + atPoint (k := 3) η (A.chart x p)) := by
    refine hd_pos_of_pull (csnSc B hs0) ?_
    rw [pullAlt_add, ← rφ, ← rη]; exact hpos
  have hnat := hd_ddP_natural hw hwe B hs0 (atPoint (k := 4) μ (A.chart x p))
  rw [rφ, rη, rμ]
  have hμ' : pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (atPoint (k := 4) μ (A.chart x p)) =
      (G.ρ x)⁻¹ • ((G.ρ x)⁻¹⁻¹ • pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
        (atPoint (k := 4) μ (A.chart x p))) := by
    rw [smul_smul, mul_inv_cancel₀ hs0, one_smul]
  rw [hμ', hd_ddP_smul, hnat]
  show ((G.ρ x)⁻¹ ^ 1) • chartReading (A.chart x) (fun y => ddP (atPoint (k := 3) G.φ y)
      (atPoint (k := 3) η y) (atPoint (k := 4) μ y)) p = _
  rw [pow_one]
  unfold chartReading
  rw [hB]
  rfl

end Existence
end EinsteinSmallDiameter
