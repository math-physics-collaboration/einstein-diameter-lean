import EinsteinSmallDiameter.Existence.PackageSplit2AuxQ6
import EinsteinSmallDiameter.Existence.PackageSplit2AuxD1
import EinsteinSmallDiameter.Existence.BlowupCoreSplit4Aux1

/-!
# Helpers of `PackageSplit2.lean`: chart naturality of `Q_φ(η)` and of `d(Q_φ(η))`

`hq_thetaRem_pull`: `Q` commutes with `pullAlt` by invertible maps. `hq_Q_reading`: the scaled reading of
`Q_φ(η)` is `Q_{φ̃}(η̃)` (`φ̃`, `η̃` the scaled readings; positivity of `φ̃ + η̃` is a hypothesis).
`hq_dQ_reading`: the scaled reading of `d(Q_φ(η))` is `ρ(x)⁻¹ d(Q_{φ̃}(η̃))`.
`hq_isSmooth1_Q`: `Q_φ(η)` is a `C¹` form.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem hq_thetaRem_zero (w : Alt 3) : thetaRem w 0 = 0 := by
  unfold thetaRem
  rw [add_zero, map_zero, sub_self, sub_zero]

theorem hq_thetaRem_pull {w u : Alt 3} (hw : IsPositive w) (hwu : IsPositive (w + u)) (B : E7 ≃L[ℝ] E7) :
    thetaRem (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) u) =
      pullAlt (B : E7 →L[ℝ] E7) (thetaRem w u) := by
  simp only [thetaRem]
  rw [← pullAlt_add, Theta_pullAlt hwu B, Theta_pullAlt hw B, fderiv_Theta_pullAlt hw B,
    pullAlt_sub, pullAlt_sub]

/-- `Q_φ(η)` is a `C¹` form (for `η` a `C¹` form with `φ + η` positive). -/
theorem hq_isSmooth1_Q (G : G2Datum) (η : TauCeti.RoughForm 𝓘₇ G.M ℝ 3)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (hp : ∀ x, IsPositive (G.φ x + η x)) :
    TauCeti.IsSmoothForm 𝓘₇ 1 (G.Q η) := by
  have hUo : IsOpen {p : Alt 3 × Alt 3 | IsPositive p.1 ∧ IsPositive (p.1 + p.2)} :=
    (isOpen_setOf_isPositive.preimage continuous_fst).inter
      (isOpen_setOf_isPositive.preimage (continuous_fst.add continuous_snd))
  have hΘ : ContDiffOn ℝ ∞ Theta {w : Alt 3 | IsPositive w} := contDiffOn_Theta
  have h := pcn_isSmoothForm_comp (a := 3) (m := 4) thetaRem _ hUo ?_ ?_ ?_ G.φ η G.smooth hη
    (fun x => ⟨G.positive x, hp x⟩)
  · exact h
  · have h1 : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 3 => Theta (p.1 + p.2))
        {p : Alt 3 × Alt 3 | IsPositive p.1 ∧ IsPositive (p.1 + p.2)} :=
      hΘ.comp (contDiff_fst.add contDiff_snd).contDiffOn
        (fun ⦃p : Alt 3 × Alt 3⦄ (hp : IsPositive p.1 ∧ IsPositive (p.1 + p.2)) => hp.2)
    have h2 : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 3 => Theta p.1)
        {p : Alt 3 × Alt 3 | IsPositive p.1 ∧ IsPositive (p.1 + p.2)} :=
      hΘ.comp (contDiff_fst.contDiffOn (s := {p : Alt 3 × Alt 3 | IsPositive p.1 ∧ IsPositive (p.1 + p.2)}))
        (fun ⦃p : Alt 3 × Alt 3⦄ (hp : IsPositive p.1 ∧ IsPositive (p.1 + p.2)) => hp.1)
    have h3 : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 3 => fderiv ℝ Theta p.1 p.2)
        {p : Alt 3 × Alt 3 | IsPositive p.1 ∧ IsPositive (p.1 + p.2)} := by
      have hd := hΘ.fderiv_of_isOpen isOpen_setOf_isPositive (m := ∞) (by simp)
      exact (hd.comp (contDiff_fst.contDiffOn (s := {p : Alt 3 × Alt 3 | IsPositive p.1 ∧ IsPositive (p.1 + p.2)}))
        (fun ⦃p : Alt 3 × Alt 3⦄ (hp : IsPositive p.1 ∧ IsPositive (p.1 + p.2)) => hp.1)).clm_apply
        contDiff_snd.contDiffOn
    exact (h1.sub h2).sub h3
  · intro p hp B
    refine ⟨isPositive_pullAlt hp.1 B, ?_⟩
    simpa [← pullAlt_add] using isPositive_pullAlt hp.2 B
  · intro p hp B
    exact hq_thetaRem_pull hp.1 hp.2 B

theorem hq_Q_reading (G : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas G c₀ C₀ α)
    (η : TauCeti.RoughForm 𝓘₇ G.M ℝ 3) (x : G.M) :
    ∀ p ∈ ball (0 : E7) c₀,
      IsPositive (A.scaledReading G.φ x p + A.scaledReading η x p) →
      A.scaledReading (k := 4) (G.Q η) x p =
        thetaRem (A.scaledReading G.φ x p) (A.scaledReading η x p) := by
  intro p hp hpos
  have hρ := G.ρ_pos x
  have hs0 : (G.ρ x)⁻¹ ≠ 0 := (inv_pos.2 hρ).ne'
  obtain ⟨B, hB⟩ := be_exists_B (A.isInvertible x) hp
  have rφ : A.scaledReading G.φ x p = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 3) G.φ (A.chart x p)) := be_scaled (A.chart x) G.φ B hB _ hs0
  have rη : A.scaledReading η x p = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 3) η (A.chart x p)) := be_scaled (A.chart x) η B hB _ hs0
  have rQ : A.scaledReading (k := 4) (G.Q η) x p = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 4) (G.Q η) (A.chart x p)) := be_scaled (A.chart x) (G.Q η) B hB _ hs0
  have hw : IsPositive (atPoint (k := 3) G.φ (A.chart x p)) := G.positive _
  have hwe : IsPositive (atPoint (k := 3) G.φ (A.chart x p) + atPoint (k := 3) η (A.chart x p)) := by
    refine hd_pos_of_pull (csnSc B hs0) ?_
    rw [pullAlt_add, ← rφ, ← rη]; exact hpos
  rw [rφ, rη, rQ, hq_thetaRem_pull hw hwe]
  rfl

theorem hq_dQ_reading (G : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas G c₀ C₀ α)
    (η : TauCeti.RoughForm 𝓘₇ G.M ℝ 3) (hQ : TauCeti.IsSmoothForm 𝓘₇ 1 (G.Q η)) (x : G.M)
    (hpos : ∀ p ∈ ball (0 : E7) c₀, IsPositive (A.scaledReading G.φ x p + A.scaledReading η x p)) :
    ∀ p ∈ ball (0 : E7) c₀,
      A.scaledReading (k := 5) (TauCeti.mextDeriv (G.Q η)) x p =
        (G.ρ x)⁻¹ • extDeriv (fun q : E7 => thetaRem (A.scaledReading G.φ x q) (A.scaledReading η x q)) p := by
  intro p hp
  have hat : ContMDiffAt 𝓘₇ 𝓘₇ 2 (A.chart x) p :=
    (((A.smooth x).contMDiffAt (x := p)).of_le (by simp))
  have h := bcs4a_extDeriv_scaled hat (G.Q η) hQ ((G.ρ x)⁻¹ ^ 4)
  have h1 : atPoint (k := 5) (TauCeti.mextDeriv (M := E7)
      (fun y => ((G.ρ x)⁻¹ ^ 4) • chartReading (A.chart x) (G.Q η) y)) p =
      extDeriv (fun y => ((G.ρ x)⁻¹ ^ 4) • chartReading (A.chart x) (G.Q η) y) p :=
    TauCeti.mextDeriv_eq_extDeriv _ p
  rw [h1] at h
  have hev : (fun y => ((G.ρ x)⁻¹ ^ 4) • chartReading (A.chart x) (G.Q η) y) =ᶠ[𝓝 p]
      (fun q : E7 => thetaRem (A.scaledReading G.φ x q) (A.scaledReading η x q)) := by
    filter_upwards [isOpen_ball.mem_nhds hp] with q hq
    exact hq_Q_reading G A η x q hq (hpos q hq)
  have h2 : extDeriv (fun y => ((G.ρ x)⁻¹ ^ 4) • chartReading (A.chart x) (G.Q η) y) p =
      extDeriv (fun q : E7 => thetaRem (A.scaledReading G.φ x q) (A.scaledReading η x q)) p := by
    unfold extDeriv
    rw [hev.fderiv_eq]
  rw [h2] at h
  show ((G.ρ x)⁻¹ ^ 5) • chartReading (A.chart x) (TauCeti.mextDeriv (G.Q η)) p = _
  have e5 : ((G.ρ x)⁻¹ ^ 5) • chartReading (A.chart x) (TauCeti.mextDeriv (G.Q η)) p =
      (G.ρ x)⁻¹ • (((G.ρ x)⁻¹ ^ 4) • chartReading (A.chart x) (TauCeti.mextDeriv (G.Q η)) p) := by
    rw [smul_smul]; congr 1; ring
  rw [e5, ← h]

end Existence
end EinsteinSmallDiameter
