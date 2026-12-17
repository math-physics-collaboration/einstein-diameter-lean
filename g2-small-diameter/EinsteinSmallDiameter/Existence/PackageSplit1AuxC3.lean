import EinsteinSmallDiameter.Existence.PairChartNaturalAux3
import EinsteinSmallDiameter.Existence.PackageSplit1AuxM
import EinsteinSmallDiameter.Existence.ChartSystem

/-!
# Helpers of `PackageSplit1.lean`: the chart reading of the multiplier `μ_φ(V, u)`

`gh_mu_reading`: `ρ⁻⁴Φ_x^*μ = ρ⁻¹ d(Ẽ)` with `Ẽ = ι_{ṽ♯}Θ(φ̃) + f̃ φ̃` (scaled readings).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2 Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

section gen
variable {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N] [T2Space N]

/-- generic form (copy of the `hmu` step of `pcn_comp1`): `d` of the scaled integrand. -/
theorem gh_mu_comp (φ : TauCeti.RoughForm 𝓘₇ N ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hpos : ∀ q, IsPositive (atPoint (k := 3) φ q)) (v : TauCeti.RoughForm 𝓘₇ N ℝ 1)
    (f : TauCeti.RoughForm 𝓘₇ N ℝ 0) (hv : TauCeti.IsSmoothForm 𝓘₇ 1 v)
    (hf : TauCeti.IsSmoothForm 𝓘₇ 1 f) {c : E7 → N} {V : Set E7} (hV : IsOpen V)
    (hc : ContMDiffOn 𝓘₇ 𝓘₇ ∞ c V) (hinv : ∀ p ∈ V, (mfderiv 𝓘₇ 𝓘₇ c p).IsInvertible) {s : ℝ}
    (hs : 0 < s) :
    ∀ p ∈ V, extDeriv (fun q : E7 => pcnE1 (s ^ 3 • chartReading c φ q) (s • chartReading c v q) +
      (chartReading c f q ![]) • (s ^ 3 • chartReading c φ q)) p =
      s ^ 3 • chartReading c (TauCeti.mextDeriv (pcnEo φ v f)) p := by
  intro p hp
  have hat : ContMDiffAt 𝓘₇ 𝓘₇ 2 c p := (hc.contMDiffAt (hV.mem_nhds hp)).of_le (by simp)
  have hs0 : s ≠ 0 := hs.ne'
  have hEo : TauCeti.IsSmoothForm 𝓘₇ 1 (pcnEo φ v f) := pcn_isSmoothForm_E φ v f hφ hv hf hpos
  have hE : ∀ y ∈ V, pcnE1 (s ^ 3 • chartReading c φ y) (s • chartReading c v y) +
      (chartReading c f y ![]) • (s ^ 3 • chartReading c φ y) = s ^ 3 • chartReading c (pcnEo φ v f) y := by
    intro y hy
    obtain ⟨B', hB'⟩ := be_exists_B hinv hy
    have h3 := be_scaled c φ B' hB' s hs0
    have h1 := be_scaled c v B' hB' s hs0
    rw [pow_one] at h1
    have hE3 := be_scaled c (pcnEo φ v f) B' hB' s hs0
    have hf0 : chartReading c f y ![] = atPoint (k := 0) f (c y) ![] := by
      rw [be_reading c f B' hB', pcn_pullAlt_zero]
    rw [h3, h1, hf0, hE3, pcn_E1_pullAlt (show IsPositive (atPoint (k := 3) φ (c y)) from hpos _)]
    show _ = pullAlt (csnSc B' hs0 : E7 →L[ℝ] E7) (pcnE1 (atPoint (k := 3) φ (c y)) (atPoint (k := 1) v (c y)) +
      (atPoint (k := 0) f (c y) ![]) • atPoint (k := 3) φ (c y))
    ext u; rfl
  have e1 : atPoint (k := 4) (TauCeti.mextDeriv (M := E7) (pcnEo (fun q => s ^ 3 • chartReading c φ q)
      (fun q => s • chartReading c v q) (chartReading c f))) p =
      atPoint (k := 4) (TauCeti.mextDeriv (M := E7) (fun y => s ^ 3 • chartReading c (pcnEo φ v f) y)) p :=
    csn_mextDeriv_congr (by
      filter_upwards [hV.mem_nhds hp] with y hy
      exact hE y hy)
  have hd0 : extDeriv (fun q : E7 => pcnE1 (s ^ 3 • chartReading c φ q) (s • chartReading c v q) +
      (chartReading c f q ![]) • (s ^ 3 • chartReading c φ q)) p =
      atPoint (k := 4) (TauCeti.mextDeriv (M := E7) (pcnEo (fun q => s ^ 3 • chartReading c φ q)
      (fun q => s • chartReading c v q) (chartReading c f))) p :=
    (TauCeti.mextDeriv_eq_extDeriv _ p).symm
  rw [hd0, e1]
  exact bcs4a_extDeriv_scaled hat _ hEo _

end gen

/-- Scaled reading of `μ`. -/
theorem gh_mu_reading (G : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas G c₀ C₀ α)
    (V : (x : G.M) → TangentSpace 𝓘₇ x) (u : G.M → ℝ)
    (hV : TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ G.φ V)) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u) (x : G.M) :
    ∀ p ∈ ball (0 : E7) c₀, A.scaledReading (muGen G.φ V u) x p =
      (G.ρ x)⁻¹ • extDeriv (fun q : E7 => pcnE1 (A.scaledReading G.φ x q)
          (A.scaledReading (flatφ G.φ V) x q) +
        (chartReading (A.chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ u) q ![]) • A.scaledReading G.φ x q) p := by
  intro p hp
  have hs : 0 < (G.ρ x)⁻¹ := inv_pos.2 (G.ρ_pos x)
  have hf : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u) :=
    TauCeti.isSmoothForm_ofFunction_iff.mpr hu
  have h := gh_mu_comp G.φ G.smooth G.positive (flatφ G.φ V) (TauCeti.RoughForm.ofFunction 𝓘₇ u) hV hf
    (c := A.chart x) isOpen_ball (A.smooth x).contMDiffOn (A.isInvertible x) hs p hp
  have e1 : ∀ q, A.scaledReading (flatφ G.φ V) x q = (G.ρ x)⁻¹ • chartReading (A.chart x) (flatφ G.φ V) q := by
    intro q; simp [ScaleAtlas.scaledReading]
  have e3 : ∀ q, A.scaledReading G.φ x q = (G.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) G.φ q := fun q => rfl
  simp only [e1, e3]
  rw [h, gh_muGen_eq]
  show (G.ρ x)⁻¹ ^ 4 • chartReading (A.chart x) (TauCeti.mextDeriv _) p = _
  rw [smul_smul]
  congr 1
  ring

end Existence
end EinsteinSmallDiameter
