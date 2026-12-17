import EinsteinSmallDiameter.Existence.PackageSpaces
import EinsteinSmallDiameter.Existence.ChartSystemPieces
import EinsteinSmallDiameter.Existence.SpacesWeak
import EinsteinSmallDiameter.Existence.Operators

/-!
# Helpers of `PackageSplit1.lean`: weak exterior derivatives of `C¹` forms in the scale atlas

`gh_weak_zero_C1`: `d(dF) = 0` weakly for a `C¹` form `F`; `gh_weak_sub`: `d(dη - tG) = -t dG` weakly.
Chartwise from `hasWeakExtDerivOn_extDeriv`, `HasWeakExtDerivOn.weak_zero`, `chartReading_mextDeriv`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

section GH2
variable {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)

theorem gh_reading_c1 {k : ℕ} (F : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hF : TauCeti.IsSmoothForm 𝓘₇ 1 F)
    (x : D.M) : ContDiff ℝ 1 (chartReading (A.chart x) F) :=
  contDiff_chartReading (A.chart x) (A.smooth x) F hF

theorem gh_reading_d {k : ℕ} (F : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hF : TauCeti.IsSmoothForm 𝓘₇ 1 F)
    (x : D.M) : chartReading (A.chart x) (TauCeti.mextDeriv F) =
      extDeriv (chartReading (A.chart x) F) :=
  funext fun p => chartReading_mextDeriv (A.chart x) ((A.smooth x).of_le (by norm_num)) F hF p

/-- `dF` is weakly closed for a `C¹` form `F` (chartwise). -/
theorem gh_weak_zero_C1 {k : ℕ} (F : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hF : TauCeti.IsSmoothForm 𝓘₇ 1 F) :
    A.HasWeakExtDeriv (TauCeti.mextDeriv F) (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1 + 1)) := by
  intro x
  have hr := gh_reading_c1 A F hF x
  have h0 : chartReading (A.chart x) (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1 + 1)) = 0 :=
    funext fun p => chartReading_zero (A.chart x) p
  rw [gh_reading_d A F hF x, h0]
  exact HasWeakExtDerivOn.weak_zero isOpen_ball hr.continuous.continuousOn
    (pieces_continuousOn_extDeriv isOpen_ball hr.contDiffOn)
    (hasWeakExtDerivOn_extDeriv isOpen_ball hr.contDiffOn)

/-- `dF` is the weak derivative of a `C¹` form `F` (chartwise). -/
theorem gh_weak_C1 {k : ℕ} (F : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hF : TauCeti.IsSmoothForm 𝓘₇ 1 F) : A.HasWeakExtDeriv F (TauCeti.mextDeriv F) := by
  intro x
  rw [gh_reading_d A F hF x]
  exact hasWeakExtDerivOn_extDeriv isOpen_ball (gh_reading_c1 A F hF x).contDiffOn

/-- `d(dη - t G) = -t dG` weakly for `C¹` forms `η`, `G`. -/
theorem gh_weak_sub {k : ℕ} (η : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (G : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1)) (t : ℝ)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (hG : TauCeti.IsSmoothForm 𝓘₇ 1 G) :
    A.HasWeakExtDeriv (TauCeti.mextDeriv η - t • G) (-t • TauCeti.mextDeriv G :
      TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1 + 1)) := by
  intro x
  have hr := gh_reading_c1 A η hη x
  have hrG := gh_reading_c1 A G hG x
  have hw1 := HasWeakExtDerivOn.weak_zero (isOpen_ball (x := (0 : E7)) (ε := c₀)) hr.continuous.continuousOn
    (pieces_continuousOn_extDeriv isOpen_ball hr.contDiffOn)
    (hasWeakExtDerivOn_extDeriv isOpen_ball hr.contDiffOn)
  have hw2 := (hasWeakExtDerivOn_extDeriv isOpen_ball hrG.contDiffOn).smul (U := ball (0 : E7) c₀) (-t)
  have hw := HasWeakExtDerivOn.add (U := ball (0 : E7) c₀)
    (pieces_continuousOn_extDeriv isOpen_ball hr.contDiffOn)
    ((hrG.continuous.continuousOn).const_smul (-t))
    continuousOn_const
    ((pieces_continuousOn_extDeriv isOpen_ball hrG.contDiffOn).const_smul (-t)) hw1 hw2
  have e1 : chartReading (A.chart x) (TauCeti.mextDeriv η - t • G) =
      extDeriv (chartReading (A.chart x) η) + (-t) • chartReading (A.chart x) G := by
    funext p
    rw [chartReading_sub, chartReading_smul, gh_reading_d A η hη x]
    simp only [Pi.add_apply, Pi.smul_apply, sub_eq_add_neg]
    exact congrArg _ (neg_smul t _).symm
  have e2 : chartReading (A.chart x) (-t • TauCeti.mextDeriv G :
      TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1 + 1)) =
      (0 : E7 → Alt (k + 1 + 1)) + (-t) • extDeriv (chartReading (A.chart x) G) := by
    funext p
    rw [show (-t • TauCeti.mextDeriv G : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1 + 1)) =
      (-t) • TauCeti.mextDeriv G from rfl, chartReading_smul, gh_reading_d A G hG x]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, zero_add]
  rw [e1, e2]
  exact hw

end GH2
end Existence
end EinsteinSmallDiameter
