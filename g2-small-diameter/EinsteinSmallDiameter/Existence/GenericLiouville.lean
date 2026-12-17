import EinsteinSmallDiameter.G2.E7Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import EinsteinSmallDiameter.Existence.GenericLiouvilleAux5
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay

/-!
# Generic statement for the existence theorem: Liouville theorem for Dirac-type systems

-/

open MeasureTheory Metric Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace ContDiff

namespace EinsteinSmallDiameter
namespace Existence

/-- **Node U9 (Liouville for Dirac-type systems with a removable singular set).**
Let `A i : V →L W` (`i < n`) define the constant-coefficient operator `𝒜u = Σᵢ Aᵢ ∂ᵢu` on
`ℝⁿ`, and suppose it has a first-order left factor of the Laplacian: `KᵢAⱼ + KⱼAᵢ = 2δᵢⱼ`.
Let `𝓕` be a family of nonempty affine subspaces of codimension `≥ 2`, at most `N₀` of which meet
any unit ball, `L` their union, `d = dist(·, L)`, `-1 < δ < 0`. If `u` is `C¹` off `L`,
`𝒜u = 0` and `|u| ≤ C d^δ` off `L`, then `u` is constant off `L`, and `u = 0` if `d` is unbounded.
(This is the flat Liouville proposition, for operators of Dirac type; `𝔻̂₀` is of this type, and so
is `𝒟₀` with the gauge of Route A.)
Proof: cut-off removability (`∫|u||∇χ_s| ≲ s^{1+δ} → 0`), so `𝒜u = 0` and hence `Δu = 0`
distributionally on `ℝⁿ`; Weyl's lemma; mean value over unit balls bounds `u`
(`∫_{B(x,1)} d^δ ≤ C(N₀)` as `δ > -2`); `InnerProductSpace.HarmonicOnNhd.exists_const_forall_eq_of_bounded`. -/
theorem dirac_liouville {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : Fin n → V →L[ℝ] W) (K : Fin n → W →L[ℝ] V)
    (hK : ∀ i j, (K i).comp (A j) + (K j).comp (A i) =
      if i = j then (2 : ℝ) • ContinuousLinearMap.id ℝ V else 0)
    (𝓕 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))))
    (hcodim : ∀ S ∈ 𝓕, (S : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
      Module.finrank ℝ S.direction + 2 ≤ n)
    (N₀ : ℕ) (hfin : ∀ x : EuclideanSpace ℝ (Fin n),
      {S ∈ 𝓕 | ((S : Set _) ∩ ball x 1).Nonempty}.Finite ∧
        {S ∈ 𝓕 | ((S : Set _) ∩ ball x 1).Nonempty}.ncard ≤ N₀)
    {δ C : ℝ} (hδ : -1 < δ) (hδ0 : δ < 0) (u : EuclideanSpace ℝ (Fin n) → V)
    (hu : ContDiffOn ℝ 1 u (⋃ S ∈ 𝓕, (S : Set (EuclideanSpace ℝ (Fin n))))ᶜ)
    (heq : ∀ x ∉ ⋃ S ∈ 𝓕, (S : Set (EuclideanSpace ℝ (Fin n))),
      ∑ i, A i (fderiv ℝ u x (EuclideanSpace.single i 1)) = 0)
    (hbound : ∀ x ∉ ⋃ S ∈ 𝓕, (S : Set (EuclideanSpace ℝ (Fin n))),
      ‖u x‖ ≤ C * infDist x (⋃ S ∈ 𝓕, (S : Set (EuclideanSpace ℝ (Fin n)))) ^ δ) :
    (∃ c : V, ∀ x ∉ ⋃ S ∈ 𝓕, (S : Set (EuclideanSpace ℝ (Fin n))), u x = c) ∧
      (¬ BddAbove (range fun x => infDist x (⋃ S ∈ 𝓕, (S : Set (EuclideanSpace ℝ (Fin n))))) →
        ∀ x ∉ ⋃ S ∈ 𝓕, (S : Set (EuclideanSpace ℝ (Fin n))), u x = 0) := by
  classical
  change ContDiffOn ℝ 1 u (Lset 𝓕)ᶜ at hu
  change ∀ x ∉ Lset 𝓕, ∑ i, A i (fderiv ℝ u x (EuclideanSpace.single i 1)) = 0 at heq
  change ∀ x ∉ Lset 𝓕, ‖u x‖ ≤ C * infDist x (Lset 𝓕) ^ δ at hbound
  change (∃ c : V, ∀ x ∉ Lset 𝓕, u x = c) ∧
    (¬ BddAbove (range fun x => infDist x (Lset 𝓕)) → ∀ x ∉ Lset 𝓕, u x = 0)
  have hcodim' : ∀ S ∈ 𝓕, Module.finrank ℝ S.direction + 2 ≤ n := fun S hS => (hcodim S hS).2
  by_cases hne : (Lset 𝓕).Nonempty
  swap
  · have hL : Lset 𝓕 = ∅ := not_nonempty_iff_eq_empty.1 hne
    have hu0 : ∀ x, u x = 0 := by
      intro x
      have := hbound x (by simp [hL])
      rw [hL, infDist_empty, Real.zero_rpow hδ0.ne, mul_zero] at this
      exact norm_le_zero_iff.1 this
    exact ⟨⟨0, fun x _ => hu0 x⟩, fun _ x _ => hu0 x⟩
  set L := Lset 𝓕 with hLdef
  have hcl : IsClosed L := isClosed_Lset 𝓕 (fun x => (hfin x).1)
  have hL0 : volume L = 0 := volume_Lset_eq_zero 𝓕 hcodim' N₀ hfin
  have hae : ∀ᵐ x ∂(volume : Measure (Eu n)), x ∉ L := measure_eq_zero_iff_ae_notMem.1 hL0
  have hcont : ContinuousOn u Lᶜ := hu.continuousOn
  obtain ⟨B1, hB1⟩ := integrableOn_ball_of_bound 𝓕 hne hcodim' N₀ hfin hδ hδ0 hcont hbound one_pos
  have hli : LocallyIntegrable u volume := fun x =>
    ⟨ball x 1, ball_mem_nhds x one_pos, (hB1 x).1⟩
  have hweak : ∀ φ : Eu n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ i, A i (∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • u x) = 0 :=
    fun φ hφ hφc => weak_identity A 𝓕 hne hcodim' N₀ hfin hδ hδ0 hu heq hbound hφ hφc
  have hwh := weaklyHarmonic_of_weak_identity A K hK hli hweak
  obtain ⟨h, hh, hae'⟩ := hwh.exists_harmonicOnNhd_ae_eq
  have hae2 : u =ᵐ[volume] h := by
    simpa using hae'
  have hEq : EqOn u h Lᶜ :=
    Measure.eqOn_open_of_ae_eq (μ := volume) (ae_restrict_of_ae hae2) hcl.isOpen_compl hcont
      (hh.continuousOn.mono (subset_univ _))
  have hhuniv : InnerProductSpace.HarmonicOnNhd h univ := by simpa using hh
  -- boundedness of h
  obtain ⟨B2, hB2⟩ := integrableOn_ball_of_bound 𝓕 hne hcodim' N₀ hfin hδ hδ0 hcont hbound
    (R := 2) two_pos
  have hbd : ∀ x, ‖h x‖ ≤ (volume.real (ball (0 : Eu n) 1))⁻¹ * B2 := by
    intro x
    have hharm : InnerProductSpace.HarmonicOnNhd h (ball x 2) := hhuniv.mono (subset_univ _)
    have hI : IntegrableOn h (ball x 2) volume :=
      (hB2 x).1.congr (ae_restrict_of_ae hae2)
    have h1 := hharm.norm_le_inv_measureReal_mul_integral_norm (μ := volume) hI one_pos
      (x := x) (by
        intro y hy
        rw [mem_closedBall] at hy
        rw [mem_ball]; linarith)
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 measureReal_nonneg)
    calc ∫ z in ball x 2, ‖h z‖ = ∫ z in ball x 2, ‖u z‖ :=
          integral_congr_ae ((ae_restrict_of_ae hae2).mono fun z hz => by simp only [hz])
      _ ≤ B2 := (hB2 x).2
  have hbdd : Bornology.IsBounded (range h) := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨_, by rintro _ ⟨x, rfl⟩; exact hbd x⟩
  obtain ⟨c, hc⟩ := hhuniv.exists_const_forall_eq_of_bounded hbdd
  have huc : ∀ x ∉ L, u x = c := fun x hx => (hEq hx).trans (hc x)
  refine ⟨⟨c, huc⟩, fun hunb x hx => ?_⟩
  rw [huc x hx]
  -- c = 0
  set Cu := max C 0 with hCu
  have hcn : ∀ T : ℝ, 1 ≤ T → ‖c‖ ≤ Cu * T ^ δ := by
    intro T hT
    have hnb : ¬ ∀ y ∈ range (fun x => infDist x L), y ≤ T := fun hall => hunb ⟨T, hall⟩
    push Not at hnb
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hnb
    have hyL : y ∉ L := by
      intro hyL
      have : infDist y L = 0 := infDist_zero_of_mem hyL
      linarith
    have hyT : T ^ δ ≥ infDist y L ^ δ := Real.rpow_le_rpow_of_nonpos (by linarith) hy.le hδ0.le
    rw [← huc y hyL]
    exact (hbound y hyL).trans (mul_le_mul (le_max_left _ _) hyT
      (Real.rpow_nonneg infDist_nonneg _) (le_max_right _ _))
  have hlim : Tendsto (fun T : ℝ => Cu * T ^ δ) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (y := -δ) (by linarith)).const_mul Cu
  have h0 : ‖c‖ ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT using hcn T hT)
  exact norm_le_zero_iff.1 h0

end Existence
end EinsteinSmallDiameter
