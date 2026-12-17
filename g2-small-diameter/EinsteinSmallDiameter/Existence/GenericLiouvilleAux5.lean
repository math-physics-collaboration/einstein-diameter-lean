import EinsteinSmallDiameter.Existence.GenericLiouvilleAux4
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

/-!
# Aux for the Liouville theorem: from the first-order weak equation to weak harmonicity

If `Σᵢ Aᵢ ∫ ∂ᵢφ • u = 0` for all test functions and `KᵢAⱼ + KⱼAᵢ = 2δᵢⱼ`, then
`∫ Δφ • u = 0` (apply the identity to `∂ᵢφ`, compose with `Kᵢ`, symmetrize).
-/

open MeasureTheory Metric Filter Set
open scoped RealInnerProductSpace ContDiff Topology Distributions
open InnerProductSpace Laplacian

namespace EinsteinSmallDiameter.Existence

theorem fderiv_apply_const_eq {n : ℕ} {φ : Eu n → ℝ} (hφ : ContDiff ℝ ∞ φ) (v w x : Eu n) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) x w = fderiv ℝ (fderiv ℝ φ) x w v := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have h2 := h1.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  rw [h2.fderiv]
  simp

theorem laplacian_eq_sum {n : ℕ} {φ : Eu n → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Eu n) :
    Δ φ x = ∑ i : Fin n, fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis φ (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp


theorem weaklyHarmonic_of_weak_identity {n : ℕ} {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W]
    (A : Fin n → V →L[ℝ] W) (K : Fin n → W →L[ℝ] V)
    (hK : ∀ i j, (K i).comp (A j) + (K j).comp (A i) =
      if i = j then (2 : ℝ) • ContinuousLinearMap.id ℝ V else 0)
    {u : Eu n → V} (hli : LocallyIntegrable u volume)
    (hweak : ∀ φ : Eu n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ i, A i (∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • u x) = 0) :
    TauCeti.WeaklyHarmonicOn (volume : Measure (Eu n)) ⊤ u := by
  refine TauCeti.weaklyHarmonicOn_iff.2 ⟨hli.locallyIntegrableOn _, fun φ => ?_⟩
  have hφ : ContDiff ℝ ∞ (φ : Eu n → ℝ) := φ.contDiff
  have hφc : HasCompactSupport (φ : Eu n → ℝ) := φ.hasCompactSupport
  set f : Eu n → ℝ := (φ : Eu n → ℝ) with hf
  set e : Fin n → Eu n := fun i => EuclideanSpace.single i 1 with he
  have hψ : ∀ i, ContDiff ℝ ∞ (fun y => fderiv ℝ f y (e i)) := fun i =>
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hψc : ∀ i, HasCompactSupport (fun y => fderiv ℝ f y (e i)) := fun i =>
    (hφc.fderiv ℝ).comp_left (g := fun T : Eu n →L[ℝ] ℝ => T (e i)) (by simp)
  set T : Fin n → Fin n → V := fun i j =>
    ∫ x, fderiv ℝ (fun y => fderiv ℝ f y (e i)) x (e j) • u x with hT
  have hrow : ∀ i, ∑ j, A j (T i j) = 0 := fun i => hweak _ (hψ i) (hψc i)
  have hsym : ∀ i j, T i j = T j i := by
    intro i j
    simp only [hT]
    congr 1
    ext x
    rw [fderiv_apply_const_eq hφ, fderiv_apply_const_eq hφ]
    have : IsSymmSndFDerivAt ℝ f x := hφ.contDiffAt.isSymmSndFDerivAt (by simp)
    rw [this (e j) (e i)]
  -- S = 0
  have hS : ∑ i, ∑ j, K i (A j (T i j)) = 0 := by
    have : ∀ i, ∑ j, K i (A j (T i j)) = 0 := fun i => by
      rw [← map_sum, hrow, map_zero]
    simp [this]
  -- S = ∑ T i i
  have hS2 : ∑ i, ∑ j, K i (A j (T i j)) = ∑ i, T i i := by
    have h1 : ∑ i, ∑ j, K j (A i (T i j)) = ∑ i, ∑ j, K i (A j (T i j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym]
    have h2 : ∑ i, ∑ j, (K i (A j (T i j)) + K j (A i (T i j))) = ∑ i, (2 : ℝ) • T i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · have := congrArg (fun L => L (T i i)) (hK i i)
        simpa using this
      · intro j _ hji
        have := congrArg (fun L => L (T i j)) (hK i j)
        rw [if_neg (Ne.symm hji)] at this
        simpa using this
      · simp
    simp only [Finset.sum_add_distrib, h1] at h2
    have h3 : (2 : ℝ) • (∑ i, ∑ j, K i (A j (T i j))) = (2 : ℝ) • ∑ i, T i i := by
      rw [two_smul, Finset.smul_sum]; exact h2
    exact smul_right_injective V (two_ne_zero) h3
  -- ∑ T i i = ∫ Δφ • u
  have hint : ∀ i, Integrable fun x => fderiv ℝ (fun y => fderiv ℝ f y (e i)) x (e i) • u x :=
    fun i => hli.integrable_smul_left_of_hasCompactSupport
      (((hψ i).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hψc i).fderiv ℝ |>.comp_left (g := fun T : Eu n →L[ℝ] ℝ => T (e i)) (by simp))
  have hdiag : ∫ x, Δ f x • u x = ∑ i, T i i := by
    simp only [hT]
    rw [← integral_finsetSum _ fun i _ => hint i]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [laplacian_eq_sum hφ, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_apply_const_eq hφ]
  rw [hdiag, ← hS2, hS]
end EinsteinSmallDiameter.Existence
