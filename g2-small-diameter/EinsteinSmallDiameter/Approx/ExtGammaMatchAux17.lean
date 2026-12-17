import EinsteinSmallDiameter.Approx.ExtGammaMatchAux16

/-!
# `ExtGammaMatchAux17`: three-forms `oc3`, wedge of `oc` with `oc2`, the atoms `θ`, `dx_j`
in the chart, and the chart readings of `W_j^TN` (`W2Hat`) and of `ξ_j^♭∧W_j` (`aHat`)
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

theorem wedge_oc_oc2 (c : Fin 7 → ℝ) (q : Fin 7 → Fin 7 → ℝ) :
    ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc c) (oc2 q) = oc3 (fun i j k ↦ c i * q j k) := by
  unfold oc oc2 oc3
  rw [wedge_sum_left']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [wedge_sum_right']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [wedge_sum_right']
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right, smul_smul]

theorem jb_oc3 : ∃ K : ℝ, 0 ≤ K ∧ ∀ {U : Set E7} (hU : IsOpen U) (r : Fin 7 → Fin 7 → Fin 7 → E7 → ℝ) (C : ℝ), 0 ≤ C →
    (∀ i j k, JB 3 U (r i j k) C) → JB 3 U (fun v ↦ oc3 (fun i j k ↦ r i j k v)) (K * C) := by
  refine ⟨∑ i, ∑ j, ∑ k, ‖ContinuousAlternatingMap.wedge (tfm i) (ContinuousAlternatingMap.wedge (tfm j) (tfm k))‖,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg _,
    fun {U} hU r C hC h ↦ ?_⟩
  have := JB.sum (n := 3) hU (Finset.univ : Finset (Fin 7))
    (f := fun i v ↦ ∑ j, ∑ k, r i j k v • ContinuousAlternatingMap.wedge (tfm i) (ContinuousAlternatingMap.wedge (tfm j) (tfm k)))
    (c := fun i ↦ ∑ j, ∑ k, C * ‖ContinuousAlternatingMap.wedge (tfm i) (ContinuousAlternatingMap.wedge (tfm j) (tfm k))‖)
    (fun i _ ↦ JB.sum (n := 3) hU (Finset.univ : Finset (Fin 7))
      (f := fun j v ↦ ∑ k, r i j k v • ContinuousAlternatingMap.wedge (tfm i) (ContinuousAlternatingMap.wedge (tfm j) (tfm k)))
      (c := fun j ↦ ∑ k, C * ‖ContinuousAlternatingMap.wedge (tfm i) (ContinuousAlternatingMap.wedge (tfm j) (tfm k))‖)
      (fun j _ ↦ JB.sum (n := 3) hU (Finset.univ : Finset (Fin 7))
        (f := fun k v ↦ r i j k v • ContinuousAlternatingMap.wedge (tfm i) (ContinuousAlternatingMap.wedge (tfm j) (tfm k)))
        (c := fun k ↦ C * ‖ContinuousAlternatingMap.wedge (tfm i) (ContinuousAlternatingMap.wedge (tfm j) (tfm k))‖)
        (fun k _ ↦ (h i j k).smul_vec hU hC _)))
  refine this.mono le_rfl (le_of_eq ?_)
  simp only [← Finset.mul_sum, mul_comm]

theorem jb_wedge_oc_oc2 : ∃ K : ℝ, 0 ≤ K ∧ ∀ {U : Set E7} (hU : IsOpen U) (c : Fin 7 → E7 → ℝ)
    (q : Fin 7 → Fin 7 → E7 → ℝ) (C₁ C₂ : ℝ), 0 ≤ C₁ → 0 ≤ C₂ → (∀ j, JB 3 U (c j) C₁) → (∀ i j, JB 3 U (q i j) C₂) →
      JB 3 U (fun v ↦ ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (fun j ↦ c j v)) (oc2 (fun i j ↦ q i j v)))
        (K * C₁ * C₂) := by
  obtain ⟨K, hK0, hK⟩ := jb_oc3
  refine ⟨8 * K, by positivity, fun {U} hU c q C₁ C₂ h1 h2 hc hq ↦ ?_⟩
  have := hK hU (fun i j k v ↦ c i v * q j k v) (8 * C₁ * C₂) (by positivity)
    (fun i j k ↦ jb_mul3 hU h1 h2 (hc i) (hq j k))
  refine (this.mono le_rfl (le_of_eq (by ring))).congr hU (fun v _ ↦ ?_)
  exact (wedge_oc_oc2 _ _).symm

end EGM9
end Approx
end EinsteinSmallDiameter
