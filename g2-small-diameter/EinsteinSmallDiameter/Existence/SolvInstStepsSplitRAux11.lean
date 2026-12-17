import EinsteinSmallDiameter.Existence.SolvInstStepsSplitDt
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.BesselPotential

/-!
# Helpers 11: compactness of `Kop` and the assembly of Step 1

* `grpD_Kop_compact`: the map `(η, v) ↦ (η, v, W)` is compact for every bounded `Wm : X_𝒮 → H²`
  (Rellich for `H¹ ⊂ L²`, `H² ⊂ H¹`);
* `grpD_step1_abs`: from the three estimates (1a), (1b), (1c) to `‖z‖ ≤ C‖𝔏_t z‖ + ‖C Kop z‖`,
  over abstract normed spaces (no instance unfolding).
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

/-- A pair of compact operators with the same domain is a compact operator into the product. -/
theorem grpD_compact_prod {M₁ M₂ M₃ : Type*} [Zero M₁] [TopologicalSpace M₁] [TopologicalSpace M₂]
    [TopologicalSpace M₃] {f : M₁ → M₂} {g : M₁ → M₃} (hf : IsCompactOperator f)
    (hg : IsCompactOperator g) : IsCompactOperator (fun x => (f x, g x)) := by
  obtain ⟨K, hK, hKf⟩ := hf
  obtain ⟨L, hL, hLg⟩ := hg
  refine ⟨K ×ˢ L, hK.prod hL, ?_⟩
  have : (fun x => (f x, g x)) ⁻¹' (K ×ˢ L) = f ⁻¹' K ∩ g ⁻¹' L := by
    ext x; simp
  rw [this]
  exact Filter.inter_mem hKf hLg

variable {D : G2Datum} (O : SolvOps D)

/-- `(η, v) ↦ (η, v, W_η)` is compact in `L² × L² × H¹` whenever `η ↦ W_η ∈ H²` is
bounded (the function of the definition of `Kop` in `SolvInstStepsSplitR.lean`). -/
theorem grpD_Kop_compact (Wm : XH O →L[ℝ] HVF D.toSevenManifold 2) :
    IsCompactOperator (fun z : XH O × VH O =>
      (((formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1)) (XH.valL O z.1),
        ((((vecSCP D.toSevenManifold).inclusion (by norm_num : (0 : ℝ) ≤ 1)) (VH.valL O z.2).1,
          ((formSCP D.toSevenManifold 0).inclusion (by norm_num : (0 : ℝ) ≤ 1)) (VH.valL O z.2).2),
          ((vecSCP D.toSevenManifold).inclusion (by norm_num : (1 : ℝ) ≤ 2)) (Wm z.1)))) := by
  have h1 : ∀ k : ℕ, IsCompactOperator
      ((formSCP D.toSevenManifold k).inclusion (by norm_num : (0 : ℝ) ≤ 1)) :=
    fun k => (formSCP D.toSevenManifold k).isCompactOperator_inclusion (by norm_num)
  have hv : IsCompactOperator
      ((vecSCP D.toSevenManifold).inclusion (by norm_num : (0 : ℝ) ≤ 1)) :=
    (vecSCP D.toSevenManifold).isCompactOperator_inclusion (by norm_num)
  have hv2 : IsCompactOperator
      ((vecSCP D.toSevenManifold).inclusion (by norm_num : (1 : ℝ) ≤ 2)) :=
    (vecSCP D.toSevenManifold).isCompactOperator_inclusion (by norm_num)
  have h3 : IsCompactOperator (fun z : XH O × VH O =>
      ((formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1)) (XH.valL O z.1)) :=
    (h1 3).comp_clm ((XH.valL O).comp (ContinuousLinearMap.fst ℝ _ _))
  have h4a : IsCompactOperator (fun z : XH O × VH O =>
      ((vecSCP D.toSevenManifold).inclusion (by norm_num : (0 : ℝ) ≤ 1)) (VH.valL O z.2).1) :=
    hv.comp_clm ((ContinuousLinearMap.fst ℝ _ _).comp ((VH.valL O).comp (ContinuousLinearMap.snd ℝ _ _)))
  have h4b : IsCompactOperator (fun z : XH O × VH O =>
      ((formSCP D.toSevenManifold 0).inclusion (by norm_num : (0 : ℝ) ≤ 1)) (VH.valL O z.2).2) :=
    (h1 0).comp_clm ((ContinuousLinearMap.snd ℝ _ _).comp ((VH.valL O).comp (ContinuousLinearMap.snd ℝ _ _)))
  have h5 : IsCompactOperator (fun z : XH O × VH O =>
      ((vecSCP D.toSevenManifold).inclusion (by norm_num : (1 : ℝ) ≤ 2)) (Wm z.1)) :=
    hv2.comp_clm (Wm.comp (ContinuousLinearMap.fst ℝ _ _))
  exact grpD_compact_prod h3 (grpD_compact_prod (grpD_compact_prod h4a h4b) h5)

/-- Helper `grpD_step1_arith` (statement and use: see the module docstring). -/
theorem grpD_step1_arith (C1 C2 C3 L K b w a : ℝ) (hL : 0 ≤ L) (hK : 0 ≤ K) (hb0 : 0 ≤ b)
    (hw0 : 0 ≤ w) (ha0 : 0 ≤ a)
    (h1 : b ≤ C1 * (L + K)) (h2 : w ≤ C2 * (L + K + b))
    (h3 : a ≤ C3 * (L + w + b + K)) :
    max a b ≤ (|C1| + |C3| * (1 + |C2| * (1 + |C1|) + |C1|) + 1) * (L + K) := by
  set s := L + K with hs
  have hs0 : 0 ≤ s := by positivity
  have hb : b ≤ |C1| * s := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hs0)
  have hw : w ≤ |C2| * (1 + |C1|) * s := by
    calc w ≤ C2 * (s + b) := by simpa [hs, add_assoc] using h2
      _ ≤ |C2| * (s + b) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C2| * (s + |C1| * s) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |C2| * (1 + |C1|) * s := by ring
  have ha : a ≤ |C3| * (1 + |C2| * (1 + |C1|) + |C1|) * s := by
    calc a ≤ C3 * (s + w + b) := by
          have : L + w + b + K = s + w + b := by rw [hs]; ring
          rwa [this] at h3
      _ ≤ |C3| * (s + w + b) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C3| * (s + |C2| * (1 + |C1|) * s + |C1| * s) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |C3| * (1 + |C2| * (1 + |C1|) + |C1|) * s := by ring
  apply max_le
  · nlinarith [abs_nonneg C1, abs_nonneg C3, abs_nonneg C2, mul_nonneg (abs_nonneg C3)
      (mul_nonneg (abs_nonneg C2) (abs_nonneg C1)), mul_nonneg (abs_nonneg C3) (abs_nonneg C1),
      mul_nonneg (abs_nonneg C3) (abs_nonneg C2)]
  · nlinarith [abs_nonneg C1, abs_nonneg C3, abs_nonneg C2, mul_nonneg (abs_nonneg C3)
      (mul_nonneg (abs_nonneg C2) (abs_nonneg C1)), mul_nonneg (abs_nonneg C3) (abs_nonneg C1),
      mul_nonneg (abs_nonneg C3) (abs_nonneg C2)]

/-- Helper `grpD_norm_prod` (statement and use: see the module docstring). -/
theorem grpD_norm_prod {X V : Type*} [NormedAddCommGroup X] [NormedAddCommGroup V] (z : X × V) :
    ‖z‖ = max ‖z.1‖ ‖z.2‖ := Prod.norm_def z

/-- Helper `grpD_norm_smul_clm` (statement and use: see the module docstring). -/
theorem grpD_norm_smul_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (C : ℝ) (hC : 0 ≤ C) (K : E →L[ℝ] F) (z : E) :
    ‖(C • K) z‖ = C * ‖K z‖ := by
  rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_of_nonneg hC]

/-- The assembly of Step 1: the three estimates give `‖z‖ ≤ C‖𝔏_t z‖ + ‖(C • K) z‖`. -/
theorem grpD_step1_abs {X V Y G H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
    (Lt : ℝ → X × V →L[ℝ] Y) (K : X × V →L[ℝ] G) (Wm : X → H) (C1 C2 C3 : ℝ)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : X × V, ‖z.2‖ ≤ C1 * (‖Lt t z‖ + ‖K z‖))
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : X × V, ‖Wm z.1‖ ≤ C2 * (‖Lt t z‖ + ‖K z‖ + ‖z.2‖))
    (h3 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : X × V,
      ‖z.1‖ ≤ C3 * (‖Lt t z‖ + ‖Wm z.1‖ + ‖z.2‖ + ‖K z‖)) :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : X × V, ‖z‖ ≤ C * ‖Lt t z‖ + ‖(C • K) z‖ := by
  have hC : 0 ≤ |C1| + |C3| * (1 + |C2| * (1 + |C1|) + |C1|) + 1 := by positivity
  refine ⟨|C1| + |C3| * (1 + |C2| * (1 + |C1|) + |C1|) + 1, fun t ht z => ?_⟩
  have key := grpD_step1_arith C1 C2 C3 ‖Lt t z‖ ‖K z‖ ‖z.2‖ ‖Wm z.1‖ ‖z.1‖
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (h1 t ht z) (h2 t ht z) (h3 t ht z)
  rw [grpD_norm_prod z, grpD_norm_smul_clm _ hC]
  nlinarith [key]

end Existence
end EinsteinSmallDiameter
