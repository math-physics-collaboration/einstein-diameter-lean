import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux3
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux4
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux5
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.BesselPotential

/-!
# Helpers 6: `𝔤 : H¹ → L²` has closed range and finite kernel; Hodge-type decomposition

Proofs for `SolvInstStepsSplitR.lean`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

/-- Helper `grpD_arith2` (statement and use: see the module docstring). -/
theorem grpD_arith2 (C g ik t ns w : ℝ) (hg : 0 ≤ g) (hik : 0 ≤ ik) (h1 : w ≤ C * (g + ik))
    (h2 : g ≤ ns * t) : w ≤ (|C| * ns) * t + |C| * ik := by
  have h3 : C * (g + ik) ≤ |C| * (g + ik) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg hg hik)
  have h5 : |C| * g ≤ |C| * (ns * t) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  calc w ≤ C * (g + ik) := h1
    _ ≤ |C| * (g + ik) := h3
    _ = |C| * g + |C| * ik := by ring
    _ ≤ |C| * (ns * t) + |C| * ik := by linarith
    _ = (|C| * ns) * t + |C| * ik := by ring

variable {D : G2Datum}

/-- Helper `grpD_gW_weak` (statement and use: see the module docstring). -/
theorem grpD_gW_weak (O : SolvOps D) (S : L2F D 4 →L[ℝ] L2F D 3)
    (hS : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      S (smL D 4 w) = smL D 3 (fun x => starφ (D.φ x) Models.four_add_three (w x)))
    (η : HF D.toSevenManifold 3 1) (W : HVF D.toSevenManifold 1)
    (h : ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
      ⟪S (toL2 D 4 (O.P η)) - toL2 D 3 (O.gmap W), smL D 3 (D.gaugeMap Z)⟫ = 0)
    (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) :
    ⟪toL2 D 3 (O.gmap W), smL D 3 (D.gaugeMap Z)⟫ =
      ⟪toL2 D 1 (O.a η), smL D 1 (flatφ D.φ Z)⟫ := by
  have h1 := h Z hZ
  rw [inner_sub_left] at h1
  have key := grpD_key_P O S hS η Z hZ
  linarith

/-- `T = toL2 ∘ 𝔤 : H¹(TM) → L²_φ(Λ³)`. -/
noncomputable def grpD_T (O : SolvOps D) : HVF D.toSevenManifold 1 →L[ℝ] L2F D 3 :=
  (toL2 D 3 : HF D.toSevenManifold 3 0 →L[ℝ] L2F D 3).comp O.gmap

/-- Helper `grpD_T_props` (statement and use: see the module docstring). -/
theorem grpD_T_props (O : SolvOps D) :
    FiniteDimensional ℝ (grpD_T O).ker ∧ IsClosed ((grpD_T O).range : Set (L2F D 3)) := by
  obtain ⟨C, hC⟩ := gmap_garding O
  let i := (vecSCP D.toSevenManifold).inclusion (by norm_num : (0 : ℝ) ≤ 1)
  have hi : IsCompactOperator i :=
    (vecSCP D.toSevenManifold).isCompactOperator_inclusion (by norm_num)
  let c : HVF D.toSevenManifold 0 →L[ℝ] HVF D.toSevenManifold 0 :=
    (|C|) • ContinuousLinearMap.id ℝ (HVF D.toSevenManifold 0)
  let K : HVF D.toSevenManifold 1 →L[ℝ] HVF D.toSevenManifold 0 := c.comp i
  have hK : IsCompactOperator K := hi.clm_comp c
  have hbound : ∀ W, ‖W‖ ≤ (|C| * ‖((toL2 D 3).symm : L2F D 3 →L[ℝ] HF D.toSevenManifold 3 0)‖) *
      ‖grpD_T O W‖ + ‖K W‖ := by
    intro W
    have h1 := hC W
    have h2 : ‖O.gmap W‖ ≤ ‖((toL2 D 3).symm : L2F D 3 →L[ℝ] HF D.toSevenManifold 3 0)‖ *
        ‖grpD_T O W‖ := by
      have := ((toL2 D 3).symm : L2F D 3 →L[ℝ] HF D.toSevenManifold 3 0).le_opNorm (grpD_T O W)
      simpa [grpD_T] using this
    have h4 : ‖K W‖ = |C| * ‖i W‖ := by
      simp [K, c, norm_smul]
    rw [h4]
    exact grpD_arith2 C _ _ _ _ _ (norm_nonneg _) (norm_nonneg _) h1 h2
  exact ⟨(grpD_T O).finiteDimensional_ker_of_compact_estimate hK hbound,
    (grpD_T O).isClosed_range_of_compact_estimate hK hbound⟩

/-- Helper `grpD_orth_sig` (statement and use: see the module docstring). -/
theorem grpD_orth_sig (O : SolvOps D) (z : L2F D 3) (hz : z ∈ ((grpD_T O).range)ᗮ)
    (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) :
    ⟪z, smL D 3 (D.gaugeMap Z)⟫ = 0 := by
  have h := (Submodule.mem_orthogonal _ _).1 hz (grpD_T O (smV D.toSevenManifold 1 Z)) ⟨_, rfl⟩
  have e2 : grpD_T O (smV D.toSevenManifold 1 Z) = smL D 3 (D.gaugeMap Z) := by
    show toL2 D 3 (O.gmap (smV D.toSevenManifold 1 Z)) = _
    rw [O.gmap_sm Z hZ]
  rw [e2] at h
  rw [real_inner_comm]; exact h

/-- Helper `grpD_gdecomp` (statement and use: see the module docstring). -/
theorem grpD_gdecomp (O : SolvOps D) (ζ : L2F D 3) :
    ∃ W : HVF D.toSevenManifold 1, ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x,
      SmoothVF D.toSevenManifold Z → ⟪ζ - toL2 D 3 (O.gmap W), smL D 3 (D.gaugeMap Z)⟫ = 0 := by
  obtain ⟨hker, hcl⟩ := grpD_T_props O
  obtain ⟨Sol, hSol⟩ := grpD_exists_sol (grpD_T O) hker hcl
  obtain ⟨y, hy, z, hz, hζ, hT⟩ := hSol ζ
  refine ⟨Sol ζ, fun Z hZ => ?_⟩
  have e : ζ - toL2 D 3 (O.gmap (Sol ζ)) = z := by
    have : toL2 D 3 (O.gmap (Sol ζ)) = y := hT
    rw [this, sub_eq_iff_eq_add']; exact hζ
  rw [e]
  exact grpD_orth_sig O z hz Z hZ

end Existence
end EinsteinSmallDiameter
