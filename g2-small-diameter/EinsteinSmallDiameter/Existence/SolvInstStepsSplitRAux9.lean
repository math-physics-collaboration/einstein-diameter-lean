import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux8

/-!
# Helpers 9: `H²` regularity estimate by the closed graph theorem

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

variable {D : G2Datum}

/-- the weak equation `𝔤*𝔤W = a♯` as a closed subspace of `H¹(TM) × L²(Λ¹)`. -/
def grpD_weakSub (O : SolvOps D) : Submodule ℝ (HVF D.toSevenManifold 1 × HF D.toSevenManifold 1 0) where
  carrier := {p | ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
    ⟪toL2 D 3 (O.gmap p.1), smL D 3 (D.gaugeMap Z)⟫ = ⟪toL2 D 1 p.2, smL D 1 (flatφ D.φ Z)⟫}
  add_mem' {p q} hp hq Z hZ := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, inner_add_left]
    rw [hp Z hZ, hq Z hZ]
  zero_mem' Z hZ := by simp
  smul_mem' c p hp Z hZ := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, real_inner_smul_left]
    rw [hp Z hZ]

/-- Helper `grpD_isClosed_weakSub` (statement and use: see the module docstring). -/
theorem grpD_isClosed_weakSub (O : SolvOps D) :
    IsClosed ((grpD_weakSub O : Submodule ℝ _) : Set (HVF D.toSevenManifold 1 × HF D.toSevenManifold 1 0)) := by
  have : ((grpD_weakSub O : Submodule ℝ _) : Set (HVF D.toSevenManifold 1 × HF D.toSevenManifold 1 0)) =
      ⋂ (Z : (x : D.M) → TangentSpace 𝓘₇ x) (_ : SmoothVF D.toSevenManifold Z),
        {p | ⟪toL2 D 3 (O.gmap p.1), smL D 3 (D.gaugeMap Z)⟫ = ⟪toL2 D 1 p.2, smL D 1 (flatφ D.φ Z)⟫} := by
    ext p; simp [grpD_weakSub]
  rw [this]
  refine isClosed_iInter fun Z => isClosed_iInter fun _ => ?_
  exact isClosed_eq (((toL2 D 3).continuous.comp (O.gmap.continuous.comp continuous_fst)).inner
    continuous_const) (((toL2 D 1).continuous.comp continuous_snd).inner continuous_const)

/-- Abstract closed graph lift: a closed subspace `S` of `E₁ × F` whose elements all have first
component in the image of the injection `ι : E₂ → E₁` satisfies `‖V‖ ≤ C (‖ιV‖ + ‖a‖)` for
`(ιV, a) ∈ S`. -/
theorem grpD_closedgraph_lift {E1 F E2 : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    [CompleteSpace E1] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [CompleteSpace E2]
    (ι : E2 →L[ℝ] E1) (hι : Function.Injective ι) (S : Submodule ℝ (E1 × F))
    (hS : IsClosed (S : Set (E1 × F))) (hreg : ∀ p ∈ S, ∃ V : E2, ι V = p.1) :
    ∃ C : ℝ, ∀ (V : E2) (a : F), (ι V, a) ∈ S → ‖V‖ ≤ C * (‖ι V‖ + ‖a‖) := by
  haveI : CompleteSpace S := hS.completeSpace_coe
  have hex : ∀ p : S, ∃ V : E2, ι V = p.1.1 := fun p => hreg p.1 p.2
  choose f hf using hex
  let Φ : S →ₗ[ℝ] E2 :=
    { toFun := f
      map_add' := fun p q => by
        apply hι
        rw [map_add, hf, hf, hf]; rfl
      map_smul' := fun c p => by
        apply hι
        rw [map_smul, hf, hf]; rfl }
  have hcont : Continuous Φ := by
    refine LinearMap.continuous_of_seq_closed_graph Φ (fun u p y hu hy => ?_)
    apply hι
    have h1 : Filter.Tendsto (fun n => ι (Φ (u n))) Filter.atTop (nhds (ι y)) :=
      (ι.continuous.tendsto _).comp hy
    have h2 : Filter.Tendsto (fun n => ι (Φ (u n))) Filter.atTop (nhds p.1.1) := by
      have : (fun n => ι (Φ (u n))) = fun n => (u n).1.1 := by
        funext n; exact hf (u n)
      rw [this]
      exact (continuous_fst.tendsto _).comp ((continuous_subtype_val.tendsto _).comp hu)
    rw [tendsto_nhds_unique h1 h2]
    exact (hf p).symm
  let Φc : S →L[ℝ] E2 := ⟨Φ, hcont⟩
  refine ⟨‖Φc‖, fun V a h => ?_⟩
  let p : S := ⟨(ι V, a), h⟩
  have e : V = Φc p := hι (by
    show ι V = ι (f p)
    rw [hf p])
  have hp : ‖p‖ ≤ ‖ι V‖ + ‖a‖ := by
    show ‖(ι V, a)‖ ≤ _
    rw [Prod.norm_def]; exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  calc ‖V‖ = ‖Φc p‖ := by rw [← e]
    _ ≤ ‖Φc‖ * ‖p‖ := Φc.le_opNorm p
    _ ≤ ‖Φc‖ * (‖ι V‖ + ‖a‖) := mul_le_mul_of_nonneg_left hp (ContinuousLinearMap.opNorm_nonneg _)

/-- Helper `grpD_GG` (statement and use: see the module docstring). -/
theorem grpD_GG (O : SolvOps D)
    (hgg : ∀ (W : HVF D.toSevenManifold 1) (a : HF D.toSevenManifold 1 0),
      (∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
        ⟪toL2 D 3 (O.gmap W), smL D 3 (D.gaugeMap Z)⟫ = ⟪toL2 D 1 a, smL D 1 (flatφ D.φ Z)⟫) →
      RegV 2 W) :
    ∃ C : ℝ, ∀ (W : HVF D.toSevenManifold 2) (a : HF D.toSevenManifold 1 0),
      (∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
        ⟪toL2 D 3 (O.gmap ((vecSCP D.toSevenManifold).inclusion (by norm_num) W)),
          smL D 3 (D.gaugeMap Z)⟫ = ⟪toL2 D 1 a, smL D 1 (flatφ D.φ Z)⟫) →
      ‖W‖ ≤ C * (‖(vecSCP D.toSevenManifold).inclusion (show (1 : ℝ) ≤ 2 by norm_num) W‖ + ‖a‖) :=
  grpD_closedgraph_lift ((vecSCP D.toSevenManifold).inclusion (show (1 : ℝ) ≤ 2 by norm_num))
    ((vecSCP D.toSevenManifold).inclusion_injective (show (1 : ℝ) ≤ 2 by norm_num)) (grpD_weakSub O)
    (grpD_isClosed_weakSub O) (fun p hp => by
      obtain ⟨_, V', h⟩ := hgg p.1 p.2 hp
      exact ⟨V', h⟩)

end Existence
end EinsteinSmallDiameter
