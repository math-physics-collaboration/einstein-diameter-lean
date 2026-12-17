import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux6

/-!
# Helpers 7: the solution map `η ↦ W_η` into `H²` (closed graph)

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

/-- Helper `grpD_exists_Wm` (statement and use: see the module docstring). -/
theorem grpD_exists_Wm (O : SolvOps D) (S : L2F D 4 →L[ℝ] L2F D 3)
    (hS : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      S (smL D 4 w) = smL D 3 (fun x => starφ (D.φ x) Models.four_add_three (w x)))
    (hgg : ∀ (W : HVF D.toSevenManifold 1) (a : HF D.toSevenManifold 1 0),
      (∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
        ⟪toL2 D 3 (O.gmap W), smL D 3 (D.gaugeMap Z)⟫ = ⟪toL2 D 1 a, smL D 1 (flatφ D.φ Z)⟫) →
      RegV 2 W) :
    ∃ Wm : XH O →L[ℝ] HVF D.toSevenManifold 2, ∀ x : XH O,
      ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
        ⟪S (toL2 D 4 (O.P (XH.val O x))) - toL2 D 3 (O.gmap
          ((vecSCP D.toSevenManifold).inclusion (by norm_num) (Wm x))), smL D 3 (D.gaugeMap Z)⟫ = 0 := by
  obtain ⟨hker, hcl⟩ := grpD_T_props O
  obtain ⟨Sol, hSol⟩ := grpD_exists_sol (grpD_T O) hker hcl
  let W1 : XH O →L[ℝ] HVF D.toSevenManifold 1 :=
    Sol.comp (S.comp ((toL2 D 4 : HF D.toSevenManifold 4 0 →L[ℝ] L2F D 4).comp
      (O.P.comp (XH.valL O))))
  have hW1 : ∀ x : XH O, ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
      ⟪S (toL2 D 4 (O.P (XH.val O x))) - toL2 D 3 (O.gmap (W1 x)), smL D 3 (D.gaugeMap Z)⟫ = 0 := by
    intro x Z hZ
    obtain ⟨y, hy, z, hz, hζ, hT⟩ := hSol (S (toL2 D 4 (O.P (XH.val O x))))
    have e : S (toL2 D 4 (O.P (XH.val O x))) - toL2 D 3 (O.gmap (W1 x)) = z := by
      have : toL2 D 3 (O.gmap (W1 x)) = y := hT
      rw [this, sub_eq_iff_eq_add']; exact hζ
    rw [e]
    exact grpD_orth_sig O z hz Z hZ
  have hreg : ∀ x : XH O, RegV 2 (W1 x) := fun x =>
    hgg (W1 x) (O.a (XH.val O x)) (fun Z hZ => grpD_gW_weak O S hS (XH.val O x) (W1 x) (hW1 x) Z hZ)
  choose hle W2 hW2 using hreg
  have hinj := (vecSCP D.toSevenManifold).inclusion_injective (show (1 : ℝ) ≤ 2 by norm_num)
  let L : XH O →ₗ[ℝ] HVF D.toSevenManifold 2 :=
    { toFun := W2
      map_add' := fun a b => by
        apply hinj
        rw [map_add, hW2, hW2, hW2, map_add]
      map_smul' := fun c a => by
        apply hinj
        rw [map_smul, hW2, hW2, map_smul]; rfl }
  have hcont : Continuous L := by
    refine L.continuous_of_seq_closed_graph (fun u x y hu hy => ?_)
    apply hinj
    have h1 : Filter.Tendsto (fun n => (vecSCP D.toSevenManifold).inclusion
        (show (1 : ℝ) ≤ 2 by norm_num) (L (u n))) Filter.atTop
        (nhds ((vecSCP D.toSevenManifold).inclusion (show (1 : ℝ) ≤ 2 by norm_num) y)) :=
      (((vecSCP D.toSevenManifold).inclusion (show (1 : ℝ) ≤ 2 by norm_num)).continuous.tendsto _).comp hy
    have h2 : Filter.Tendsto (fun n => (vecSCP D.toSevenManifold).inclusion
        (show (1 : ℝ) ≤ 2 by norm_num) (L (u n))) Filter.atTop (nhds (W1 x)) := by
      have : (fun n => (vecSCP D.toSevenManifold).inclusion
          (show (1 : ℝ) ≤ 2 by norm_num) (L (u n))) = fun n => W1 (u n) := by
        funext n; exact hW2 (u n)
      rw [this]
      exact (W1.continuous.tendsto _).comp hu
    have := tendsto_nhds_unique h1 h2
    rw [this]
    exact (hW2 x).symm
  refine ⟨⟨L, hcont⟩, fun x Z hZ => ?_⟩
  have : (vecSCP D.toSevenManifold).inclusion (by norm_num) ((⟨L, hcont⟩ : XH O →L[ℝ] HVF D.toSevenManifold 2) x) = W1 x :=
    hW2 x
  rw [this]
  exact hW1 x Z hZ

end Existence
end EinsteinSmallDiameter
