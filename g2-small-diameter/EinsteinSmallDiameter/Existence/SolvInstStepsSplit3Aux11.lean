import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux10

/-!
# Helpers (11): compactness of `(1 - Π)⋆P` (core of `step3_gW_compact`)

`gW_compact_core`: for a bounded `L : X → L²_φ(Λ³)` from a Banach space whose values satisfy the weak
equation `⟪L x, 𝔤Z⟫ = ⟪a x, Z♭⟫` with `a` bounded, the operator `L - Π L` is compact: it is
`𝔤 ∘ (H² ⊂ H¹) ∘ B` with `B x ∈ H²` the (closed-graph) `H²` lift of `W_x` (`gg_reg`), Rellich.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpE

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

variable {D : G2Datum} (O : SolvOps D)

set_option maxRecDepth 200000 in
/-- **Proved (from `gg_reg`, `exists_Sol`, Rellich).** -/
theorem gW_compact_core (O : SolvOps D) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (L : X →L[ℝ] L2F D 3) (a : X →L[ℝ] L2F D 1)
    (hweak : ∀ (x : X) (Z : (y : D.M) → TangentSpace 𝓘₇ y), SmoothVF D.toSevenManifold Z →
      ⟪L x, smL D 3 (D.gaugeMap Z)⟫ = ⟪a x, smL D 1 (flatφ D.φ Z)⟫) :
    IsCompactOperator (L - (Sig D).subtypeL.comp ((Sig D).orthogonalProjectionOnto.comp L)) := by
  obtain ⟨Sol, hSol1, -⟩ := exists_Sol O
  let W1 : X →L[ℝ] HVF D.toSevenManifold 1 := Sol.comp L
  have hW1 : ∀ x : X, ∀ Z : (y : D.M) → TangentSpace 𝓘₇ y, SmoothVF D.toSevenManifold Z →
      ⟪toL2 D 3 (O.gmap (W1 x)), smL D 3 (D.gaugeMap Z)⟫ =
        ⟪toL2 D 1 ((toL2 D 1).symm (a x)), smL D 1 (flatφ D.φ Z)⟫ := by
    intro x Z hZ
    have h1 : ⟪L x - toL2 D 3 (O.gmap (W1 x)), smL D 3 (D.gaugeMap Z)⟫ = 0 := hSol1 (L x) Z hZ
    rw [inner_sub_left, sub_eq_zero] at h1
    rw [ContinuousLinearEquiv.apply_symm_apply, ← h1]
    exact hweak x Z hZ
  have hreg : ∀ x : X, RegV 2 (W1 x) := fun x => gg_reg O (W1 x) _ (hW1 x)
  choose hle W2 hW2 using hreg
  have hinj := (vecSCP D.toSevenManifold).inclusion_injective (show (1 : ℝ) ≤ 2 by norm_num)
  let Lm : X →ₗ[ℝ] HVF D.toSevenManifold 2 :=
    { toFun := W2
      map_add' := fun p q => by
        apply hinj
        rw [map_add, hW2, hW2, hW2, map_add]
      map_smul' := fun c p => by
        apply hinj
        rw [map_smul, hW2, hW2, map_smul]; rfl }
  have hcont : Continuous Lm := by
    refine Lm.continuous_of_seq_closed_graph (fun u x y hu hy => ?_)
    apply hinj
    have h1 : Filter.Tendsto (fun n => (vecSCP D.toSevenManifold).inclusion
        (show (1 : ℝ) ≤ 2 by norm_num) (Lm (u n))) Filter.atTop
        (nhds ((vecSCP D.toSevenManifold).inclusion (show (1 : ℝ) ≤ 2 by norm_num) y)) :=
      (((vecSCP D.toSevenManifold).inclusion (show (1 : ℝ) ≤ 2 by norm_num)).continuous.tendsto _).comp hy
    have h2 : Filter.Tendsto (fun n => (vecSCP D.toSevenManifold).inclusion
        (show (1 : ℝ) ≤ 2 by norm_num) (Lm (u n))) Filter.atTop (nhds (W1 x)) := by
      have : (fun n => (vecSCP D.toSevenManifold).inclusion
          (show (1 : ℝ) ≤ 2 by norm_num) (Lm (u n))) = fun n => W1 (u n) := by
        funext n; exact hW2 (u n)
      rw [this]
      exact (W1.continuous.tendsto _).comp hu
    have := tendsto_nhds_unique h1 h2
    rw [this]
    exact (hW2 x).symm
  let B : X →L[ℝ] HVF D.toSevenManifold 2 := ⟨Lm, hcont⟩
  let incl : HVF D.toSevenManifold 2 →L[ℝ] HVF D.toSevenManifold 1 :=
    (vecSCP D.toSevenManifold).inclusion (show (1 : ℝ) ≤ 2 by norm_num)
  let T : HVF D.toSevenManifold 1 →L[ℝ] L2F D 3 := (toL2 D 3 : _ →L[ℝ] L2F D 3).comp O.gmap
  have hi : IsCompactOperator incl := (vecSCP D.toSevenManifold).isCompactOperator_inclusion (by norm_num)
  have hc : IsCompactOperator (T.comp incl) := hi.clm_comp T
  have heq : (L - (Sig D).subtypeL.comp ((Sig D).orthogonalProjectionOnto.comp L)) = (T.comp incl).comp B := by
    ext1 x
    have hx : incl (B x) = W1 x := hW2 x
    have hmem : L x - toL2 D 3 (O.gmap (W1 x)) ∈ Sig D := hSol1 (L x)
    have hρ : toL2 D 3 (O.gmap (W1 x)) ∈ (Sig D)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      exact orth_gmap1 O _ v hv
    have hsplit : L x = (L x - toL2 D 3 (O.gmap (W1 x))) + toL2 D 3 (O.gmap (W1 x)) := by abel
    have hPi : ((Sig D).orthogonalProjectionOnto (L x) : L2F D 3) = L x - toL2 D 3 (O.gmap (W1 x)) := by
      have h2 : (Sig D).orthogonalProjectionOnto (L x) = ⟨L x - toL2 D 3 (O.gmap (W1 x)), hmem⟩ := by
        conv_lhs => rw [hsplit]
        rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := Sig D) ⟨_, hmem⟩,
          (Submodule.orthogonalProjectionOnto_eq_zero_iff).2 hρ, add_zero]
      rw [h2]
    show L x - ((Sig D).orthogonalProjectionOnto (L x) : L2F D 3) = T (incl (B x))
    rw [hPi, hx]
    show _ = toL2 D 3 (O.gmap (W1 x))
    abel
  rw [heq]
  exact hc.comp_clm B

end GrpE
end Existence
end EinsteinSmallDiameter
