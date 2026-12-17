import EinsteinSmallDiameter.Existence.SolvInstDiracAdjAux6

/-!
# `exists_c_diracAdjReg`, auxiliary file 7: the lemma, unfolded

`exists_c_diracAdjReg_main`: `DiracAdjReg D s` (as in `SolvInstStepsSplitRegW.lean`, unfolded to avoid an
import cycle) for small torsion, `s ∈ [0,1]`.  Proof: `T_z ∘ PP = T_h ∘ M ∈ H⁰` (`adj_dist_id`), hence
`T_z ∈ H¹` (`adj_pair_localReg`, from `diracS_hinj`), hence `z₁, z₂ ∈ H¹`.
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM RealInnerProductSpace
open Bundle TauCeti TauCeti.BundleTest MeasureTheory Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace DiracAdj

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open L2TAux SolvOpsAux GGR

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3200000 in
/-- **`exists_c_diracAdjReg`, unfolded.** -/
theorem exists_c_diracAdjReg_main : ∃ c : ℝ, 0 < c ∧ ∀ D : G2Datum,
    (∀ x : D.M, formNorm (D.φ x) (D.T₁ x) ≤ c * |D.τ₀|) → ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ z h : HF D.toSevenManifold 1 0 × HF D.toSevenManifold 0 0,
    (∀ (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ), SmoothVF D.toSevenManifold V →
      ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u →
        ⟪toL2 D 1 z.1, smL D 1 (diracS D s V u)⟫ +
          ⟪toL2 D 0 z.2, smL D 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V)))⟫ =
        ⟪toL2 D 1 h.1, smL D 1 (flatφ D.φ V)⟫ +
          ⟪toL2 D 0 h.2, smL D 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u)⟫) →
    RegF 1 z.1 ∧ RegF 1 z.2 := by
  obtain ⟨c0, hc0, hI⟩ := diracS_hinj
  refine ⟨c0, hc0, fun D hS s hs z h H => ?_⟩
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨c, hc⟩ := density_volG D o
  have hcne : c ≠ 0 := ggr_c_ne D o c hc
  have hI' : ∀ (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ (V : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) (u : FormBundle D.toSevenManifold 0 x),
      diracL D s x (dSymb D 3 x ξ (intL D D.ψ x V)) +
        diracL D s x (dSymb D 3 x ξ (scalL D x u)) = 0 →
      negStarL70 D x (dSymb D 6 x ξ (starL16 D x (flatL D x V))) = 0 → V = 0 ∧ u = 0 :=
    fun x ξ hξ V u h1 h2 => hI D x s hs (hS x) ξ hξ V u h1 h2
  set TA := (formSCP D.toSevenManifold 1).toDistribution 0 z.1 with hTA
  set TB := (formSCP D.toSevenManifold 0).toDistribution 0 z.2 with hTB
  have hid := adj_dist_id D o c s hc z h H
  have hloc : ∀ x : D.M, IsLocallySobolevAt 1
      (SolvSymbSq.pushD (hInl D) TA + SolvSymbSq.pushD (hInr D) TB) x := by
    intro x
    refine adj_pair_localReg D o c s hcne hI' (x := x) ?_
    rw [hid]
    have k1 := ((formSCP D.toSevenManifold 1).memSobolev_iff_forall_isLocallySobolevAt.1
      ((formSCP D.toSevenManifold 1).memSobolev_toDistribution 0 h.1) x).localOperatorDualCLM
      (R1_mem D o c)
    have k0 := ((formSCP D.toSevenManifold 0).memSobolev_iff_forall_isLocallySobolevAt.1
      ((formSCP D.toSevenManifold 0).memSobolev_toDistribution 0 h.2) x).localOperatorDualCLM
      (R0_mem D o c)
    simp only [Nat.cast_zero, sub_zero] at k1 k0
    exact k1.add k0
  have hA : ∀ x : D.M, IsLocallySobolevAt 1 TA x := by
    intro x
    have := SolvSymbSq.isLocallySobolevAt_pushD (prodHom_fst (V₁ := FormBundle D.toSevenManifold 1)
      (V₂ := FormBundle D.toSevenManifold 0)) (hloc x)
    rwa [pairAbs_proj_inj (prodHom_fst (V₁ := FormBundle D.toSevenManifold 1)
      (V₂ := FormBundle D.toSevenManifold 0)) (prodHom_snd (V₁ := FormBundle D.toSevenManifold 1)
      (V₂ := FormBundle D.toSevenManifold 0)) (hInl D) (hInr D) (fun x v => rfl) (fun x v => rfl) TA TB]
        at this
  have hB : ∀ x : D.M, IsLocallySobolevAt 1 TB x := by
    intro x
    have := SolvSymbSq.isLocallySobolevAt_pushD (prodHom_snd (V₁ := FormBundle D.toSevenManifold 1)
      (V₂ := FormBundle D.toSevenManifold 0)) (hloc x)
    rw [add_comm] at this
    rwa [pairAbs_proj_inj (prodHom_snd (V₁ := FormBundle D.toSevenManifold 1)
      (V₂ := FormBundle D.toSevenManifold 0)) (prodHom_fst (V₁ := FormBundle D.toSevenManifold 1)
      (V₂ := FormBundle D.toSevenManifold 0)) (hInr D) (hInl D) (fun x v => rfl) (fun x v => rfl) TB TA]
        at this
  have hmA : (formSCP D.toSevenManifold 1).MemSobolev 1 TA := by
    rw [show (1 : ℝ) = 0 + 1 by norm_num, SquareChartPartition.memSobolev_iff_forall_isLocallySobolevAt]
    exact fun x => by simpa using hA x
  have hmB : (formSCP D.toSevenManifold 0).MemSobolev 1 TB := by
    rw [show (1 : ℝ) = 0 + 1 by norm_num, SquareChartPartition.memSobolev_iff_forall_isLocallySobolevAt]
    exact fun x => by simpa using hB x
  refine ⟨⟨by norm_num, (formSCP D.toSevenManifold 1).ofMemSobolev 1 hmA, ?_⟩,
    ⟨by norm_num, (formSCP D.toSevenManifold 0).ofMemSobolev 1 hmB, ?_⟩⟩
  · apply (formSCP D.toSevenManifold 1).toDistribution_injective 0
    rw [(formSCP D.toSevenManifold 1).toDistribution_inclusion,
      (formSCP D.toSevenManifold 1).toDistribution_ofMemSobolev]
  · apply (formSCP D.toSevenManifold 0).toDistribution_injective 0
    rw [(formSCP D.toSevenManifold 0).toDistribution_inclusion,
      (formSCP D.toSevenManifold 0).toDistribution_ofMemSobolev]

end DiracAdj
end Existence
end EinsteinSmallDiameter
