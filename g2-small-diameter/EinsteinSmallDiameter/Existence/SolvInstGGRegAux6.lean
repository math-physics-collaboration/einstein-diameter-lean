import EinsteinSmallDiameter.Existence.SolvInstGGRegAux5

/-!
# `gg_reg`, auxiliary file 6: the lemma `gg_reg` (`H²` regularity for `𝔤*𝔤`)

`gg_reg_main`: a weak solution `W ∈ H¹(TM)` of `⟪𝔤W, 𝔤Z⟫ = ⟪a, Z♭⟫` (`Z` smooth) with `a ∈ L²` lies in `H²`.
Proof: the order-2 test-side operator `R = (explT_gmap).P ∘ (ψ ∘ 𝔤 ∘ J⁻¹)` has bijective symbol (`ggr_sq_abs`,
`g_hinj`), and `T_W ∘ R = T_a ∘ M ∈ H⁰` (`ggr_dist_id`).
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM RealInnerProductSpace
open Bundle TauCeti TauCeti.BundleTest MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GGR

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open L2TAux SolvOpsAux

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 200000 in
theorem gg_reg_gen {D : G2Datum} (O : SolvOps D)
    (S : (x : D.M) → FormBundle D.toSevenManifold 3 x →L[ℝ] FormBundle D.toSevenManifold 3 x)
    (hS : SmoothHom (V₁ := FormBundle D.toSevenManifold 3) (V₂ := FormBundle D.toSevenManifold 3) 7
      (FormFibre 3) (FormFibre 3) S)
    (hSpos : ∀ (x : D.M) (u : FormBundle D.toSevenManifold 3 x),
      0 ≤ innerKφ (D.φ x) u (S x u) ∧ (innerKφ (D.φ x) u (S x u) = 0 → u = 0))
    (W : HVF D.toSevenManifold 1)
    (a : HF D.toSevenManifold 1 0)
    (h : ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
      ⟪toL2 D 3 (O.gmap W), smL D 3 (fun x => S x (D.gaugeMap Z x))⟫ =
        ⟪toL2 D 1 a, smL D 1 (flatφ D.φ Z)⟫) :
    RegV 2 W := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨c, hc⟩ := density_volG D o
  have hc0 : c ≠ 0 := ggr_c_ne D o c hc
  obtain ⟨Ji, hJiS, hJi⟩ := gjInv_ex D o
  have hM : SmoothHom (V₁ := TestBundleV D.toSevenManifold) (V₂ := TestBundle D.toSevenManifold 1) 7
      (CoordinateSpace 7 →L[ℝ] ℝ) (FormFibre 1 →L[ℝ] ℝ)
      (fun x => (psiL D o c x (k := 1)).comp ((flatL D x).comp (Ji x))) :=
    backJ_smoothHom_comp D (backJ_smoothHom_comp D hJiS (smoothHom_flatL D)) (psiL_smooth D o c 1)
  set T := (vecSCP D.toSevenManifold).toDistribution 1 W with hT
  have hmain : ∀ x : D.M, IsLocallySobolevAt (0 + 2) T x := by
    intro x
    have hid := ggr_dist_id D o O c S hS hc Ji hJiS hM W a h
    have hloc := ((formSCP D.toSevenManifold 1).memSobolev_iff_forall_isLocallySobolevAt.1
      ((formSCP D.toSevenManifold 1).memSobolev_toDistribution 0 a) x).localOperatorDualCLM
      (ptSec_mem hM)
    refine ggr_sq_abs (n := 7) (by norm_num) (explT_gmap D o) (ggQ D) (ggQ_mem D) (ggQ_symb D o)
      (fun x => (psiL D o c x (k := 3)).comp (S x)) (ggr_JS_smooth D o c S hS) (gjMap D o) Ji hJiS hJi
      (fun x => c • SolvOpsAux.nuC o x (volG D o x))
      (fun x => smul_ne_zero hc0 (nuC_volG_ne D o x))
      (fun x u => by
        refine ⟨innerKφ (D.φ x) u (S x u), (hSpos x u).1, (hSpos x u).2, ?_⟩
        show psiL D o c x (S x u) u = _
        rw [psiL_apply, smul_smul, mul_comm c]) (fun x => finite_testV D o x)
      (fun x ξ hξ u hu => g_hinj D x ξ hξ u (by rw [← explT_gmap_symb]; exact hu)) ?_
    rw [hid]
    simpa using hloc
  have hm : (vecSCP D.toSevenManifold).MemSobolev 2 T := by
    rw [show (2 : ℝ) = 0 + 2 by norm_num, SquareChartPartition.memSobolev_iff_forall_isLocallySobolevAt]
    exact hmain
  refine ⟨by norm_num, (vecSCP D.toSevenManifold).ofMemSobolev 2 hm, ?_⟩
  apply (vecSCP D.toSevenManifold).toDistribution_injective 1
  rw [(vecSCP D.toSevenManifold).toDistribution_inclusion,
    (vecSCP D.toSevenManifold).toDistribution_ofMemSobolev]

set_option maxRecDepth 200000 in
/-- **`gg_reg`** (order-2 regularity for `𝔤*𝔤`): the case `S = id`. -/
theorem gg_reg_main {D : G2Datum} (O : SolvOps D) (W : HVF D.toSevenManifold 1)
    (a : HF D.toSevenManifold 1 0)
    (h : ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
      ⟪toL2 D 3 (O.gmap W), smL D 3 (D.gaugeMap Z)⟫ = ⟪toL2 D 1 a, smL D 1 (flatφ D.φ Z)⟫) :
    RegV 2 W :=
  gg_reg_gen O (fun x => ContinuousLinearMap.id ℝ (FormBundle D.toSevenManifold 3 x)) (ggr_hI3 D)
    (fun x u => ⟨L2FormsAux.innerKφ_nonneg _ _, fun h0 => by
      by_contra hu
      exact absurd h0 (ne_of_gt (L2FormsAux.innerKφ_pos (D.positive x) hu))⟩) W a h

end GGR
end Existence
end EinsteinSmallDiameter
