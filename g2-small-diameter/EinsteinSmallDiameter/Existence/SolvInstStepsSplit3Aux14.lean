import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux12
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux13
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux10
import EinsteinSmallDiameter.Existence.SolvInstRegWAux2
import EinsteinSmallDiameter.Existence.SolvInstGGRegAux2
import EinsteinSmallDiameter.Existence.SolvInstBackOpDFin

/-!
# `ddReg`: `H²` regularity of a weak `H¹` solution of `𝒟*𝒟 u = a`

**Statement `ddReg_main`.**  `u ∈ H¹(Λ³)`, `a ∈ L²(Λ³)` with
`⟪Pu, PZ⟫ + ⟪dPu, dPZ⟫ + ⟪𝔤*u, 𝔤*Z⟫ = ⟪a, Z⟫` for every smooth 3-form `Z` (inner products of the `L²_φ`
structures of degrees 4, 5, 1, 3).  Then `u ∈ H²`.  (For the equation `(𝒟*𝒟 + 1)u = w` take `a = w - u`.)

Proof (three-term version of `GGR.gg_reg_gen`): the order-2 test-side operator
`R = ∑ₖ Eₖᵖ ∘ Bₖ`, `Bₖ = ψ ∘ Qₖ ∘ ψ⁻¹` (`ψ = psiL`, `Qₖ = ddQk` the full primal operators) has bijective symbol
(`DDR.ddr_sq3_abs` with `d_hinj`), and `T_u ∘ R = T_a` is `H⁰`.
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM RealInnerProductSpace
open Bundle TauCeti TauCeti.BundleTest MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace DDR

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open L2TAux SolvOpsAux

variable (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (c : ℝ)

/-- `ψ_u(u) = |u|² ρ'` for `RegWA.psiL`. -/
theorem ddr_psi_pos {k : ℕ} (x : D.M) (u : FormBundle D.toSevenManifold k x) :
    ∃ m : ℝ, 0 ≤ m ∧ (m = 0 → u = 0) ∧
      RegWA.psiL D o c x u u = m • (c • SolvOpsAux.nuC o x (volG D o x)) := by
  refine ⟨innerKφ (D.φ x) u u, L2FormsAux.innerKφ_nonneg _ _, fun h => ?_, ?_⟩
  · by_contra hu
    exact absurd h (ne_of_gt (L2FormsAux.innerKφ_pos (D.positive x) hu))
  · rw [RegWA.psiL_apply, smul_smul, mul_comm c]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- One term of the distributional identity: `((T_u ∘ Eᵖ) ∘ B) φ = ⟪toL2 (L u), [Op Z]⟫` with `Z = ψ⁻¹ φ`. -/
theorem ddr_term {k : ℕ}
    (hc : ∀ g : D.M → ℝ, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ g →
      TauCeti.integralDensity (fun x => SolvOpsAux.nuC o x ((c * g x) • volG D o x)) = D.intU g)
    (Qk : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre k, FormBundle D.toSevenManifold k⟯)
    (Opk : TauCeti.RoughForm 𝓘₇ D.M ℝ 3 → TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hQapp : ∀ (t : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯) (x : D.M),
      Qk t x = Opk (fun y => (t y : FormBundle D.toSevenManifold 3 y)) x)
    (hOpk : ∀ Z, TauCeti.IsSmoothForm 𝓘₇ ∞ Z → TauCeti.IsSmoothForm 𝓘₇ ∞ (Opk Z))
    (Ji : (x : D.M) → TestBundle D.toSevenManifold 3 x →L[ℝ] FormBundle D.toSevenManifold 3 x)
    (hJiS : SmoothHom (V₁ := TestBundle D.toSevenManifold 3) (V₂ := FormBundle D.toSevenManifold 3) 7
      (FormFibre 3 →L[ℝ] ℝ) (FormFibre 3) Ji)
    (E : ExplT 7 (FormFibre 3) (FormFibre k) (V₁ := FormBundle D.toSevenManifold 3)
      (V₂ := FormBundle D.toSevenManifold k) Opk)
    (L : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold k 0)
    (hL : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      L (smH D.toSevenManifold 3 1 w) = smH D.toSevenManifold k 0 (fun x => Opk (fun y => w y) x))
    (hB : (ptSec (RegWA.psiL_smooth D o c k) ∘ₗ Qk ∘ₗ ptSec hJiS) ∈ differentialOperators ℝ
      C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3 →L[ℝ] ℝ, TestBundle D.toSevenManifold 3⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre k →L[ℝ] ℝ, TestBundle D.toSevenManifold k⟯ 1)
    (u : HF D.toSevenManifold 3 1)
    (φ : BundleTest 𝓘(ℝ, CoordinateSpace 7) (FormFibre 3 →L[ℝ] ℝ) (TestBundle D.toSevenManifold 3)) :
    (localOperatorDualCLM (ptSec (RegWA.psiL_smooth D o c k) ∘ₗ Qk ∘ₗ ptSec hJiS)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hB)
      (localOperatorDualCLM E.P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E.mem)
        ((formSCP D.toSevenManifold 3).toDistribution 1 u))) φ =
    ⟪toL2 D k (L u), smL D k (Opk (fun y => (Ji y (φ y) : FormBundle D.toSevenManifold 3 y)))⟫ := by
  rw [← explT_dist_eq D E L hL u, localOperatorDualCLM_apply]
  set Z : (x : D.M) → FormBundle D.toSevenManifold 3 x := fun y => Ji y (φ y) with hZdef
  have hZ : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 3 from Z) :=
    (mem_SmF_iff (D := D.toSevenManifold) _).1 (hJiS.apply_mem (u := fun x => φ x) φ.contMDiff)
  have hψ : ∀ x, (localOperatorCLM (ptSec (RegWA.psiL_smooth D o c k) ∘ₗ Qk ∘ₗ ptSec hJiS)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hB) φ) x =
      psiSec D o (Opk Z) c x := by
    intro x
    rw [localOperatorCLM_apply]
    show RegWA.psiL D o c x (Qk (ptSec hJiS ((ofCompactlySupported _ _ _).symm φ).val) x) = _
    rw [hQapp]
    exact RegWA.psiL_eq_psiSec D o c (Opk Z) x
  exact (GGR.ggr_l2T D o c hc (Opk Z) (hOpk Z hZ) _ hψ (L u)).symm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- **`ddReg`.** A weak `H¹` solution of `𝒟*𝒟 u = a` (`a ∈ L²`) lies in `H²`. -/
theorem ddReg_main {D : G2Datum} (O : SolvOps D) (u : HF D.toSevenManifold 3 1)
    (a : HF D.toSevenManifold 3 0)
    (h : ∀ Z : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ Z →
      ⟪toL2 D 4 (O.P u), smL D 4 (D.P Z)⟫ + ⟪toL2 D 5 (O.dP u), smL D 5 (TauCeti.mextDeriv (D.P Z))⟫ +
        ⟪toL2 D 1 (O.gauge u), smL D 1 (gaugeForm1 D.φ Z)⟫ = ⟪toL2 D 3 a, smL D 3 Z⟫) :
    RegF 2 u := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨c, hc0, hc⟩ := RegWA.c_ne_zero D o
  obtain ⟨Ji, hJiS, hJi⟩ := RegWA.psiL_inv D o c hc0 3
  have hB1 := comp_mem_differentialOperators (ptSec_mem (RegWA.psiL_smooth D o c 4))
    (comp_mem_differentialOperators (ddQ1_mem D) (ptSec_mem hJiS))
  have hB2 := comp_mem_differentialOperators (ptSec_mem (RegWA.psiL_smooth D o c 5))
    (comp_mem_differentialOperators (ddQ2_mem D) (ptSec_mem hJiS))
  have hB3 := comp_mem_differentialOperators (ptSec_mem (RegWA.psiL_smooth D o c 1))
    (comp_mem_differentialOperators (ddQ3_mem D) (ptSec_mem hJiS))
  set T := (formSCP D.toSevenManifold 3).toDistribution 1 u with hT
  have hmain : ∀ x : D.M, IsLocallySobolevAt (0 + 2) T x := by
    intro x
    have hid : localOperatorDualCLM (ptSec (RegWA.psiL_smooth D o c 4) ∘ₗ ddQ1 D ∘ₗ ptSec hJiS)
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hB1)
          (localOperatorDualCLM (explT_P D o).P
            (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_P D o).mem) T) +
        localOperatorDualCLM (ptSec (RegWA.psiL_smooth D o c 5) ∘ₗ ddQ2 D ∘ₗ ptSec hJiS)
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hB2)
          (localOperatorDualCLM (explT_dP D o).P
            (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_dP D o).mem) T) +
        localOperatorDualCLM (ptSec (RegWA.psiL_smooth D o c 1) ∘ₗ ddQ3 D ∘ₗ ptSec hJiS)
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hB3)
          (localOperatorDualCLM (explT_gauge D o).P
            (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_gauge D o).mem) T) =
        (formSCP D.toSevenManifold 3).toDistribution 0 a := by
      ext φ
      set Z : (y : D.M) → FormBundle D.toSevenManifold 3 y := fun y => Ji y (φ y) with hZdef
      have hZ : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 3 from Z) :=
        (mem_SmF_iff (D := D.toSevenManifold) _).1 (hJiS.apply_mem (u := fun x => φ x) φ.contMDiff)
      simp only [ContinuousLinearMap.add_apply]
      rw [ddr_term D o c hc (ddQ1 D) (fun w => D.P w) (ddQ1_apply D) (fun Z hZ => isSmoothForm_P Z hZ)
          Ji hJiS (explT_P D o) O.P (fun w hw => O.P_sm w hw) hB1 u φ,
        ddr_term D o c hc (ddQ2 D) (fun w => TauCeti.mextDeriv (D.P w)) (ddQ2_apply D)
          (fun Z hZ => isSmoothForm_mextDeriv' (isSmoothForm_P Z hZ))
          Ji hJiS (explT_dP D o) O.dP (fun w hw => O.dP_sm w hw) hB2 u φ,
        ddr_term D o c hc (ddQ3 D) (fun w => gaugeForm1 D.φ w) (ddQ3_apply D)
          (fun Z hZ => GrpE.isSmoothForm_gaugeForm1_E Z hZ)
          Ji hJiS (explT_gauge D o) O.gauge (fun w hw => O.gauge_sm w hw) hB3 u φ]
      have hψ : ∀ y, φ y = psiSec D o (show TauCeti.RoughForm 𝓘₇ D.M ℝ 3 from Z) c y := by
        intro y
        refine (hJi y (φ y)).symm.trans ?_
        exact RegWA.psiL_eq_psiSec D o c (show TauCeti.RoughForm 𝓘₇ D.M ℝ 3 from Z) y
      rw [← GGR.ggr_l2T D o c hc _ hZ φ hψ a]
      exact h _ hZ
    have hloc := ((formSCP D.toSevenManifold 3).memSobolev_iff_forall_isLocallySobolevAt.1
      ((formSCP D.toSevenManifold 3).memSobolev_toDistribution 0 a) x)
    refine ddr_sq3_abs (n := 7) (by norm_num) (explT_P D o) (explT_dP D o) (explT_gauge D o)
      (ddQ1 D) (ddQ2 D) (ddQ3 D) (ddQ1_mem D) (ddQ2_mem D) (ddQ3_mem D)
      (ddQ1_symb D o) (ddQ2_symb D o) (ddQ3_symb D o)
      (fun x => RegWA.psiL D o c x (k := 4)) (fun x => RegWA.psiL D o c x (k := 5))
      (fun x => RegWA.psiL D o c x (k := 1))
      (RegWA.psiL_smooth D o c 4) (RegWA.psiL_smooth D o c 5) (RegWA.psiL_smooth D o c 1)
      (fun x => RegWA.psiL D o c x (k := 3)) Ji hJiS hJi
      (fun x => c • SolvOpsAux.nuC o x (volG D o x))
      (fun x => smul_ne_zero hc0 (RegWA.nuC_volG_ne' D o x))
      (fun x v => ddr_psi_pos D o c x v) (fun x v => ddr_psi_pos D o c x v)
      (fun x v => ddr_psi_pos D o c x v) (fun x => finite_test o x 3)
      (fun x ξ hξ v h1 h2 h3 => d_hinj D x ξ hξ v ((explT_P_symb D o x ξ v).symm.trans h1)
        (by rw [← explT_dP_symb D o x ξ v]; exact h2)
        (by rw [← explT_gauge_symb D o x ξ v]; exact h3)) ?_
    rw [hid]
    simpa using hloc
  have hm : (formSCP D.toSevenManifold 3).MemSobolev 2 T := by
    rw [show (2 : ℝ) = 0 + 2 by norm_num, SquareChartPartition.memSobolev_iff_forall_isLocallySobolevAt]
    exact hmain
  refine ⟨by norm_num, (formSCP D.toSevenManifold 3).ofMemSobolev 2 hm, ?_⟩
  apply (formSCP D.toSevenManifold 3).toDistribution_injective 1
  rw [(formSCP D.toSevenManifold 3).toDistribution_inclusion,
    (formSCP D.toSevenManifold 3).toDistribution_ofMemSobolev]

end DDR
end Existence
end EinsteinSmallDiameter
