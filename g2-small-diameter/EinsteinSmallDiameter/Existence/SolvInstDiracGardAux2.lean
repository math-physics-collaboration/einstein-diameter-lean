import EinsteinSmallDiameter.Existence.SolvInstDiracGardAux1

/-!
# Gårding inequality for the Dirac pair: closed graph step and `exists_c_diracGard` (proof)
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM
open Bundle TauCeti TauCeti.BundleTest

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

theorem dg_pm {R M₁ M₂ M₃ M₄ : Type*} [Semiring R] [TopologicalSpace M₁] [AddCommMonoid M₁]
    [Module R M₁] [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂] [TopologicalSpace M₃]
    [AddCommMonoid M₃] [Module R M₃] [TopologicalSpace M₄] [AddCommMonoid M₄] [Module R M₄]
    (f : M₁ →L[R] M₂) (g : M₃ →L[R] M₄) (a : M₁ × M₃) : (f.prodMap g) a = (f a.1, g a.2) := rfl

/-- The inclusion `H¹ × H¹ → H⁰ × H⁰` (same as `dgIncl` of `SolvInstStepsSplitRegW`). -/
noncomputable def dgIncl (D : SevenManifold) : HVF D 1 × HF D 0 1 →L[ℝ] HVF D 0 × HF D 0 0 :=
  ((vecSCP D).inclusion (by norm_num : (0 : ℝ) ≤ 1)).prodMap
    ((formSCP D 0).inclusion (by norm_num : (0 : ℝ) ≤ 1))

set_option maxHeartbeats 800000 in
/-- Gårding for `Q_s` from the symbol injectivity hypothesis. -/
theorem dg_garding (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))
    (O : SolvOps D) (s : ℝ)
    (hI : ∀ (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ (V : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) (u : FormBundle D.toSevenManifold 0 x),
      diracL D s x (dSymb D 3 x ξ (intL D D.ψ x V)) +
        diracL D s x (dSymb D 3 x ξ (scalL D x u)) = 0 →
      negStarL70 D x (dSymb D 6 x ξ (starL16 D x (flatL D x V))) = 0 → V = 0 ∧ u = 0) :
    ∃ C : ℝ, ∀ v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1,
      ‖v‖ ≤ C * (‖O.dirac s v‖ + ‖dgIncl D.toSevenManifold v‖) := by
  have hiX : Function.Injective ((gmDistV D.toSevenManifold 1).prodMap (gmDistF D.toSevenManifold 0 1)) :=
    fun u v h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [dg_pm] at h1 h2
      refine Prod.ext ?_ ?_
      · exact (vecSCP D.toSevenManifold).toDistribution_injective 1 (by ext φ; exact congrFun h1 φ)
      · exact (formSCP D.toSevenManifold 0).toDistribution_injective 1 (by ext φ; exact congrFun h2 φ)
  obtain ⟨C, hC0, hC⟩ := Elliptic.exists_norm_le_of_regularity
    ((gmDistV D.toSevenManifold 1).prodMap (gmDistF D.toSevenManifold 0 1))
    ((gmDistV D.toSevenManifold 0).prodMap (gmDistF D.toSevenManifold 0 0))
    ((gmDistF D.toSevenManifold 1 0).prodMap (gmDistF D.toSevenManifold 0 0))
    (dgQ D o s) hiX (fun z y hzy => by
      simp only [dg_pm] at hzy ⊢
      exact dg_hreg D o s hI z y hzy)
  refine ⟨C, fun v => ?_⟩
  have e1 : ((gmDistV D.toSevenManifold 1).prodMap (gmDistF D.toSevenManifold 0 1)) v =
      ((gmDistV D.toSevenManifold 0).prodMap (gmDistF D.toSevenManifold 0 0))
        (dgIncl D.toSevenManifold v) := by
    refine Prod.ext ?_ ?_
    · ext φ
      simp only [dg_pm, gmDistV_apply, dgIncl,
        (vecSCP D.toSevenManifold).toDistribution_inclusion]
    · ext φ
      simp only [dg_pm, gmDistF_apply, dgIncl,
        (formSCP D.toSevenManifold 0).toDistribution_inclusion]
  have e2 : dgQ D o s (((gmDistV D.toSevenManifold 0).prodMap (gmDistF D.toSevenManifold 0 0))
        (dgIncl D.toSevenManifold v)) =
      ((gmDistF D.toSevenManifold 1 0).prodMap (gmDistF D.toSevenManifold 0 0)) (O.dirac s v) := by
    obtain ⟨d₁, d₂⟩ := dirac_dist_eq D o O s v
    refine Prod.ext ?_ ?_
    · ext φ
      simp only [dg_pm, dgQ, dgPre, dgIncl, gmDistV_apply, gmDistF_apply,
        (vecSCP D.toSevenManifold).toDistribution_inclusion,
        (formSCP D.toSevenManifold 0).toDistribution_inclusion]
      have := congrArg (fun T => T φ) d₁
      simp only [dg_pm, dgQ, dgPre, dgIncl] at this ⊢
      simpa [localOperatorDualCLM_apply, gmDistV_apply, gmDistF_apply,
        (vecSCP D.toSevenManifold).toDistribution_inclusion,
        (formSCP D.toSevenManifold 0).toDistribution_inclusion] using this.symm
    · ext φ
      simp only [dg_pm, dgQ, dgPre, dgIncl, gmDistV_apply, gmDistF_apply,
        (vecSCP D.toSevenManifold).toDistribution_inclusion]
      have := congrArg (fun T => T φ) d₂
      simp only [dg_pm, dgQ, dgPre, dgIncl] at this ⊢
      simpa [localOperatorDualCLM_apply, gmDistV_apply, gmDistF_apply,
        (vecSCP D.toSevenManifold).toDistribution_inclusion,
        (formSCP D.toSevenManifold 0).toDistribution_inclusion] using this.symm
  have := hC v (dgIncl D.toSevenManifold v) (O.dirac s v) e1 e2
  linarith [this, mul_comm C (‖(dgIncl D.toSevenManifold v)‖ + ‖O.dirac s v‖)]

/-- `exists_c_diracGard`. -/
theorem exists_c_diracGard_main : ∃ c > 0, ∀ (D : G2Datum) (O : SolvOps D),
    (∀ x, formNorm (D.φ x) (D.T₁ x) ≤ c * |D.τ₀|) →
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ C : ℝ, ∀ v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1,
      ‖v‖ ≤ C * (‖O.dirac s v‖ + ‖dgIncl D.toSevenManifold v‖) := by
  obtain ⟨c, hc, hI⟩ := diracS_hinj
  refine ⟨c, hc, fun D O hS s hs => ?_⟩
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  exact dg_garding D o O s (fun x ξ hξ V u h1 h2 => hI D x s hs (hS x) ξ hξ V u h1 h2)

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
