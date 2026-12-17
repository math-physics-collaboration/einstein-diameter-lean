import EinsteinSmallDiameter.Existence.SolvInstGGRegAux1

/-!
# `gg_reg`, auxiliary file 2: `L²`-transposition with an explicit test, and the pointwise algebra

* `ggr_l2T`: for a smooth form `w'` and ANY bundle test `ψ` with `ψ x = ψ_{w'(x)}` (values of `psiSec`),
  `⟪u, [w']⟫_{L²_φ} = (toDistribution u) ψ` for every `u ∈ H⁰`.  (`l2_transpose` of `SolvInstL2Forms` with the
  test made explicit.)
* `ggr_back_alg1`: the one-term version of `back_alg`.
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

set_option maxRecDepth 200000 in
/-- `L²`-transposition with an explicit test. -/
theorem ggr_l2T (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (c : ℝ)
    (hc : ∀ g : D.M → ℝ, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ g →
      TauCeti.integralDensity (fun x => SolvOpsAux.nuC o x ((c * g x) • volG D o x)) = D.intU g)
    {k : ℕ} (w' : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hw' : TauCeti.IsSmoothForm 𝓘₇ ∞ w')
    (ψ : BundleTest 𝓘(ℝ, CoordinateSpace 7) (FormFibre k →L[ℝ] ℝ) (TestBundle D.toSevenManifold k))
    (hψ : ∀ x, ψ x = psiSec D o w' c x) (u : HF D.toSevenManifold k 0) :
    ⟪toL2 D k u, smL D k w'⟫ = (formSCP D.toSevenManifold k).toDistribution 0 u ψ := by
  have hint : ∀ v : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ v →
      TauCeti.integralDensity (fun x => ψ x (v x : FormBundle D.toSevenManifold k x)) =
        ∫ z, pairK D v w' z ∂Models.normVol D := by
    intro v hv
    have hf := contMDiff_innerKφ_forms D v w' hv hw'
    have h1 : (fun x => ψ x (v x : FormBundle D.toSevenManifold k x)) =
        fun x => SolvOpsAux.nuC o x ((c * innerKφ (D.φ x) (v x) (w' x)) • volG D o x) := by
      funext x
      rw [hψ x]
      exact (psiSec_apply D o w' c x (v x)).trans (map_smul _ _ _).symm
    rw [h1]
    exact hc _ hf
  have hd : Dense ((smH D.toSevenManifold k 0) '' {w | TauCeti.IsSmoothForm 𝓘₇ ∞ w}) :=
    fun u => smH_dense D.toSevenManifold k 0 u
  have hc1 : Continuous fun u : HF D.toSevenManifold k 0 =>
      ⟪toL2 D k u, smL D k w'⟫ := (toL2 D k).continuous.inner continuous_const
  have hc2 : Continuous fun u : HF D.toSevenManifold k 0 =>
      (formSCP D.toSevenManifold k).toDistribution 0 u ψ :=
    (formSCP D.toSevenManifold k).continuous_toDistribution_apply 0 ψ
  refine congrFun (Continuous.ext_on hd hc1 hc2 ?_) u
  rintro _ ⟨w, hw, rfl⟩
  change ⟪toL2 D k (smH D.toSevenManifold k 0 w), toL2 D k (smH D.toSevenManifold k 0 w')⟫ = _
  rw [(l2d D k).smooth w w' hw hw', ← hint w hw]
  have hm := memSobolev_ofSection D.toSevenManifold w hw 0
  have hloc := SolvOpsAux.smF_locInt (D := D.toSevenManifold) (k := k) _
    ((SolvOpsAux.mem_SmF_iff w).2 hw)
  unfold smH
  beta_reduce
  rw [dif_pos hm, (formSCP D.toSevenManifold k).toDistribution_ofMemSobolev 0 hm]
  exact (BundleDistribution.ofSection_apply hloc ψ).symm

/-- One-term version of `back_alg`: `χ ↦ (J₁ (A (Ji χ))) ∘ A` on `U →L R` is bijective when `A` is
injective and `J₁` is positive with values in the line `ℝρ`. -/
theorem ggr_back_alg1 {U X R : Type*}
    [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [IsTopologicalAddGroup U] [ContinuousSMul ℝ U]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [AddCommGroup R] [Module ℝ R] [TopologicalSpace R] [IsTopologicalAddGroup R] [ContinuousSMul ℝ R]
    [FiniteDimensional ℝ (U →L[ℝ] R)]
    (A : U →L[ℝ] X) (J₁ : X →L[ℝ] (X →L[ℝ] R))
    (J : U →L[ℝ] (U →L[ℝ] R)) (Ji : (U →L[ℝ] R) →L[ℝ] U) (hJi : ∀ χ, J (Ji χ) = χ)
    (ρ : R) (hρ : ρ ≠ 0)
    (h₁ : ∀ a, ∃ n : ℝ, 0 ≤ n ∧ (n = 0 → a = 0) ∧ J₁ a a = n • ρ)
    (hinj : ∀ u, A u = 0 → u = 0)
    (Φ : (U →L[ℝ] R) →ₗ[ℝ] (U →L[ℝ] R))
    (hΦ : ∀ χ, Φ χ = (J₁ (A (Ji χ))).comp A) :
    Function.Bijective Φ := by
  have hinj' : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro χ hχ
    set u := Ji χ with hu
    have h0 := congrArg (fun T : U →L[ℝ] R => T u) (hΦ χ ▸ hχ)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply] at h0
    obtain ⟨n₁, hn₁, hz₁, e₁⟩ := h₁ (A u)
    rw [e₁] at h0
    have hs : n₁ = 0 := by
      rcases smul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h hρ
    have hu0 : u = 0 := hinj u (hz₁ hs)
    rw [← hJi χ, ← hu, hu0, map_zero]
  exact ⟨hinj', LinearMap.injective_iff_surjective.1 hinj'⟩

end GGR
end Existence
end EinsteinSmallDiameter
