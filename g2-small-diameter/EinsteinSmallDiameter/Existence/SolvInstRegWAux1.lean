import EinsteinSmallDiameter.Existence.SolvInstBackOpGFin
import EinsteinSmallDiameter.Existence.SolvInstBackOpDFin
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitReg

/-!
# Regularity lemmas `dGard` (Gårding for `𝒟`), auxiliary file 1

Closed graph argument (`Elliptic.exists_norm_le_of_regularity`), copy of `gmap_garding_main'`
with `dLocalReg` (three outputs).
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

/-- `T ↦ T ∘ Eᵗ` on `ℝ`-valued functionals of `Λᵃ`-tests, valued in functionals of `Λᵇ`-tests. -/
noncomputable def dwQ (D : G2Datum) {a b : ℕ}
    {Op : ((x : D.M) → FormBundle D.toSevenManifold a x) → ((x : D.M) → FormBundle D.toSevenManifold b x)}
    (E : ExplT 7 (FormFibre a) (FormFibre b) (V₁ := FormBundle D.toSevenManifold a)
      (V₂ := FormBundle D.toSevenManifold b) Op) :
    (BundleTest 𝓘(ℝ, CoordinateSpace 7) (FormFibre a →L[ℝ] ℝ) (fun x : D.M =>
        FormBundle D.toSevenManifold a x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) → ℝ) →L[ℝ]
      (BundleTest 𝓘(ℝ, CoordinateSpace 7) (FormFibre b →L[ℝ] ℝ) (fun x : D.M =>
        FormBundle D.toSevenManifold b x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) → ℝ) :=
  { toFun := fun T φ => T (localOperatorCLM E.P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E.mem) φ)
    map_add' := fun T T' => rfl
    map_smul' := fun c T => rfl
    cont := continuous_pi fun φ => continuous_apply _ }

theorem dwQ_apply (D : G2Datum) {a b : ℕ}
    {Op : ((x : D.M) → FormBundle D.toSevenManifold a x) → ((x : D.M) → FormBundle D.toSevenManifold b x)}
    (E : ExplT 7 (FormFibre a) (FormFibre b) (V₁ := FormBundle D.toSevenManifold a)
      (V₂ := FormBundle D.toSevenManifold b) Op)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace 7) (FormFibre a →L[ℝ] ℝ) (fun x : D.M =>
        FormBundle D.toSevenManifold a x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) →L_c[ℝ] ℝ)
    (φ) :
    dwQ D E T φ = localOperatorDualCLM E.P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E.mem) T φ := by
  rw [localOperatorDualCLM_apply]; rfl

theorem dwQ_dual (D : G2Datum) {a b : ℕ} {r : ℝ}
    {Op : ((x : D.M) → FormBundle D.toSevenManifold a x) → ((x : D.M) → FormBundle D.toSevenManifold b x)}
    (E : ExplT 7 (FormFibre a) (FormFibre b) (V₁ := FormBundle D.toSevenManifold a)
      (V₂ := FormBundle D.toSevenManifold b) Op)
    (z : HF D.toSevenManifold a r) (y : HF D.toSevenManifold b r)
    (h : dwQ D E (gmDistF D.toSevenManifold a r z) = gmDistF D.toSevenManifold b r y) :
    localOperatorDualCLM E.P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E.mem)
      ((formSCP D.toSevenManifold a).toDistribution r z) =
      (formSCP D.toSevenManifold b).toDistribution r y := by
  ext φ
  rw [← dwQ_apply]
  exact congrFun h φ

theorem dwQ_incl (D : G2Datum) {a b : ℕ}
    {Op : ((x : D.M) → FormBundle D.toSevenManifold a x) → ((x : D.M) → FormBundle D.toSevenManifold b x)}
    (E : ExplT 7 (FormFibre a) (FormFibre b) (V₁ := FormBundle D.toSevenManifold a)
      (V₂ := FormBundle D.toSevenManifold b) Op)
    (L : HF D.toSevenManifold a 1 →L[ℝ] HF D.toSevenManifold b 0)
    (hL : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ a, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      L (smH D.toSevenManifold a 1 w) = smH D.toSevenManifold b 0 (fun x => Op (fun y => w y) x))
    (W : HF D.toSevenManifold a 1) :
    dwQ D E (gmDistF D.toSevenManifold a 0
      ((formSCP D.toSevenManifold a).inclusion (by norm_num : (0 : ℝ) ≤ 1) W)) =
      gmDistF D.toSevenManifold b 0 (L W) := by
  ext φ
  have hd := explT_dist_eq D E L hL W
  change (gmDistF D.toSevenManifold a 0 ((formSCP D.toSevenManifold a).inclusion
    (by norm_num : (0 : ℝ) ≤ 1) W)) (localOperatorCLM E.P
    (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E.mem) φ) =
    gmDistF D.toSevenManifold b 0 (L W) φ
  rw [gmDistF_apply, (formSCP D.toSevenManifold a).toDistribution_inclusion, gmDistF_apply, hd,
    localOperatorDualCLM_apply]

theorem dwTriple_norm {A B C : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedAddCommGroup C] (a : A) (b : B) (c : C) : ‖((a, b, c) : A × B × C)‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  simp only
  have := norm_nonneg a; have := norm_nonneg b; have := norm_nonneg c
  refine max_le (by linarith) (max_le (by linarith) (by linarith))

/-- `ℝ`-valued functionals of `Λᵇ`-tests. -/
abbrev DistFT (D : G2Datum) (b : ℕ) : Type :=
  BundleTest 𝓘(ℝ, CoordinateSpace 7) (FormFibre b →L[ℝ] ℝ) (fun x : D.M =>
    FormBundle D.toSevenManifold b x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) → ℝ

/-- The product of the three distribution maps `H⁰ → functionals`. -/
noncomputable def dwY (D : G2Datum) : (HF D.toSevenManifold 4 0 × HF D.toSevenManifold 5 0 ×
    HF D.toSevenManifold 1 0) →L[ℝ] (DistFT D 4 × DistFT D 5 × DistFT D 1) :=
  (gmDistF D.toSevenManifold 4 0).prodMap ((gmDistF D.toSevenManifold 5 0).prodMap
    (gmDistF D.toSevenManifold 1 0))

/-- The three test-side duals `T ↦ (T ∘ Pᵗ, T ∘ (dP)ᵗ, T ∘ (𝔤*)ᵗ)`. -/
noncomputable def dwQ3 (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) :
    DistFT D 3 →L[ℝ] (DistFT D 4 × DistFT D 5 × DistFT D 1) :=
  (dwQ D (explT_P D o)).prod ((dwQ D (explT_dP D o)).prod (dwQ D (explT_gauge D o)))

set_option maxHeartbeats 800000 in
theorem dw_hreg (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))
    (z : HF D.toSevenManifold 3 0)
    (y₁ : HF D.toSevenManifold 4 0) (y₂ : HF D.toSevenManifold 5 0) (y₃ : HF D.toSevenManifold 1 0)
    (hzy : dwQ3 D o (gmDistF D.toSevenManifold 3 0 z) = dwY D (y₁, y₂, y₃)) :
    ∃ x : HF D.toSevenManifold 3 1,
      gmDistF D.toSevenManifold 3 1 x = gmDistF D.toSevenManifold 3 0 z := by
  have h1 : dwQ D (explT_P D o) (gmDistF D.toSevenManifold 3 0 z) =
      gmDistF D.toSevenManifold 4 0 y₁ := congrArg Prod.fst hzy
  have h2 : dwQ D (explT_dP D o) (gmDistF D.toSevenManifold 3 0 z) =
      gmDistF D.toSevenManifold 5 0 y₂ := congrArg (fun p => p.2.1) hzy
  have h3 : dwQ D (explT_gauge D o) (gmDistF D.toSevenManifold 3 0 z) =
      gmDistF D.toSevenManifold 1 0 y₃ := congrArg (fun p => p.2.2) hzy
  have g₁ := (formSCP D.toSevenManifold 4).memSobolev_toDistribution 0 y₁
  have g₂ := (formSCP D.toSevenManifold 5).memSobolev_toDistribution 0 y₂
  have g₃ := (formSCP D.toSevenManifold 1).memSobolev_toDistribution 0 y₃
  rw [← dwQ_dual D (explT_P D o) z y₁ h1] at g₁
  rw [← dwQ_dual D (explT_dP D o) z y₂ h2] at g₂
  rw [← dwQ_dual D (explT_gauge D o) z y₃ h3] at g₃
  have hm : (formSCP D.toSevenManifold 3).MemSobolev 1
      ((formSCP D.toSevenManifold 3).toDistribution 0 z) := by
    rw [show (1 : ℝ) = 0 + 1 by norm_num, SquareChartPartition.memSobolev_iff_forall_isLocallySobolevAt]
    intro x
    exact dLocalReg D o (d_hinj D)
      (((formSCP D.toSevenManifold 4).memSobolev_iff_forall_isLocallySobolevAt.1 g₁) x)
      (((formSCP D.toSevenManifold 5).memSobolev_iff_forall_isLocallySobolevAt.1 g₂) x)
      (((formSCP D.toSevenManifold 1).memSobolev_iff_forall_isLocallySobolevAt.1 g₃) x)
  refine ⟨(formSCP D.toSevenManifold 3).ofMemSobolev 1 hm, ?_⟩
  ext φ
  rw [gmDistF_apply, gmDistF_apply, (formSCP D.toSevenManifold 3).toDistribution_ofMemSobolev]

set_option maxHeartbeats 800000 in
theorem dw_e2 (D : G2Datum) (O : SolvOps D) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))
    (η : HF D.toSevenManifold 3 1) :
    dwQ3 D o (gmDistF D.toSevenManifold 3 0
      ((formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1) η)) =
      dwY D (O.P η, O.dP η, O.gauge η) := by
  refine Prod.ext (dwQ_incl D (explT_P D o) O.P (fun w hw => O.P_sm w hw) η) (Prod.ext ?_ ?_)
  · exact dwQ_incl D (explT_dP D o) O.dP (fun w hw => O.dP_sm w hw) η
  · exact dwQ_incl D (explT_gauge D o) O.gauge (fun w hw => O.gauge_sm w hw) η

set_option maxHeartbeats 800000 in
theorem dgard_main (D : G2Datum) (O : SolvOps D)
    (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) :
    ∃ C : ℝ, ∀ η : HF D.toSevenManifold 3 1, ‖η‖ ≤ C * (‖O.P η‖ + ‖O.dP η‖ + ‖O.gauge η‖ +
      ‖(formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num) η‖) := by
  have hiX : Function.Injective (gmDistF D.toSevenManifold 3 1) := fun u v h =>
    (formSCP D.toSevenManifold 3).toDistribution_injective 1 (by
      ext φ
      exact congrFun h φ)
  obtain ⟨C, hC0, hC⟩ := Elliptic.exists_norm_le_of_regularity (gmDistF D.toSevenManifold 3 1)
    (gmDistF D.toSevenManifold 3 0) (dwY D) (dwQ3 D o) hiX
    (fun z y hzy => dw_hreg D o z y.1 y.2.1 y.2.2 hzy)
  refine ⟨C, fun η => ?_⟩
  have e1 : gmDistF D.toSevenManifold 3 1 η = gmDistF D.toSevenManifold 3 0
      ((formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1) η) := by
    ext φ
    rw [gmDistF_apply, gmDistF_apply, (formSCP D.toSevenManifold 3).toDistribution_inclusion]
  have h := hC η ((formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1) η)
    (O.P η, O.dP η, O.gauge η) e1 (dw_e2 D O o η)
  have hy := dwTriple_norm (O.P η) (O.dP η) (O.gauge η)
  have h4 : C * (‖(formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1) η‖ +
      ‖((O.P η, O.dP η, O.gauge η) : HF D.toSevenManifold 4 0 × HF D.toSevenManifold 5 0 ×
        HF D.toSevenManifold 1 0)‖) ≤ C * (‖O.P η‖ + ‖O.dP η‖ + ‖O.gauge η‖ +
      ‖(formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num) η‖) :=
    mul_le_mul_of_nonneg_left (by linarith) hC0
  exact h.trans h4

theorem dgard_main_exists (D : G2Datum) (O : SolvOps D) :
    ∃ C : ℝ, ∀ η : HF D.toSevenManifold 3 1, ‖η‖ ≤ C * (‖O.P η‖ + ‖O.dP η‖ + ‖O.gauge η‖ +
      ‖(formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num) η‖) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  exact dgard_main D O o

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
