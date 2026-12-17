import EinsteinSmallDiameter.Existence.SolvInstL2TransposeAux6
import EinsteinSmallDiameter.Existence.SolvInstL2Forms
import EinsteinSmallDiameter.Existence.SolvInstBackOpJ
import EinsteinSmallDiameter.Existence.SolvInstBackOpGFin
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitReg

/-!
# `dRegW`, auxiliary file 2: every test is `ψ_χ` for a smooth form `χ`

`test_rep`: for every test `ψ` of `Λᵏ` there is a smooth `k`-form `χ` with
`⟪u, [χ]⟫_{L²_φ} = (toDistribution u) ψ` for all `u ∈ H⁰(Λᵏ)` (the explicit-test, onto version of
`l2_transpose`).
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM RealInnerProductSpace
open Bundle TauCeti TauCeti.BundleTest MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace RegWA

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open L2TAux SolvOpsAux

variable (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

set_option maxRecDepth 200000 in
theorem c_ne_zero : ∃ c : ℝ, c ≠ 0 ∧ ∀ g : D.M → ℝ, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ g →
    TauCeti.integralDensity (fun x => SolvOpsAux.nuC o x ((c * g x) • volG D o x)) = D.intU g := by
  obtain ⟨c, hc⟩ := density_volG D o
  refine ⟨c, ?_, hc⟩
  rintro rfl
  have h := hc (fun _ => 1) contMDiff_const
  have h1 : D.intU (fun _ => (1 : ℝ)) = 1 := by
    haveI := normVol_isProbability D
    unfold G2Datum.intU
    simp
  rw [h1] at h
  have h0 : (fun x : D.M => SolvOpsAux.nuC o x ((0 * (fun _ : D.M => (1 : ℝ)) x) • volG D o x)) = 0 := by
    funext x
    simp only [zero_mul, zero_smul]
    exact map_zero _
  rw [h0, TauCeti.integralDensity_zero] at h
  exact zero_ne_one h

variable (c : ℝ)

/-- The linear map `om ↦ c ⟨om, u⟩_{g_φ} ν(vol_{g_φ})` on the fibre at `x`. -/
noncomputable def psiLinAt {k : ℕ} (x : D.M) (u : FormBundle D.toSevenManifold k x) :
    FormBundle D.toSevenManifold k x →ₗ[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x where
  toFun om := (c * innerKφ (D.φ x) om u) • SolvOpsAux.nuC o x (volG D o x)
  map_add' om om' := by
    have h : innerKφ (D.φ x) (om + om') u = innerKφ (D.φ x) om u + innerKφ (D.φ x) om' u :=
      L2FormsAux.innerKφ_add_left _ _ _ _
    rw [h, mul_add, add_smul]
  map_smul' r om := by
    have h : innerKφ (D.φ x) (r • om) u = r * innerKφ (D.φ x) om u :=
      L2FormsAux.innerKφ_smul_left _ _ _ _
    rw [h]
    simp only [RingHom.id_apply, smul_smul]
    congr 1; ring

theorem psiLinAt_add {k : ℕ} (x : D.M) (u u' : FormBundle D.toSevenManifold k x) :
    psiLinAt D o c x (u + u') = psiLinAt D o c x u + psiLinAt D o c x u' := by
  refine LinearMap.ext fun om => ?_
  show (c * innerKφ (D.φ x) om (u + u')) • SolvOpsAux.nuC o x (volG D o x) =
    (c * innerKφ (D.φ x) om u) • SolvOpsAux.nuC o x (volG D o x) +
    (c * innerKφ (D.φ x) om u') • SolvOpsAux.nuC o x (volG D o x)
  have h : innerKφ (D.φ x) om (u + u') = innerKφ (D.φ x) om u + innerKφ (D.φ x) om u' :=
    L2FormsAux.innerKφ_add_right _ _ _ _
  rw [h, mul_add, add_smul]

theorem psiLinAt_smul {k : ℕ} (x : D.M) (r : ℝ) (u : FormBundle D.toSevenManifold k x) :
    psiLinAt D o c x (r • u) = r • psiLinAt D o c x u := by
  refine LinearMap.ext fun om => ?_
  show (c * innerKφ (D.φ x) om (r • u)) • SolvOpsAux.nuC o x (volG D o x) =
    r • ((c * innerKφ (D.φ x) om u) • SolvOpsAux.nuC o x (volG D o x))
  have h : innerKφ (D.φ x) om (r • u) = r * innerKφ (D.φ x) om u :=
    L2FormsAux.innerKφ_smul_right _ _ _ _
  rw [h, smul_smul]
  congr 1; ring

/-- `u ↦ ψ_u` as a bundle map `Λᵏ → (Λᵏ)* ⊗ |Λ|`. -/
noncomputable def psiL {k : ℕ} (x : D.M) :
    FormBundle D.toSevenManifold k x →L[ℝ] TestBundle D.toSevenManifold k x :=
  LinearMap.toContinuousLinearMap (E := FormBundle D.toSevenManifold k x)
    { toFun := fun u => LinearMap.toContinuousLinearMap (E := FormBundle D.toSevenManifold k x)
        (psiLinAt D o c x u)
      map_add' := fun u u' => by
        rw [psiLinAt_add, map_add]
      map_smul' := fun r u => by
        rw [psiLinAt_smul, map_smul]
        rfl }

theorem psiL_apply {k : ℕ} (x : D.M) (u : FormBundle D.toSevenManifold k x)
    (om : FormBundle D.toSevenManifold k x) :
    psiL D o c x u om = (c * innerKφ (D.φ x) om u) • SolvOpsAux.nuC o x (volG D o x) := rfl

theorem psiL_eq_psiSec {k : ℕ} (w' : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (x : D.M) :
    psiL D o c x (w' x) = psiSec D o w' c x := by
  refine ContinuousLinearMap.ext fun om => ?_
  exact (psiSec_apply D o w' c x om).symm

theorem psiL_smooth (k : ℕ) :
    SmoothHom (V₁ := FormBundle D.toSevenManifold k) (V₂ := TestBundle D.toSevenManifold k) 7
      (FormFibre k) (FormFibre k →L[ℝ] ℝ) (psiL D o c) := by
  refine smoothHom_of_forall _ fun u hu => ?_
  have hu' : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ k from fun x => u x) :=
    (mem_SmF_iff (D := D.toSevenManifold) (fun x => u x)).1 hu
  have := psiSec_smooth D o (fun x => u x) hu' c
  exact this

theorem nuC_volG_ne' (x : D.M) : SolvOpsAux.nuC o x (volG D o x) ≠ 0 := by
  intro h
  have h0 : volG D o x = 0 := (nuC_bij o x).1 (h.trans (map_zero _).symm)
  letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) :=
    ⟨(Assembly.formMetric D).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘₇ ∞ E7 (fun x : D.M => TangentSpace 𝓘₇ x) :=
    inferInstanceAs (letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) :=
      ⟨(Assembly.formMetric D).toRiemannianMetric⟩
      IsContMDiffRiemannianBundle 𝓘₇ ∞ E7 (fun x : D.M => TangentSpace 𝓘₇ x))
  letI : IsContinuousRiemannianBundle E7 (fun x : D.M => TangentSpace 𝓘₇ x) :=
    Bundle.instIsContinuousRiemannianBundle (Assembly.formMetric D).toContinuousRiemannianMetric
  exact (TauCeti.riemannianVolumeForm_apply_ne_zero _ _ : volG D o x ≠ 0) h0

theorem psiL_bijective (hc : c ≠ 0) {k : ℕ} (x : D.M) : Function.Bijective (psiL D o c (k := k) x) := by
  have hinj : Function.Injective (psiL D o c (k := k) x) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hne
    have h1 := congrArg (fun t : TestBundle D.toSevenManifold k x => t u) hu
    have h2 : (c * innerKφ (D.φ x) u u) • SolvOpsAux.nuC o x (volG D o x) = 0 := by
      simpa [psiL_apply] using h1
    rcases smul_eq_zero.1 h2 with h | h
    · exact (mul_ne_zero hc (ne_of_gt (L2FormsAux.innerKφ_pos (D.positive x) hne))) h
    · exact nuC_volG_ne' D o x h
  refine ⟨hinj, ?_⟩
  haveI := finite_test o x k
  exact surj_aux (V := FormBundle D.toSevenManifold k x) (W := TestBundle D.toSevenManifold k x)
    (psiL D o c x).toLinearMap hinj (finrank_test o x k).symm

theorem psiL_inv (hc : c ≠ 0) (k : ℕ) :
    ∃ B : (x : D.M) → TestBundle D.toSevenManifold k x →L[ℝ] FormBundle D.toSevenManifold k x,
      SmoothHom (V₁ := TestBundle D.toSevenManifold k) (V₂ := FormBundle D.toSevenManifold k) 7
        (FormFibre k →L[ℝ] ℝ) (FormFibre k) B ∧ ∀ x v, psiL D o c x (B x v) = v :=
  smoothHom_inverse (psiL_smooth D o c k) (fun x => psiL_bijective D o c hc x)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
theorem test_integral (c : ℝ)
    (hc : ∀ g : D.M → ℝ, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ g →
      TauCeti.integralDensity (fun x => SolvOpsAux.nuC o x ((c * g x) • volG D o x)) = D.intU g)
    (k : ℕ) (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hχ : TauCeti.IsSmoothForm 𝓘₇ ∞ χ)
    (ψ : BundleTest 𝓘(ℝ, CoordinateSpace 7) (FormFibre k →L[ℝ] ℝ) (TestBundle D.toSevenManifold k))
    (hpt : ∀ x, ψ x = psiSec D o χ c x) :
    ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      TauCeti.integralDensity (fun x => ψ x (w x : FormBundle D.toSevenManifold k x)) =
        ∫ z, pairK D w χ z ∂Models.normVol D := by
  intro w hw
  have hf := contMDiff_innerKφ_forms D w χ hw hχ
  have h1 : (fun x => ψ x (w x : FormBundle D.toSevenManifold k x)) =
      fun x => SolvOpsAux.nuC o x ((c * innerKφ (D.φ x) (w x) (χ x)) • volG D o x) := by
    funext x
    rw [hpt x]
    exact (psiSec_apply D o χ c x (w x)).trans (map_smul _ _ _).symm
  rw [h1]
  exact hc _ hf

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Every test is `ψ_χ`.** For a test `ψ` of `Λᵏ` there is a smooth `k`-form `χ` such that
`⟪[u], [χ]⟫_{L²_φ} = (toDistribution u) ψ` for all `u ∈ H⁰`. -/
theorem test_rep (k : ℕ)
    (ψ : BundleTest 𝓘(ℝ, CoordinateSpace 7) (FormFibre k →L[ℝ] ℝ) (TestBundle D.toSevenManifold k)) :
    ∃ χ : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ χ ∧
      ∀ u : HF D.toSevenManifold k 0,
        ⟪toL2 D k u, smL D k χ⟫ = (formSCP D.toSevenManifold k).toDistribution 0 u ψ := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨c, hc0, hc⟩ := c_ne_zero D o
  obtain ⟨B, hBs, hB⟩ := psiL_inv D o c hc0 k
  have hψs : (fun x => ψ x : (x : D.M) → TestBundle D.toSevenManifold k x) ∈
      SolvOpsAux.SmoothSec 7 (FormFibre k →L[ℝ] ℝ) (TestBundle D.toSevenManifold k) :=
    BundleTest.contMDiff ψ
  have hχs := hBs.apply_mem hψs
  have hχ : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ k from fun x => B x (ψ x)) :=
    (mem_SmF_iff (D := D.toSevenManifold) (fun x => B x (ψ x))).1 hχs
  refine ⟨fun x => B x (ψ x), hχ, fun u => ?_⟩
  have hpt : ∀ x, ψ x = psiSec D o (fun x => B x (ψ x)) c x := fun x =>
    (hB x (ψ x)).symm.trans (psiL_eq_psiSec D o c (fun x => B x (ψ x)) x)
  have hid := test_integral D o c hc k (fun x => B x (ψ x)) hχ ψ hpt
  have hd : Dense ((smH D.toSevenManifold k 0) '' {w | TauCeti.IsSmoothForm 𝓘₇ ∞ w}) :=
    fun u => smH_dense D.toSevenManifold k 0 u
  have hc1 : Continuous fun u : HF D.toSevenManifold k 0 =>
      ⟪toL2 D k u, smL D k (fun x => B x (ψ x))⟫ :=
    (toL2 D k).continuous.inner continuous_const
  have hc2 : Continuous fun u : HF D.toSevenManifold k 0 =>
      (formSCP D.toSevenManifold k).toDistribution 0 u ψ :=
    (formSCP D.toSevenManifold k).continuous_toDistribution_apply 0 ψ
  refine congrFun (Continuous.ext_on hd hc1 hc2 ?_) u
  rintro _ ⟨w, hw, rfl⟩
  change ⟪toL2 D k (smH D.toSevenManifold k 0 w), toL2 D k (smH D.toSevenManifold k 0 (fun x => B x (ψ x)))⟫ = _
  rw [(l2d D k).smooth w _ hw hχ, ← hid w hw]
  have hm := memSobolev_ofSection D.toSevenManifold w hw 0
  have hloc := SolvOpsAux.smF_locInt (D := D.toSevenManifold) (k := k) _
    ((SolvOpsAux.mem_SmF_iff w).2 hw)
  unfold smH
  beta_reduce
  rw [dif_pos hm, (formSCP D.toSevenManifold k).toDistribution_ofMemSobolev 0 hm]
  exact (BundleDistribution.ofSection_apply hloc ψ).symm

end RegWA
end Existence
end EinsteinSmallDiameter
