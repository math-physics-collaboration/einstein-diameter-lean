import EinsteinSmallDiameter.Existence.BlowupHyps
import EinsteinSmallDiameter.Existence.PackageSpaces
import EinsteinSmallDiameter.Existence.PackageSplit1AuxM
import EinsteinSmallDiameter.Existence.PackageSplitStokes1
import EinsteinSmallDiameter.Existence.PackageSplitStokes2

/-!
# `piK4_P_formula`

`ps_piK4_P_formula`: `π_K(Pη)_a = |τ₀|⁻¹ ∫ ⟨η, ⋆Pκ_a⟩_φ dμ` for `η ∈ C¹`, `κ_a` smooth. Proof: `κ∧Pη = κ∧dη - τ₀κ∧Θ'η`,
`η∧Pκ = η∧dκ - τ₀η∧Θ'κ`; Stokes for `C¹` forms (`ps_stokes_pair`) and the symmetry of the Hessian
(`ps_hess_symm`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

theorem ps_alt_sub_smul {k : ℕ} (b b' : Alt k) (t : ℝ) : b - t • b' = b + (-t) • b' := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

theorem ps_siaI_smul (D : G2Datum) (κ' : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (c : ℝ) (x : D.M) :
    siaI D κ' (c • f) x = c * siaI D κ' f x := by
  unfold siaI
  have : atPoint (k := 4) (c • f) x = c • atPoint (k := 4) f x := by ext v; rfl
  rw [this]
  exact G2Datum.topRatio_wedge_smul _ _ _ c

theorem ps_siaI_P (D : G2Datum) (κ' ζ' : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (x : D.M) :
    siaI D κ' (D.P ζ') x = siaI D κ' (TauCeti.mextDeriv ζ') x -
      D.τ₀ * siaI D κ' (ofPt fun y => (fderiv ℝ Theta (atPoint (k := 3) D.φ y)
        (atPoint (k := 3) ζ' y) : Alt 4)) x := by
  have hP : D.P ζ' = TauCeti.mextDeriv ζ' + (-D.τ₀) • (ofPt fun y => (fderiv ℝ Theta (atPoint (k := 3) D.φ y)
      (atPoint (k := 3) ζ' y) : Alt 4) : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) := by
    funext y
    exact ps_alt_sub_smul _ _ _
  rw [hP, siaI_add, ps_siaI_smul]
  ring

theorem ps_piK4_P_formula (H : L2Hyps D α δ) (i : ℕ) (S : Spaces (D i) (H.G.atlas i) δ (H.κ i))
    (η : S.X) (a : Fin 7) :
    (D i).piK4 (H.κ i) ((D i).P (S.toForm η)) a = |(D i).τ₀|⁻¹ * ∫ z,
      inner3φ ((D i).φ z.ofWithMetric) (S.toForm η z.ofWithMetric)
        (starφ ((D i).φ z.ofWithMetric) Models.four_add_three
          (atPoint (k := 4) ((D i).P (H.κ i a)) z.ofWithMetric)) ∂Models.normVol (D i) := by
  have hκ : TauCeti.IsSmoothForm 𝓘₇ 1 (H.κ i a) := (H.kernel.smooth i a).of_le (by simp)
  have hζ : TauCeti.IsSmoothForm 𝓘₇ 1 (S.toForm η) := S.c1X η
  have hκ0 : TauCeti.IsSmoothForm 𝓘₇ 0 (TauCeti.mextDeriv (H.κ i a)) := TauCeti.isSmoothForm_mextDeriv hκ (by simp)
  have hζ0 : TauCeti.IsSmoothForm 𝓘₇ 0 (TauCeti.mextDeriv (S.toForm η)) := TauCeti.isSmoothForm_mextDeriv hζ (by simp)
  have hΘζ := gh_dTheta_smooth (D i).φ (S.toForm η) (D i).smooth hζ (D i).positive
  have hΘκ := gh_dTheta_smooth (D i).φ (H.κ i a) (D i).smooth hκ (D i).positive
  rw [G2Datum.piK4_apply]
  refine congrArg (fun t => |(D i).τ₀|⁻¹ * t) ?_
  set Θζ : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 4 := ofPt fun x => (fderiv ℝ Theta (atPoint (k := 3) (D i).φ x)
    (atPoint (k := 3) (S.toForm η) x) : Alt 4) with hΘζdef
  set Θκ : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 4 := ofPt fun x => (fderiv ℝ Theta (atPoint (k := 3) (D i).φ x)
    (atPoint (k := 3) (H.κ i a) x) : Alt 4) with hΘκdef
  have hL : ∀ z : TauCeti.WithMetric (Assembly.formMetric (D i)),
      siaI (D i) (H.κ i a) ((D i).P (S.toForm η)) z.ofWithMetric =
        siaI (D i) (H.κ i a) (TauCeti.mextDeriv (S.toForm η)) z.ofWithMetric -
          (D i).τ₀ * siaI (D i) (H.κ i a) Θζ z.ofWithMetric := fun z => ps_siaI_P _ _ _ _
  have hR : ∀ z : TauCeti.WithMetric (Assembly.formMetric (D i)),
      inner3φ ((D i).φ z.ofWithMetric) (S.toForm η z.ofWithMetric)
        (starφ ((D i).φ z.ofWithMetric) Models.four_add_three
          (atPoint (k := 4) ((D i).P (H.κ i a)) z.ofWithMetric)) =
      siaI (D i) (S.toForm η) (TauCeti.mextDeriv (H.κ i a)) z.ofWithMetric -
        (D i).τ₀ * siaI (D i) (S.toForm η) Θκ z.ofWithMetric := by
    intro z
    exact (ps2_topRatio_wedge_eq_inner3φ ((D i).φ z.ofWithMetric) (atPoint (k := 3) (S.toForm η) z.ofWithMetric)
      (atPoint (k := 4) ((D i).P (H.κ i a)) z.ofWithMetric)).symm.trans (ps_siaI_P _ _ _ _)
  have hsym : ∀ z : TauCeti.WithMetric (Assembly.formMetric (D i)),
      siaI (D i) (H.κ i a) Θζ z.ofWithMetric = siaI (D i) (S.toForm η) Θκ z.ofWithMetric := fun z =>
    ps_hess_symm ((D i).positive z.ofWithMetric) _ _
  have i1 := G2Datum.sia_piK4_integrable (D i) (H.κ i a) (hκ.of_le (by simp)) (TauCeti.mextDeriv (S.toForm η)) hζ0
  have i2 := G2Datum.sia_piK4_integrable (D i) (H.κ i a) (hκ.of_le (by simp)) Θζ (hΘζ.of_le (by simp))
  have i3 := G2Datum.sia_piK4_integrable (D i) (S.toForm η) (hζ.of_le (by simp)) (TauCeti.mextDeriv (H.κ i a)) hκ0
  have i4 := G2Datum.sia_piK4_integrable (D i) (S.toForm η) (hζ.of_le (by simp)) Θκ (hΘκ.of_le (by simp))
  have hst := SolvJetAux.ps_stokes_pair (D i) (H.κ i a) (S.toForm η) hκ hζ
  simp only [hL, hR]
  rw [integral_sub i1 (i2.const_mul _), integral_sub i3 (i4.const_mul _), integral_const_mul,
    integral_const_mul]
  have e1 : (∫ z : TauCeti.WithMetric (Assembly.formMetric (D i)), siaI (D i) (H.κ i a) Θζ z.ofWithMetric ∂Models.normVol (D i)) =
      ∫ z : TauCeti.WithMetric (Assembly.formMetric (D i)), siaI (D i) (S.toForm η) Θκ z.ofWithMetric ∂Models.normVol (D i) :=
    integral_congr_ae (Filter.Eventually.of_forall hsym)
  have e2 : (∫ z : TauCeti.WithMetric (Assembly.formMetric (D i)), siaI (D i) (H.κ i a) (TauCeti.mextDeriv (S.toForm η)) z.ofWithMetric ∂Models.normVol (D i)) =
      ∫ z : TauCeti.WithMetric (Assembly.formMetric (D i)), siaI (D i) (S.toForm η) (TauCeti.mextDeriv (H.κ i a)) z.ofWithMetric ∂Models.normVol (D i) :=
    hst
  rw [e1, e2]

end Existence
end EinsteinSmallDiameter
