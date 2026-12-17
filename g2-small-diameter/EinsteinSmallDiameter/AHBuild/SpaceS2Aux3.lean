import EinsteinSmallDiameter.AHBuild.SpaceS2Aux1
import EinsteinSmallDiameter.AHBuild.SpaceS2Aux2
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Lemma S2, part 3: completeness of `AHY`

`rhoY = rhoE4 ∘ toE4` is a smooth function on `AHY` with `‖dρ‖ ≤ C` (part 2) and `ρ → ∞` along the
cocompact filter (properness of `r`); by part 1 the Riemannian metric space `AHY` is proper, hence complete.

The statement `completeSpace_AHY` takes the E4-level facts on the parametrization and the properness of `r`
as hypotheses (they are lemmas of `Fields.lean`, which comes after `Space.lean` in the import chain).
-/

open scoped ContDiff Manifold Topology NNReal
open Filter Bundle EinsteinSmallDiameter.Construction EinsteinSmallDiameter.AHClassical
  EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHBuild.SpaceS2Aux2

namespace EinsteinSmallDiameter.AHBuild.SpaceS2Aux3

/-- `ρ` on `AHY`. -/
noncomputable def rhoY (y : AHY) : ℝ := rhoE4 (toE4 y)

theorem toE4_mem (y : AHY) : toE4 y ∈ Yset := (show ↥Yset from y).2

theorem rhoY_contMDiffAt (y : AHY) : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) ∞ rhoY y := by
  have h1 : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) ∞ rhoE4 (toE4 y) :=
    (rhoE4_contDiffAt (toE4_mem y)).contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ (Subtype.val : ↥Yset → E4) (show ↥Yset from y) :=
    contMDiff_subtypeVal.contMDiffAt
  exact h1.comp (show ↥Yset from y) h2

/-- The differential of `ρ ∘ val` on the open set `Yset` is the differential of `ρ` on `E4`. -/
theorem mfderiv_rho_val (x : ↥Yset) (v : TangentSpace 𝓘(ℝ, E4) x) :
    mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) (rhoE4 ∘ (Subtype.val : ↥Yset → E4)) x v = fderiv ℝ rhoE4 x.1 v := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) rhoE4 x.1 :=
    ((rhoE4_contDiffAt x.2).differentiableAt (by simp)).mdifferentiableAt
  have h2 : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) (Subtype.val : ↥Yset → E4) x :=
    (contMDiff_subtypeVal (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero
  rw [mfderiv_comp x h1 h2, TauCeti.Manifold.mfderiv_subtype_val (I := 𝓘(ℝ, E4)) x,
    mfderiv_eq_fderiv]
  rfl

theorem mfderiv_rhoY (y : AHY) (v : TangentSpace 𝓘(ℝ, E4) y) :
    (show ℝ from mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) rhoY y v) = fderiv ℝ rhoE4 (toE4 y) v :=
  mfderiv_rho_val y v

/-- The Riemannian norm of `v ∈ T_y AHY` squared is `gField y v v`. -/
theorem norm_sq_eq (y : AHY) (v : TangentSpace 𝓘(ℝ, E4) y) : ‖v‖ ^ 2 = gField (toE4 y) v v := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_bilY]
  rfl

/-- **Lemma S2 (from the E4-level facts).** With the Riemannian metric space structure on `AHY`, `AHY` is
complete. Hypotheses: `param` covers `{r > π}`, is differentiable with surjective differential on
`{|z|² > π}`, pulls `gField` back to `gT` (lemmas P4, P1, P2, P8 on `E4`), and `r` is proper (lemma F9). -/
theorem completeSpace_AHY [PreconnectedSpace AHY]
    (hsurj : ∀ y ∈ Yset, Real.pi < rE4 y → ∃ z, Real.pi < sqNorm z ∧ paramE4 z = y)
    (hdiff : ∀ z, Real.pi < sqNorm z → DifferentiableAt ℝ paramE4 z)
    (hD : ∀ z, Real.pi < sqNorm z → Function.Surjective (fderiv ℝ paramE4 z))
    (hmet : ∀ z, Real.pi < sqNorm z → ∀ w,
      gField (paramE4 z) (fderiv ℝ paramE4 z w) (fderiv ℝ paramE4 z w) = gT z w w)
    (hprop : Tendsto (fun y : AHY => rE4 (toE4 y)) (cocompact AHY) atTop) :
    @CompleteSpace AHY (TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, E4) AHY).toUniformSpace := by
  letI : MetricSpace AHY := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, E4) AHY
  obtain ⟨K, hK0, hK⟩ := rhoE4_fderiv_sq_le hsurj hdiff hD hmet
  let C : ℝ≥0 := ⟨Real.sqrt K + 1, by positivity⟩
  have hC0 : C ≠ 0 := by
    intro h
    have h' := congrArg NNReal.toReal h
    change Real.sqrt K + 1 = 0 at h'
    linarith [Real.sqrt_nonneg K]
  have hbound : ∀ (y : AHY) (v : TangentSpace 𝓘(ℝ, E4) y),
      |(show ℝ from mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) rhoY y v)| ≤ C * ‖v‖ := by
    intro y v
    rw [mfderiv_rhoY]
    have h1 : (fderiv ℝ rhoE4 (toE4 y) v) ^ 2 ≤ K * ‖v‖ ^ 2 := by
      rw [norm_sq_eq]; exact hK _ (toE4_mem y) v
    have h2 : |fderiv ℝ rhoE4 (toE4 y) v| ≤ Real.sqrt K * ‖v‖ := by
      have := Real.abs_le_sqrt h1
      rwa [Real.sqrt_mul hK0, Real.sqrt_sq (norm_nonneg _)] at this
    have h3 : Real.sqrt K * ‖v‖ ≤ (C : ℝ) * ‖v‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      change Real.sqrt K ≤ Real.sqrt K + 1; linarith
    exact h2.trans h3
  have hp : Tendsto rhoY (cocompact AHY) atTop := hcut_tendsto.comp hprop
  have : ProperSpace AHY := SpaceS2Aux1.properSpace_of_abs_mfderiv_le (I := 𝓘(ℝ, E4))
    (fun y => (rhoY_contMDiffAt y).of_le (by simp)) hC0 hbound hp
  infer_instance

end EinsteinSmallDiameter.AHBuild.SpaceS2Aux3
