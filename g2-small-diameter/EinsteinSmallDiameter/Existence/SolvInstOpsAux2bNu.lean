import TauCeti.Geometry.Manifold.Density.Integral
import TauCeti.Geometry.Manifold.VectorBundle.Density
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth

open Bundle Set Filter TauCeti
open scoped Manifold ContDiff Topology

/-!
# Densities of top forms: smoothness, bijectivity, integral (generic part of `exists_nu`)

Helpers of `SolvInstOpsAux2.lean` (lemma `exists_nu`): for an oriented manifold, the map
`γ ↦ γ.toDensity o` from top forms to densities is a fibrewise linear isomorphism
(`nuG`), maps smooth top forms to smooth density sections (`nuG_smooth`), and the density
degree is `finrank ℝ E` (the cast to a model degree `m` is done in `nuH`).
-/

namespace EinsteinSmallDiameter.Existence.SolvOpsAux

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem nuG_smooth (o : Manifold.Orientation I M (Fin (Module.finrank ℝ E)))
    {u : RoughForm I M ℝ (Module.finrank ℝ E)} (hu : IsSmoothForm I ∞ u) :
    ContMDiff I (I.prod 𝓘(ℝ)) ∞ (fun x => TotalSpace.mk' ℝ
      (E := fun x : M => Density (TangentSpace I x) (Module.finrank ℝ E)) x (u.toDensity o x)) := by
  rw [TauCeti.Density.contMDiff_section_iff]
  intro x₀
  set e := trivializationAt E (TangentSpace I) x₀ with he
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hev := o.toVectorBundleOrientation.eventually_mapOrientation_eq' x₀
  have hsm := (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1 hu) x₀
    (fun i => Module.finBasis ℝ E i)
  have hcard : Nat.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ E := by simp
  set β := Module.finBasis ℝ E with hβ
  have hfun : ∀ x (hxb : x ∈ e.baseSet), (fun i => e.symm x (β i)) =
      ⇑(β.map (e.linearEquivAt ℝ x hxb).symm) := by
    intro x hxb; ext i; simp
  have hfun' : ∀ x (hxb : x ∈ e.baseSet), (e.symmL ℝ x ∘ fun i => β i) = fun i => e.symm x (β i) := by
    intro x hxb; ext i; exact e.symmL_apply hxb _
  rcases Orientation.eq_or_eq_neg (e.mapOrientation (Fin (Module.finrank ℝ E)) hx₀
      (o.orientationAt x₀)) β.orientation hcard with hpos | hneg
  · refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [hev, e.open_baseSet.mem_nhds hx₀] with x hx hxb
    have hb : (β.map (e.linearEquivAt ℝ x hxb).symm).orientation = o.orientationAt x :=
      ((Trivialization.mapOrientation_eq_orientation_iff e hxb β _).1
        ((hx hxb).trans hpos)).symm
    show u.toDensity o x (fun i => e.symm x (β i)) = _
    rw [hfun x hxb]
    exact (RoughForm.toDensity_apply_of_orientation_eq u (o := o) hb).trans
      (congrArg (u x) ((hfun x hxb).symm.trans (hfun' x hxb).symm))
  · refine hsm.neg.congr_of_eventuallyEq ?_
    filter_upwards [hev, e.open_baseSet.mem_nhds hx₀] with x hx hxb
    have h1 : e.mapOrientation (Fin (Module.finrank ℝ E)) hxb (-o.orientationAt x) = β.orientation := by
      rw [Trivialization.mapOrientation_neg]
      have := (hx hxb).trans hneg
      rw [show (o.toVectorBundleOrientation.toFun x) = o.orientationAt x from rfl] at this
      rw [this]; exact neg_neg β.orientation
    have hb : (β.map (e.linearEquivAt ℝ x hxb).symm).orientation = -o.orientationAt x :=
      ((Trivialization.mapOrientation_eq_orientation_iff e hxb β _).1 h1).symm
    show u.toDensity o x (fun i => e.symm x (β i)) = _
    rw [hfun x hxb]
    exact (RoughForm.toDensity_apply_of_orientation_eq_neg u (o := o) hb).trans
      (congrArg (fun t => -t) (congrArg (u x) ((hfun x hxb).symm.trans (hfun' x hxb).symm)))

/-- The density of a top form at `x`, as a linear equivalence. -/
noncomputable def nuLin (o : Manifold.Orientation I M (Fin (Module.finrank ℝ E))) (x : M) :
    (TangentSpace I x [⋀^Fin (Module.finrank ℝ E)]→L[ℝ] ℝ) ≃ₗ[ℝ]
      Density (TangentSpace I x) (Module.finrank ℝ E) :=
  haveI := o.fact_finrank_tangentSpace x
  AlternatingMap.toContinuousAlternatingMap.symm.trans (o.orientationAt x).densityEquiv

theorem nuG (o : Manifold.Orientation I M (Fin (Module.finrank ℝ E))) :
    ∃ ν : ∀ x : M, (TangentSpace I x [⋀^Fin (Module.finrank ℝ E)]→L[ℝ] ℝ) →L[ℝ]
        Density (TangentSpace I x) (Module.finrank ℝ E),
      (∀ x, Function.Bijective (ν x)) ∧
      ∀ γ : RoughForm I M ℝ (Module.finrank ℝ E),
        (fun x => ν x (γ x)) = γ.toDensity o := by
  refine ⟨fun x => LinearMap.toContinuousLinearMap (nuLin o x).toLinearMap, fun x => (nuLin o x).bijective, fun γ => rfl⟩

/-- The statement of `exists_nu` for a top-form degree `m` with `finrank ℝ E = m`
(avoids any cast: `subst`). -/
theorem nuH (m : ℕ) (hm : Module.finrank ℝ E = m) (o : Manifold.Orientation I M (Fin m)) :
    ∃ ν : ∀ x : M, (TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        Density (TangentSpace I x) (Module.finrank ℝ E),
      (∀ x, Function.Bijective (ν x)) ∧
      (∀ u : RoughForm I M ℝ m, IsSmoothForm I ∞ u →
        ContMDiff I (I.prod 𝓘(ℝ)) ∞ (fun x => TotalSpace.mk' ℝ
          (E := fun x : M => Density (TangentSpace I x) (Module.finrank ℝ E)) x (ν x (u x)))) ∧
      ∀ γ : RoughForm I M ℝ m, integralDensity (fun x => ν x (γ x)) = integralTopForm o γ := by
  subst hm
  obtain ⟨ν, hb, hi⟩ := nuG o
  refine ⟨ν, hb, fun u hu => ?_, fun γ => ?_⟩
  · have := nuG_smooth o hu
    rwa [← hi u] at this
  · rw [hi γ]; exact (integralTopForm_eq_integralDensity o γ).symm
end
end EinsteinSmallDiameter.Existence.SolvOpsAux
