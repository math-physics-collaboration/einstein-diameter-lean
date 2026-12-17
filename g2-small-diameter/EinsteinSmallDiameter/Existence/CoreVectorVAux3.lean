import EinsteinSmallDiameter.Existence.GaugeOperators
import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

open scoped ContDiff Manifold Topology
open Set Bundle
namespace EinsteinSmallDiameter
namespace Existence
namespace CoreVectorVAux3
/-!
# Helper of `CoreVectorV.lean`: lemma V8 (`lie_Theta`) on a general manifold

Flat Lie derivative of `Θ ∘ φ`, naturality of `Θ` in the chart readings, and the general statement
`lie_Theta_gen`: for closed `φ`, `Θ φ` at `p`, `d(ι_VΘφ) = ∗𝖲 d(ι_Vφ)` (Cartan `L_V = dι_V` via
`TauCeti.mlieDerivForm_eq_mextDeriv_interior_apply`).
-/
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem fcl_eq_derivAct {k : ℕ} (a : E7 →L[ℝ] E7) (w : Alt k) :
    w.fderivCompContinuousLinearMap (ContinuousLinearMap.id ℝ E7) a = derivAct a w := by
  ext v
  rw [ContinuousAlternatingMap.fderivCompContinuousLinearMap_apply, derivAct_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [Function.update_of_ne hj]

theorem flat_lie_Theta (φ : E7 → Alt 3) (W : E7 → E7) (z : E7)
    (hφ : DifferentiableAt ℝ φ z) (hpos : IsPositive (φ z)) :
    TauCeti.lieDerivForm W (fun y => (Theta (φ y) : Alt 4)) z =
      fderiv ℝ Theta (φ z) (TauCeti.lieDerivForm W φ z) := by
  have hΘ : DifferentiableAt ℝ Theta (φ z) :=
    ((contDiffOn_Theta.contDiffAt (isOpen_setOf_isPositive.mem_nhds hpos)).differentiableAt (by simp))
  have hc : fderiv ℝ (fun y => Theta (φ y)) z = (fderiv ℝ Theta (φ z)).comp (fderiv ℝ φ z) :=
    fderiv_comp z hΘ hφ
  rw [TauCeti.lieDerivForm_def, TauCeti.lieDerivForm_def, hc, map_add, fcl_eq_derivAct, fcl_eq_derivAct,
    fderiv_Theta_derivAct hpos]
  rfl

theorem lieDerivForm_congr {k : ℕ} (W : E7 → E7) {f g : E7 → Alt k} {z : E7}
    (h : f =ᶠ[nhds z] g) : TauCeti.lieDerivForm W f z = TauCeti.lieDerivForm W g z := by
  rw [TauCeti.lieDerivForm_def, TauCeti.lieDerivForm_def, h.fderiv_eq, h.eq_of_nhds]

section chart
variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]

/-- `Θ ∘ φ` as a rough 4-form. -/
noncomputable abbrev ThF (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) : TauCeti.RoughForm 𝓘₇ M ℝ 4 := fun y => Theta (φ y)

theorem inChartAt_pullAlt (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (α x : M)
    (hx : x ∈ (extChartAt 𝓘₇ α).source) :
    ∃ B : E7 ≃L[ℝ] E7, ∀ {k} (u : TauCeti.RoughForm 𝓘₇ M ℝ k),
      u.inChartAt α (extChartAt 𝓘₇ α x) = pullAlt (B : E7 →L[ℝ] E7) (u x : Alt k) := by
  have h1 : ∀ w, tangentCoordChange 𝓘₇ x α x (tangentCoordChange 𝓘₇ α x x w) = w := by
    intro w
    rw [tangentCoordChange_comp (w := α) (x := x) (y := α) (z := x) ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩,
      tangentCoordChange_self hx]
  have h2 : ∀ w, tangentCoordChange 𝓘₇ α x x (tangentCoordChange 𝓘₇ x α x w) = w := by
    intro w
    rw [tangentCoordChange_comp (w := x) (x := α) (y := x) (z := x) ⟨⟨mem_extChartAt_source x, hx⟩, mem_extChartAt_source x⟩,
      tangentCoordChange_self (mem_extChartAt_source x)]
  refine ⟨ContinuousLinearEquiv.equivOfInverse (tangentCoordChange 𝓘₇ α x x)
    (tangentCoordChange 𝓘₇ x α x) h1 h2, fun {k} u => ?_⟩
  ext v
  rw [TauCeti.RoughForm.inChartAt_chart_apply u α hx]
  rfl

theorem inChartAt_Theta (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hpos : ∀ x, IsPositive (φ x)) (α x : M)
    (hx : x ∈ (extChartAt 𝓘₇ α).source) :
    (ThF φ).inChartAt α (extChartAt 𝓘₇ α x) =
      Theta (φ.inChartAt α (extChartAt 𝓘₇ α x)) := by
  obtain ⟨B, hB⟩ := inChartAt_pullAlt φ α x hx
  rw [hB, hB, Theta_pullAlt (hpos x) B]

theorem inChartAt_self (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (p : M) :
    φ.inChartAt p (extChartAt 𝓘₇ p p) = (φ p : Alt 3) := by
  ext v
  rw [TauCeti.RoughForm.inChartAt_chart_apply φ p (mem_extChartAt_source p)]
  have : (fun i => tangentCoordChange 𝓘₇ p p p (v i)) = v := by
    funext i; exact tangentCoordChange_self (mem_extChartAt_source p)
  rw [this]
  rfl

theorem mlie_chart (V : (x : M) → TangentSpace 𝓘₇ x) (p : M) :
    ∃ W : E7 → E7, ∀ {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ M ℝ k),
      TauCeti.mlieDerivForm V u p = TauCeti.lieDerivForm W (u.inChartAt p) (extChartAt 𝓘₇ p p) := by
  refine ⟨VectorField.mpullbackWithin 𝓘₇ 𝓘₇ (extChartAt 𝓘₇ p).symm V (range 𝓘₇), fun {k} u => ?_⟩
  rw [TauCeti.mlieDerivForm_def]
  simp only [ModelWithCorners.range_eq_univ]
  exact congrFun (TauCeti.lieDerivFormWithin_univ _ _) _

theorem lie_Theta_gen (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hpos : ∀ x, IsPositive (φ x))
    (hψ : TauCeti.IsSmoothForm 𝓘₇ ∞ (ThF φ))
    (V : (x : M) → TangentSpace 𝓘₇ x)
    (hV : ContMDiff 𝓘₇ (𝓘(ℝ, E7)).tangent ∞ (fun p => (⟨p, V p⟩ : TangentBundle 𝓘₇ M)))
    (p : M) (hdφ : TauCeti.mextDeriv φ p = 0)
    (hdψ : TauCeti.mextDeriv (ThF φ) p = 0) :
    atPoint (TauCeti.mextDeriv (TauCeti.RoughForm.interior V
        (ThF φ))) p =
      starφ (atPoint φ p) three_add_four
        (opSφ (atPoint φ p) (atPoint (TauCeti.mextDeriv (TauCeti.RoughForm.interior V φ)) p)) := by
  have hVd : MDifferentiableAt 𝓘₇ (𝓘(ℝ, E7)).tangent (fun y => (V y : TangentBundle 𝓘₇ M)) p :=
    hV.mdifferentiableAt (by simp)
  have hφd := hφ.contMDiff.mdifferentiableAt (x := p) (by simp)
  have hψd := hψ.contMDiff.mdifferentiableAt (x := p) (by simp)
  have e1 := TauCeti.mlieDerivForm_eq_mextDeriv_interior_apply (V := V) hψd hVd hdψ
  have e2 := TauCeti.mlieDerivForm_eq_mextDeriv_interior_apply (V := V) hφd hVd hdφ
  obtain ⟨W, hW⟩ := mlie_chart V p
  have hdiff : DifferentiableAt ℝ (φ.inChartAt p) (extChartAt 𝓘₇ p p) := by
    have := φ.differentiableWithinAt_inChartAt hφd
    simpa [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] using this
  have hpos0 : IsPositive (φ.inChartAt p (extChartAt 𝓘₇ p p)) := by
    rw [inChartAt_self]; exact hpos p
  have hev : (ThF φ).inChartAt p =ᶠ[nhds (extChartAt 𝓘₇ p p)]
      fun z => Theta (φ.inChartAt p z) := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)] with z hz
    have hx := (extChartAt 𝓘₇ p).map_target hz
    have := inChartAt_Theta φ hpos p _ hx
    rwa [(extChartAt 𝓘₇ p).right_inv hz] at this
  show TauCeti.mextDeriv _ p = _
  have key : TauCeti.lieDerivForm W (φ.inChartAt p) (extChartAt 𝓘₇ p p) =
      (atPoint (TauCeti.mextDeriv (TauCeti.RoughForm.interior V φ)) p : Alt 3) := by
    rw [← hW]; exact e2
  rw [← e1, hW, lieDerivForm_congr W hev, flat_lie_Theta _ W _ hdiff hpos0, key,
    fderiv_Theta_eq_star_opS hpos0, inChartAt_self]
  rfl

end chart

/-- Leibniz rule for the wedge of smooth rough forms, evaluated on a tuple of vectors
(`TauCeti.SmoothForm.mextDeriv_wedge_apply` for rough forms). -/
theorem leib_gen {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M] {k l : ℕ}
    {a : TauCeti.RoughForm 𝓘₇ M ℝ k} {b : TauCeti.RoughForm 𝓘₇ M ℝ l}
    (ha : TauCeti.IsSmoothForm 𝓘₇ ∞ a) (hb : TauCeti.IsSmoothForm 𝓘₇ ∞ b) (x : M)
    (v : Fin (k + l + 1) → E7) :
    TauCeti.mextDeriv (TauCeti.RoughForm.wedge a b) x v =
      TauCeti.RoughForm.wedge (TauCeti.mextDeriv a) b x (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) +
        (-1 : ℝ) ^ k • TauCeti.RoughForm.wedge a (TauCeti.mextDeriv b) x
          (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) :=
  TauCeti.SmoothForm.mextDeriv_wedge_apply (I := 𝓘₇)
    (⟨a, TauCeti.IsSmoothForm.mem_smoothBundleForms ha⟩ : TauCeti.SmoothForm 𝓘₇ M ℝ k)
    (⟨b, TauCeti.IsSmoothForm.mem_smoothBundleForms hb⟩ : TauCeti.SmoothForm 𝓘₇ M ℝ l) x v

/-- If `d(a ∧ b) = 0` and `db = 0` at `p`, then `da ∧ b = 0` at `p`. -/
theorem final_gen_cvv {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M] {k l : ℕ}
    {a : TauCeti.RoughForm 𝓘₇ M ℝ k} {b : TauCeti.RoughForm 𝓘₇ M ℝ l}
    (ha : TauCeti.IsSmoothForm 𝓘₇ ∞ a) (hb : TauCeti.IsSmoothForm 𝓘₇ ∞ b) (p : M)
    (hdb : TauCeti.mextDeriv b p = 0) (h : TauCeti.mextDeriv (TauCeti.RoughForm.wedge a b) p = 0) :
    (atPoint (TauCeti.mextDeriv a) p).wedge (atPoint b p) = 0 := by
  have e : ∀ {k l : ℕ} (a : TauCeti.RoughForm 𝓘₇ M ℝ k) (b : TauCeti.RoughForm 𝓘₇ M ℝ l) (x : M),
      TauCeti.RoughForm.wedge a b x = (atPoint a x).wedge (atPoint b x) := fun _ _ _ => rfl
  have hdb' : atPoint (TauCeti.mextDeriv b) p = 0 := hdb
  ext v
  have h1 : k + 1 + l = k + l + 1 := by omega
  have t2 : ∀ w, TauCeti.RoughForm.wedge a (TauCeti.mextDeriv b) p w = 0 := fun w => by
    rw [e, hdb']
    simp
    rfl
  have h5 : ∀ w : Fin (k + l + 1) → E7,
      TauCeti.RoughForm.wedge (TauCeti.mextDeriv a) b p (w ∘ Fin.cast h1) = 0 := fun w => by
    have h5 := leib_gen ha hb p w
    rw [h, t2, smul_zero, add_zero] at h5
    exact h5.symm
  have h7 := h5 (v ∘ Fin.cast h1.symm)
  have hv : (v ∘ Fin.cast h1.symm) ∘ Fin.cast h1 = v := by funext i; simp
  have hv' := congrArg (TauCeti.RoughForm.wedge (TauCeti.mextDeriv a) b p) hv
  exact hv'.symm.trans h7

end CoreVectorVAux3
end Existence
end EinsteinSmallDiameter
