import EinsteinSmallDiameter.Construction.PrequantumEngineADeck
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Helpers for the connection form of Lemma A (flat deck maps give basic forms)

Abstract lemma used for `EngineAData.exists_θ`: a flat 1-form on an open `U ⊆ E`, preserved by flat
local deck maps over a local diffeomorphism `f : U → P`, is basic for `f`.
-/

open scoped ContDiff Manifold Topology
open TopologicalSpace

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

namespace EngineAFormAuxTheta

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Type*} [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ, E) ∞ P]

omit [IsManifold 𝓘(ℝ, E) ∞ P] in
/-- **Flat deck maps give basic forms.** Let `f : U → P` be a smooth local diffeomorphism from an open
`U ⊆ E`, `α` a 1-form on `U` with flat representative `α0`. If for `f x = f y` there is a flat map `φ`,
smooth at `x`, with `φ x = y`, `f ∘ φ = f` near `x` and `α0 y (dφ_x v) = α0 x v`, then `α` is basic for `f`. -/
theorem isBasic_of_flat_deck (U : Opens E) (f : U → P)
    (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (α : TauCeti.RoughForm 𝓘(ℝ, E) U ℝ 1) (α0 : E → E [⋀^Fin 1]→L[ℝ] ℝ)
    (hα : ∀ x : U, α x = α0 x)
    (hdeck : ∀ x y : U, f x = f y → ∃ φ : E → E, ContDiffAt ℝ ∞ φ x ∧ φ x = y ∧
      (∀ᶠ w in 𝓝 (x : E), ∃ hw : w ∈ U, ∃ hφ : φ w ∈ U, f ⟨w, hw⟩ = f ⟨φ w, hφ⟩) ∧
      ∀ v : E, α0 y ![fderiv ℝ φ x v] = α0 x ![v]) :
    TauCeti.RoughForm.IsBasic 𝓘(ℝ, E) f α := by
  classical
  refine TauCeti.RoughForm.isBasic_iff.mpr fun x y hxy v w hvw => ?_
  obtain ⟨φ, hφd, hφx, hev, hθ⟩ := hdeck x y hxy
  let Φ : U → U := fun w => if h : φ w ∈ U then ⟨φ w, h⟩ else y
  have hev' : ∀ᶠ w : U in 𝓝 x, ∃ hφ : φ w ∈ U, f w = f ⟨φ w, hφ⟩ := by
    have := (continuous_subtypeVal.continuousAt (x := x)).eventually hev
    filter_upwards [this] with w ⟨hw, hφ, h⟩
    exact ⟨hφ, h⟩
  have hΦval : ∀ᶠ w : U in 𝓝 x, (Subtype.val ∘ Φ) w = (φ ∘ Subtype.val) w := by
    filter_upwards [hev'] with w ⟨hφ, _⟩
    simp [Φ, hφ]
  have hΦf : ∀ᶠ w : U in 𝓝 x, (f ∘ Φ) w = f w := by
    filter_upwards [hev'] with w ⟨hφ, h⟩
    simp [Φ, hφ, h]
  have hΦx : Φ x = y := by
    have : φ x ∈ U := hφx ▸ y.2
    simp [Φ, this]
    exact Subtype.ext hφx
  have hφm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ ∘ Subtype.val : U → E) x :=
    (hφd.contMDiffAt).comp x (contMDiff_subtypeVal.contMDiffAt)
  have hΦm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ x :=
    (ContMDiffAt.subtypeVal_comp_iff U Φ x).mp (hφm.congr_of_eventuallyEq hΦval)
  have hfm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f (Φ x) :=
    (hf.contMDiff _).mdifferentiableAt (by simp)
  have hcomp : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (Φ x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x := by
    rw [← mfderiv_comp x hfm (hΦm.mdifferentiableAt (by simp))]
    exact Filter.EventuallyEq.mfderiv_eq hΦf
  have hdΦ : ∀ u : E, ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u : E)) = fderiv ℝ φ x u := by
    intro u
    have h1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (U := U) (I := 𝓘(ℝ, E))
      (J := 𝓘(ℝ, E)) (f := Φ) (x := x) u
    have h2 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := U) (I := 𝓘(ℝ, E))
      (J := 𝓘(ℝ, E)) (f := φ) (x := x) u
    rw [← h1]
    have h3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val ∘ Φ) x u =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ (Subtype.val : U → E)) x u :=
      DFunLike.congr_fun (Filter.EventuallyEq.mfderiv_eq hΦval) u
    refine h3.trans (h2.trans ?_)
    rw [mfderiv_eq_fderiv]
    rfl
  have hcomp' : ∀ z, Φ x = z → ∀ u, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f z
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x u := by
    rintro z rfl u
    exact DFunLike.congr_fun hcomp u
  have hinj := (hf.isInvertible_mfderiv (by simp) y).injective
  have hw : w 0 = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (v 0) := by
    apply hinj
    have h0 := hvw 0
    exact h0.symm.trans (hcomp' y hΦx (v 0)).symm
  have hv1 : v = ![v 0] := by ext i; fin_cases i; rfl
  have hw1 : w = ![w 0] := by ext i; fin_cases i; rfl
  have key : (α0 y) ![(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (v 0) : E)] = α0 x ![v 0] := by
    rw [hdΦ (v 0)]; exact hθ _
  rw [hα, hα]
  rw [hv1, hw1, hw]
  rw [← hΦx] at key ⊢
  exact key.symm

end EngineAFormAuxTheta

theorem engineA_extChartAt_symm_toE6 (x : H) (z : E6) :
    (extChartAt 𝓘(ℝ, E6) x).symm z = toE6.symm z := by
  apply toE6.injective
  have : toE6 ((extChartAt 𝓘(ℝ, E6) x).symm z) = z := (extChartAt 𝓘(ℝ, E6) x).right_inv (by
    simp [extChartAt, chartAt])
  rw [this]; simp

theorem engineA_mfderiv_toE6_symm (w : E6) :
    mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (toE6.symm : E6 → H) w = ContinuousLinearMap.id ℝ E6 := by
  set β : H := toE6.symm w with hβ
  have hz : w = extChartAt 𝓘(ℝ, E6) β β := by simp [hβ]
  have hd : mfderivWithin 𝓘(ℝ, E6) 𝓘(ℝ, E6) (extChartAt 𝓘(ℝ, E6) β).symm (Set.range 𝓘(ℝ, E6)) w
      = ContinuousLinearMap.id ℝ _ := by
    rw [hz]; exact mfderivWithin_range_extChartAt_symm
  have hs : (extChartAt 𝓘(ℝ, E6) β).symm = (toE6.symm : E6 → H) := by
    funext z; exact engineA_extChartAt_symm_toE6 β z
  rw [hs, ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hd
  exact hd

namespace EngineAData

variable (D : EngineAData)

/-- The vertical translation `z ↦ z + t·e` of `Q`. -/
noncomputable def transQ (t : ℝ) : D.Q → D.Q :=
  fun z => ⟨(z : E7) + t • engineA_ev, (D.Qset_add_ev z t).2 z.2⟩

theorem contMDiff_transQ (t : ℝ) : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (D.transQ t) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact ((contDiff_id.add contDiff_const).contMDiff).comp contMDiff_subtypeVal

/-- The differential of a vertical translation of `Q` is the identity. -/
theorem mfderiv_transQ (t : ℝ) (z : D.Q) (u : E7) :
    ((mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D.transQ t) z u : E7)) = u := by
  have h1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (U := D.Q) (I := 𝓘(ℝ, E7))
    (J := 𝓘(ℝ, E7)) (f := D.transQ t) (x := z) u
  have h2 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := D.Q) (I := 𝓘(ℝ, E7))
    (J := 𝓘(ℝ, E7)) (f := fun w : E7 => w + t • engineA_ev) (x := z) u
  have h3 : (Subtype.val ∘ D.transQ t) = (fun w : E7 => w + t • engineA_ev) ∘ (Subtype.val : D.Q → E7) :=
    rfl
  rw [← h1, h3]
  refine h2.trans ?_
  rw [mfderiv_eq_fderiv]
  have hd : fderiv ℝ (fun w : E7 => w + t • engineA_ev) (z : E7) = ContinuousLinearMap.id ℝ E7 := by
    simp
  rw [hd]
  rfl

/-- The vertical line `t ↦ z + t·e` through `z ∈ Q` (as a curve in `Q`). -/
noncomputable def curveQ (z : D.Q) : ℝ → D.Q := fun t => D.transQ t z

theorem contMDiff_curveQ (z : D.Q) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ (D.curveQ z) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  have : (Subtype.val ∘ D.curveQ z) = fun t : ℝ => (z : E7) + t • engineA_ev := rfl
  rw [this]
  exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff

theorem curveQ_zero (z : D.Q) : D.curveQ z 0 = z := by
  apply Subtype.ext; simp [curveQ, transQ]

/-- The velocity of the vertical line is the vertical vector. -/
theorem mfderiv_curveQ (z : D.Q) :
    ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (D.curveQ z) 0 (1 : ℝ) : E7)) = engineA_ev := by
  have h1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (U := D.Q) (I := 𝓘(ℝ, E7))
    (J := 𝓘(ℝ, ℝ)) (f := D.curveQ z) (x := (0 : ℝ)) (1 : ℝ)
  rw [← h1]
  have h3 : (Subtype.val ∘ D.curveQ z) = fun t : ℝ => (z : E7) + t • engineA_ev := rfl
  rw [h3, mfderiv_eq_fderiv]
  have : HasFDerivAt (fun t : ℝ => (z : E7) + t • engineA_ev)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight engineA_ev) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const engineA_ev).const_add _
  rw [this.fderiv]
  change ((ContinuousLinearMap.id ℝ ℝ).smulRight engineA_ev) (1 : ℝ) = _
  simp




theorem base_eventuallyEq {i : ℕ} {z : E7} (hz : z ∈ D.W i) : D.base =ᶠ[𝓝 z] D.baseL i :=
  Filter.eventually_of_mem ((D.isOpen_W i).mem_nhds hz) fun w hw => by
    rw [base, D.idx_eq hw]; rfl

theorem fderiv_base {z : E7} (hz : z ∈ D.Qset) : fderiv ℝ D.base z = engineA_fstL := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
  rw [(D.base_eventuallyEq hi).fderiv_eq]
  exact (D.hasFDerivAt_baseL i z).fderiv

theorem contDiffAt_base {z : E7} (hz : z ∈ D.Qset) : ContDiffAt ℝ ∞ D.base z := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
  exact (D.baseL_contDiff i).contDiffAt.congr_of_eventuallyEq (D.base_eventuallyEq hi)

/-- The projection `Q → H°`, `z ↦ toE6⁻¹ (base z)`. -/
noncomputable def projQ : D.Q → HcircOpens := fun z => ⟨toE6.symm (D.base z), D.base_mem_U6 z.2⟩

/-- The differential of `Q → H°` is `fstL` in the charts. -/
theorem mfderiv_projQ (z : D.Q) (u : E7) :
    ((mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) D.projQ z u : E6)) = engineA_fstL u := by
  have h1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (U := HcircOpens) (I := 𝓘(ℝ, E6))
    (J := 𝓘(ℝ, E7)) (f := D.projQ) (x := z) u
  rw [← h1]
  have hv : (Subtype.val ∘ D.projQ) = (toE6.symm : E6 → H) ∘ (D.base ∘ (Subtype.val : D.Q → E7)) := rfl
  rw [hv]
  have hbv : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E6) (D.base ∘ (Subtype.val : D.Q → E7)) z :=
    (((D.contDiffAt_base z.2).contMDiffAt).comp z contMDiff_subtypeVal.contMDiffAt).mdifferentiableAt
      (by simp)
  rw [mfderiv_comp z ((contMDiff_toE6_symm _).mdifferentiableAt (by simp)) hbv,
    engineA_mfderiv_toE6_symm]
  have h2 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := D.Q) (I := 𝓘(ℝ, E6))
    (J := 𝓘(ℝ, E7)) (f := D.base) (x := z) u
  change (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) (D.base ∘ (Subtype.val : D.Q → E7)) z u : E6) = _
  refine h2.trans ?_
  rw [mfderiv_eq_fderiv, D.fderiv_base z.2]
  rfl

end EngineAData

end EinsteinSmallDiameter.Construction.PrequantumCert
