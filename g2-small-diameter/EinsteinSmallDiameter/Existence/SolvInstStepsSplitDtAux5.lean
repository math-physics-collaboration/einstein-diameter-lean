import EinsteinSmallDiameter.Existence.SolvInstStepsSplitDtAux4
import EinsteinSmallDiameter.Existence.SolvInstSteps

/-!
# Helpers (5): the splitting map `β` (`exists_beta`)
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpC

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum} (O : SolvOps D)

/-- The data `ϑ(y) = B(y.fst, y.snd)` of the splitting problem. -/
noncomputable def thetaY (y : YH O) : HF D.toSevenManifold 1 0 :=
  O.B ((YH.val O y).fst, (YH.val O y).snd)

theorem vh_mem (v : VH O) : O.dstar (VH.val O v).1 = 0 ∧ O.intU (VH.val O v).2 = 0 := by
  have h : VH.val O v ∈ VS O := (show ↥(VS O) from v).2
  have h' : admMap O (VH.val O v) = 0 := h
  have h1 := congrArg Prod.fst h'
  have h2 := congrArg Prod.snd h'
  exact ⟨h1, h2⟩

theorem continuous_yh_val : Continuous (fun y : YH O => YH.val O y) :=
  continuous_subtype_val

theorem continuous_vh_val : Continuous (fun v : VH O => VH.val O v) :=
  continuous_subtype_val

theorem continuous_thetaY : Continuous (thetaY O) := by
  unfold thetaY
  refine O.B.continuous.comp (Continuous.prodMk ?_ ?_)
  · exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.fst.comp (continuous_yh_val O)
  · exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.snd.comp (continuous_yh_val O)

theorem thetaY_add (y y' : YH O) : thetaY O (y + y') = thetaY O y + thetaY O y' := by
  unfold thetaY
  rw [← map_add]; rfl

theorem thetaY_smul (a : ℝ) (y : YH O) : thetaY O (a • y) = a • thetaY O y := by
  unfold thetaY
  rw [← map_smul]; rfl

theorem thetaY_zero : thetaY O 0 = 0 := by
  unfold thetaY
  show O.B (0 : HF D.toSevenManifold 4 0 × HF D.toSevenManifold 5 0) = 0
  exact map_zero O.B

/-- The splitting map `β` from unique solvability of the Dirac problem. -/
theorem exists_beta_aux
    (hu : ∀ ϑ : HF D.toSevenManifold 1 0, ∃! v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1,
      O.intU v.2 = 0 ∧ O.dirac 1 v = (ϑ, 0)) :
    ∃ β : YH O →L[ℝ] VH O, BetaChar O β ∧ (∀ v, β (muc O v) = v) ∧
      ∀ v : VH O, (O.dirac 1 (VH.val O v)).1 = 0 → v = 0 := by
  classical
  let sol : YH O → HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1 :=
    fun y => (hu (thetaY O y)).choose
  have sol_spec : ∀ y, O.intU (sol y).2 = 0 ∧ O.dirac 1 (sol y) = (thetaY O y, 0) :=
    fun y => (hu (thetaY O y)).choose_spec.1
  have sol_eq : ∀ y v, O.intU v.2 = 0 → O.dirac 1 v = (thetaY O y, 0) → v = sol y :=
    fun y v h1 h2 => (hu (thetaY O y)).choose_spec.2 v ⟨h1, h2⟩
  have sol_mem : ∀ y, sol y ∈ VS O := by
    intro y
    show admMap O (sol y) = 0
    refine Prod.ext ?_ (sol_spec y).1
    show O.dstar (sol y).1 = 0
    rw [← GrpC.dirac_snd_aux O 1, (sol_spec y).2]
  let β0 : YH O →ₗ[ℝ] VH O :=
    { toFun := fun y => ⟨sol y, sol_mem y⟩
      map_add' := fun y y' => by
        apply Subtype.ext
        show sol (y + y') = sol y + sol y'
        symm
        apply sol_eq
        · rw [Prod.snd_add, map_add, (sol_spec y).1, (sol_spec y').1, add_zero]
        · rw [map_add, (sol_spec y).2, (sol_spec y').2, thetaY_add]; simp
      map_smul' := fun a y => by
        apply Subtype.ext
        show sol (a • y) = a • sol y
        symm
        apply sol_eq
        · rw [Prod.smul_snd, map_smul, (sol_spec y).1, smul_zero]
        · rw [map_smul, (sol_spec y).2, thetaY_smul]; simp }
  have hS : IsClosed {p : YH O × VH O | O.intU (VH.val O p.2).2 = 0 ∧
      O.dirac 1 (VH.val O p.2) = (thetaY O p.1, 0)} := by
    refine IsClosed.inter (isClosed_eq ?_ continuous_const) (isClosed_eq ?_ ?_)
    · exact O.intU.continuous.comp (continuous_snd.comp ((continuous_vh_val O).comp continuous_snd))
    · exact (O.dirac 1).continuous.comp ((continuous_vh_val O).comp continuous_snd)
    · exact ((continuous_thetaY O).comp continuous_fst).prodMk continuous_const
  have hgraph : (β0.graph : Set (YH O × VH O)) =
      {p : YH O × VH O | O.intU (VH.val O p.2).2 = 0 ∧
        O.dirac 1 (VH.val O p.2) = (thetaY O p.1, 0)} := by
    ext ⟨y, v⟩
    simp only [LinearMap.mem_graph_iff, SetLike.mem_coe, Set.mem_setOf_eq]
    constructor
    · rintro rfl
      exact sol_spec y
    · rintro ⟨h1, h2⟩
      apply Subtype.ext
      exact sol_eq y _ h1 h2
  have hcont : Continuous β0 :=
    LinearMap.continuous_of_isClosed_graph β0 (by rw [hgraph]; exact hS)
  let β : YH O →L[ℝ] VH O := ⟨β0, hcont⟩
  have hβ : ∀ y, VH.val O (β y) = sol y := fun y => rfl
  have key : ∀ y (v : VH O), O.dirac 1 (VH.val O v) = (thetaY O y, 0) → β y = v := by
    intro y v h
    apply Subtype.ext
    exact (sol_eq y (VH.val O v) (vh_mem O v).2 h).symm
  refine ⟨β, fun y => ?_, fun v => ?_, fun v hv => ?_⟩
  · rw [hβ, (sol_spec y).2]; rfl
  · apply key
    have hm : (YH.val O (muc O v)).fst = O.mu (VH.val O v) ∧ (YH.val O (muc O v)).snd = 0 :=
      (exists_muc O).choose_spec v
    have hth : thetaY O (muc O v) = (O.dirac 1 (VH.val O v)).1 := by
      unfold thetaY
      rw [hm.1, hm.2]
      exact GrpC.B_mu_dirac1_aux O _
    rw [hth]
    refine Prod.ext rfl ?_
    show (O.dirac 1 (VH.val O v)).2 = 0
    rw [GrpC.dirac_snd_aux O 1]
    exact (vh_mem O v).1
  · have h0 : β 0 = v := by
      apply key
      rw [thetaY_zero]
      refine Prod.ext (by simpa using hv) ?_
      show (O.dirac 1 (VH.val O v)).2 = 0
      rw [GrpC.dirac_snd_aux O 1]
      exact (vh_mem O v).1
    rw [← h0, map_zero]

end GrpC
end Existence
end EinsteinSmallDiameter
