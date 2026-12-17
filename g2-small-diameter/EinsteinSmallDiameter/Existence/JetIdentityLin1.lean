import EinsteinSmallDiameter.Existence.JetIdentityAux2
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Jet identity, linearisation (part 1: decomposition into rank-one jets)

`jlC4 j`, `jlC3 j`: `β ↦ e^j ∧ β` as continuous linear maps `Alt k → Alt (k+1)` (alternatization of
`(coord j) ⊗ β`); `jl_dec4`, `jl_dec3`: `csymAlt4 (X ∘ L) = ∑ⱼ e^j ∧ X(L e_j)`, `csymAlt3 L = ∑ⱼ e^j ∧ L e_j`;
`jlH`: the identity of `jet_identity_pt` for the rank-one jet `(coord j) ⊗ ζ`, as a real number;
`jl_A`: `jet_identity_pt`'s left side is `∑ⱼ jlH … (L e_j)`; `jl_B`: `jlH = 0` at positive `w`.
All continuous linear maps used for differentiation have domain `Alt k` (maps with domain a space
`E7 →L Alt k` are not accepted by `HasFDerivAt`).
-/

open scoped ContDiff
open TauCeti
namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

/-- `f ↦ ι_Z f` as a continuous linear map. -/
noncomputable def jlCurry (n : ℕ) (Z : E7) : Alt (n + 1) →L[ℝ] Alt n :=
  (ContinuousLinearMap.apply ℝ (Alt n) Z).comp
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E7) (F := ℝ) (n := n)).toContinuousLinearMap

theorem jlCurry_apply (n : ℕ) (Z : E7) (f : Alt (n + 1)) : jlCurry n Z f = f.curryLeft Z := rfl

/-- `β ↦ alternatization of (coord j) ⊗ β` (that is `e^j ∧ β`), `Alt 4 → Alt 5`. -/
noncomputable def jlC4 (j : Fin 7) : Alt 4 →L[ℝ] Alt 5 :=
  csymAlt4.comp (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E7 (Alt 4) (E7.coord j))

/-- `β ↦ alternatization of (coord j) ⊗ β`, `Alt 3 → Alt 4`. -/
noncomputable def jlC3 (j : Fin 7) : Alt 3 →L[ℝ] Alt 4 :=
  csymAlt3.comp (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E7 (Alt 3) (E7.coord j))

theorem jlC4_apply (j : Fin 7) (β : Alt 4) : jlC4 j β = csymAlt4 ((E7.coord j).smulRight β) := rfl
theorem jlC3_apply (j : Fin 7) (β : Alt 3) : jlC3 j β = csymAlt3 ((E7.coord j).smulRight β) := rfl

theorem jl_decomp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (X : E7 →L[ℝ] F) :
    X = ∑ j, (E7.coord j).smulRight (X (e j)) := by
  ext u : 1
  conv_lhs => rw [eq_sum_e u]
  simp [map_sum, map_smul]

theorem jl_dec4 (X : Alt 3 →L[ℝ] Alt 4) (L : E7 →L[ℝ] Alt 3) :
    csymAlt4 (X.comp L) = ∑ j, jlC4 j (X (L (e j))) := by
  have h : X.comp L = ∑ j, (E7.coord j).smulRight (X (L (e j))) := by
    ext u : 1
    conv_lhs => rw [ContinuousLinearMap.comp_apply, eq_sum_e u]
    simp [map_sum, map_smul]
  rw [h, map_sum]
  rfl

theorem jl_dec3 (L : E7 →L[ℝ] Alt 3) : csymAlt3 L = ∑ j, jlC3 j (L (e j)) := by
  conv_lhs => rw [jl_decomp L, map_sum]
  rfl


/-- the real number `(ι_Z w ∧ e^j∧DΘ_wζ)(v) + (ι_ZΘ(w) ∧ e^j∧ζ)(v)`. -/
noncomputable def jlH (v : Fin (2 + 5) → E7) (Z : E7) (j : Fin 7) (w ζ : Alt 3) : ℝ :=
  ContinuousAlternatingMap.wedgeApplyCLM (k := 2) (l := 5) v (jlC4 j (csymTh w ζ)) (jlCurry 2 Z w) +
  ContinuousAlternatingMap.wedgeApplyCLM (k := 3) (l := 4) v (jlC3 j ζ) (jlCurry 3 Z (Theta w))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem jl_A (v : Fin (2 + 5) → E7) (Z : E7) (w : Alt 3) (L : E7 →L[ℝ] Alt 3) :
    (ContinuousAlternatingMap.wedge (w.curryLeft Z) (csymAlt4 ((csymTh w).comp L))) v +
      (ContinuousAlternatingMap.wedge ((Theta w).curryLeft Z) (csymAlt3 L)) v =
      ∑ j, jlH v Z j w (L (e j)) := by
  have e1 : (ContinuousAlternatingMap.wedge (w.curryLeft Z) (csymAlt4 ((csymTh w).comp L))) v =
      ContinuousAlternatingMap.wedgeApplyCLM (k := 2) (l := 5) v (csymAlt4 ((csymTh w).comp L))
        (jlCurry 2 Z w) := (ContinuousAlternatingMap.wedgeApplyCLM_apply _ _ _).symm
  have e2 : (ContinuousAlternatingMap.wedge ((Theta w).curryLeft Z) (csymAlt3 L)) v =
      ContinuousAlternatingMap.wedgeApplyCLM (k := 3) (l := 4) v (csymAlt3 L)
        (jlCurry 3 Z (Theta w)) := (ContinuousAlternatingMap.wedgeApplyCLM_apply _ _ _).symm
  rw [e1, e2, jl_dec4, jl_dec3, map_sum, map_sum, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.sum_apply, ← Finset.sum_add_distrib]
  rfl


set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem jl_B {w : Alt 3} (hw : IsPositive w) (v : Fin (2 + 5) → E7) (Z : E7) (j : Fin 7) (ζ : Alt 3) :
    jlH v Z j w ζ = 0 := by
  have h := jet_identity_pt hw ((E7.coord j).smulRight ζ) Z v
  rw [jl_A] at h
  have hs : ∑ i, jlH v Z i w (((E7.coord j).smulRight ζ) (e i)) =
      jlH v Z j w (((E7.coord j).smulRight ζ) (e j)) := by
    refine Finset.sum_eq_single j (fun i _ hij => ?_) (fun hj => absurd (Finset.mem_univ j) hj)
    have : ((E7.coord j).smulRight ζ) (e i) = 0 := by
      simp [E7.coord_e, Ne.symm hij]
    rw [this]
    simp [jlH]
  have hj : ((E7.coord j).smulRight ζ) (e j) = ζ := by simp [E7.coord_e]
  rw [hs, hj] at h
  exact h

end Existence
end EinsteinSmallDiameter
