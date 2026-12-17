import EinsteinSmallDiameter.Existence.JetIdentityLin1
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Jet identity, linearisation (part 2): derivative of the rank-one identity

`jl_C`: differentiating `jlH (w₀ + tη₀) ζ = 0` at `t = 0`; `jet_identity_lin_pt` (pointwise on `v`):
for every jet `L`, `(ι_Z η₀)∧d[Θ∘φ'] + (ι_Z w₀)∧[(D²Θ(η₀))∘L alternatized] + (ι_Z DΘ_{w₀}η₀)∧dφ' = 0`
(the derivative of `jet_identity` in the direction `w ↦ w + tη₀` at fixed `L`); `jl_symm`:
symmetry of the second derivative of `Θ`.
-/

open scoped ContDiff
open TauCeti
namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

/-- product rule for the pairing `(β, α) ↦ (α ∧ β)(v)` (abstract atoms). -/
theorem jl_prod {k l : ℕ} (v : Fin (k + l) → E7) (d : ℝ → Alt l) (c : ℝ → Alt k) {d' : Alt l}
    {c' : Alt k} (hd : HasDerivAt d d' 0) (hc : HasDerivAt c c' 0) :
    HasDerivAt (fun t => ContinuousAlternatingMap.wedgeApplyCLM (k := k) (l := l) v (d t) (c t))
      (ContinuousAlternatingMap.wedgeApplyCLM (k := k) (l := l) v (d 0) c' +
        ContinuousAlternatingMap.wedgeApplyCLM (k := k) (l := l) v d' (c 0)) 0 :=
  by
  have h := ((ContinuousAlternatingMap.wedgeApplyCLM (k := k) (l := l) v).hasFDerivAt_of_bilinear
    hd.hasFDerivAt hc.hasFDerivAt).hasDerivAt
  simpa using h

/-- same with a constant first argument. -/
theorem jl_prodc {k l : ℕ} (v : Fin (k + l) → E7) (d : Alt l) (c : ℝ → Alt k) {c' : Alt k}
    (hc : HasDerivAt c c' 0) :
    HasDerivAt (fun t => ContinuousAlternatingMap.wedgeApplyCLM (k := k) (l := l) v d (c t))
      (ContinuousAlternatingMap.wedgeApplyCLM (k := k) (l := l) v d c') 0 := by
  have := jl_prod v (fun _ => d) c (d' := 0) (hasDerivAt_const (0 : ℝ) d) hc
  simpa using this

/-- symmetric second derivative of `Θ` at a positive form -/
theorem jl_symm {w₀ : Alt 3} (hw : IsPositive w₀) (η u : Alt 3) :
    fderiv ℝ csymTh w₀ η u = fderiv ℝ (fun w' => csymTh w' η) w₀ u := by
  have hΘ : ContDiffAt ℝ ∞ Theta w₀ := contDiffOn_Theta.contDiffAt (isOpen_setOf_isPositive.mem_nhds hw)
  have hsymm := hΘ.isSymmSndFDerivAt (by simp)
  have hD : DifferentiableAt ℝ csymTh w₀ := csym_diffAt_Th hw
  have h1 : fderiv ℝ (fun w' => csymTh w' η) w₀ u = fderiv ℝ csymTh w₀ u η := by
    have := (hD.hasFDerivAt.clm_apply (hasFDerivAt_const η w₀)).fderiv
    simp at this
    rw [this]
    rfl
  rw [h1]
  exact hsymm η u

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem jl_C {w₀ : Alt 3} (hw : IsPositive w₀) (η₀ ζ : Alt 3) (v : Fin (2 + 5) → E7) (Z : E7)
    (j : Fin 7) :
    ContinuousAlternatingMap.wedgeApplyCLM (k := 2) (l := 5) v (jlC4 j (fderiv ℝ csymTh w₀ η₀ ζ))
        (jlCurry 2 Z w₀) +
      ContinuousAlternatingMap.wedgeApplyCLM (k := 2) (l := 5) v (jlC4 j (csymTh w₀ ζ))
        (jlCurry 2 Z η₀) +
      ContinuousAlternatingMap.wedgeApplyCLM (k := 3) (l := 4) v (jlC3 j ζ)
        (jlCurry 3 Z (csymTh w₀ η₀)) = 0 := by
  have hwd : HasDerivAt (fun t : ℝ => w₀ + t • η₀) η₀ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η₀).const_add w₀
  have hw0 : w₀ + (0 : ℝ) • η₀ = w₀ := by simp
  have hΘd : DifferentiableAt ℝ Theta w₀ :=
    ((contDiffOn_Theta.contDiffAt (isOpen_setOf_isPositive.mem_nhds hw)).differentiableAt (by simp))
  have hDd : DifferentiableAt ℝ csymTh w₀ := csym_diffAt_Th hw
  have hT : HasDerivAt (fun t : ℝ => csymTh (w₀ + t • η₀)) (fderiv ℝ csymTh w₀ η₀) 0 := by
    have h0 : HasFDerivAt csymTh (fderiv ℝ csymTh w₀) (w₀ + (0 : ℝ) • η₀) := by
      rw [hw0]; exact hDd.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (l := csymTh) (f := fun t : ℝ => w₀ + t • η₀) 0 h0 hwd
  have hΘ : HasDerivAt (fun t : ℝ => Theta (w₀ + t • η₀)) (fderiv ℝ Theta w₀ η₀) 0 := by
    have h0 : HasFDerivAt Theta (fderiv ℝ Theta w₀) (w₀ + (0 : ℝ) • η₀) := by
      rw [hw0]; exact hΘd.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (l := Theta) (f := fun t : ℝ => w₀ + t • η₀) 0 h0 hwd
  have hs : HasDerivAt (fun t : ℝ => csymTh (w₀ + t • η₀) ζ) (fderiv ℝ csymTh w₀ η₀ ζ) 0 := by
    have := hT.clm_apply (hasDerivAt_const (0 : ℝ) ζ)
    simpa using this
  have hd1 : HasDerivAt (fun t : ℝ => jlC4 j (csymTh (w₀ + t • η₀) ζ))
      (jlC4 j (fderiv ℝ csymTh w₀ η₀ ζ)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := jlC4 j) (f := fun t : ℝ => csymTh (w₀ + t • η₀) ζ) 0
      (jlC4 j).hasFDerivAt hs
  have hc1 : HasDerivAt (fun t : ℝ => jlCurry 2 Z (w₀ + t • η₀)) (jlCurry 2 Z η₀) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := jlCurry 2 Z) (f := fun t : ℝ => w₀ + t • η₀) 0
      (jlCurry 2 Z).hasFDerivAt hwd
  have hc2 : HasDerivAt (fun t : ℝ => jlCurry 3 Z (Theta (w₀ + t • η₀)))
      (jlCurry 3 Z (fderiv ℝ Theta w₀ η₀)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := jlCurry 3 Z) (f := fun t : ℝ => Theta (w₀ + t • η₀)) 0
      (jlCurry 3 Z).hasFDerivAt hΘ
  have hp1 := jl_prod (k := 2) (l := 5) v (fun t : ℝ => jlC4 j (csymTh (w₀ + t • η₀) ζ))
    (fun t : ℝ => jlCurry 2 Z (w₀ + t • η₀)) hd1 hc1
  have hp2 := jl_prodc (k := 3) (l := 4) v (jlC3 j ζ) (fun t : ℝ => jlCurry 3 Z (Theta (w₀ + t • η₀))) hc2
  have hall := hp1.add hp2
  have hev : ∀ᶠ t in nhds (0 : ℝ), IsPositive (w₀ + t • η₀) := by
    have hc : ContinuousAt (fun t : ℝ => w₀ + t • η₀) 0 := by fun_prop
    exact hc.eventually (isOpen_setOf_isPositive.mem_nhds (by simpa using hw))
  have hzero : HasDerivAt (fun t : ℝ => jlH v Z j (w₀ + t • η₀) ζ) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (hev.mono fun t ht => jl_B ht v Z j ζ)
  have hlam : (fun t : ℝ => jlH v Z j (w₀ + t • η₀) ζ) = fun t : ℝ =>
      ContinuousAlternatingMap.wedgeApplyCLM (k := 2) (l := 5) v (jlC4 j (csymTh (w₀ + t • η₀) ζ))
        (jlCurry 2 Z (w₀ + t • η₀)) +
      ContinuousAlternatingMap.wedgeApplyCLM (k := 3) (l := 4) v (jlC3 j ζ)
        (jlCurry 3 Z (Theta (w₀ + t • η₀))) := rfl
  rw [hlam] at hzero
  have h0 := hzero.unique hall
  simp only [hw0] at h0
  rw [show csymTh w₀ η₀ = fderiv ℝ Theta w₀ η₀ from rfl]
  linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem jl_t4 (X : Alt 3 →L[ℝ] Alt 4) (L : E7 →L[ℝ] Alt 3) (a : Alt 2) (v : Fin (2 + 5) → E7) :
    (ContinuousAlternatingMap.wedge a (csymAlt4 (X.comp L))) v =
      ∑ j, ContinuousAlternatingMap.wedgeApplyCLM (k := 2) (l := 5) v (jlC4 j (X (L (e j)))) a := by
  rw [← ContinuousAlternatingMap.wedgeApplyCLM_apply, jl_dec4, map_sum, ContinuousLinearMap.sum_apply]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem jl_t3 (L : E7 →L[ℝ] Alt 3) (a : Alt 3) (v : Fin (2 + 5) → E7) :
    (ContinuousAlternatingMap.wedge a (csymAlt3 L)) v =
      ∑ j, ContinuousAlternatingMap.wedgeApplyCLM (k := 3) (l := 4) v (jlC3 j (L (e j))) a := by
  rw [← ContinuousAlternatingMap.wedgeApplyCLM_apply, jl_dec3, map_sum, ContinuousLinearMap.sum_apply]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem jet_identity_lin_pt {w₀ : Alt 3} (hw : IsPositive w₀) (η₀ : Alt 3) (L : E7 →L[ℝ] Alt 3)
    (Z : E7) (v : Fin (2 + 5) → E7) :
    (ContinuousAlternatingMap.wedge (η₀.curryLeft Z) (csymAlt4 ((csymTh w₀).comp L))) v +
      (ContinuousAlternatingMap.wedge (w₀.curryLeft Z) (csymAlt4 ((fderiv ℝ csymTh w₀ η₀).comp L))) v +
      (ContinuousAlternatingMap.wedge ((csymTh w₀ η₀).curryLeft Z) (csymAlt3 L)) v = 0 := by
  have hz : ∑ j, (ContinuousAlternatingMap.wedgeApplyCLM (k := 2) (l := 5) v
        (jlC4 j (fderiv ℝ csymTh w₀ η₀ (L (e j)))) (jlCurry 2 Z w₀) +
      ContinuousAlternatingMap.wedgeApplyCLM (k := 2) (l := 5) v (jlC4 j (csymTh w₀ (L (e j))))
        (jlCurry 2 Z η₀) +
      ContinuousAlternatingMap.wedgeApplyCLM (k := 3) (l := 4) v (jlC3 j (L (e j)))
        (jlCurry 3 Z (csymTh w₀ η₀))) = 0 :=
    Finset.sum_eq_zero fun j _ => jl_C hw η₀ (L (e j)) v Z j
  simp only [Finset.sum_add_distrib, jlCurry_apply] at hz
  rw [jl_t4 (csymTh w₀) L (η₀.curryLeft Z) v, jl_t4 (fderiv ℝ csymTh w₀ η₀) L (w₀.curryLeft Z) v,
    jl_t3 L ((csymTh w₀ η₀).curryLeft Z) v]
  linarith

end Existence
end EinsteinSmallDiameter
