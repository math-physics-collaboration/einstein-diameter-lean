import EinsteinSmallDiameter.Construction.Bulk
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic

/-!
# The left-invariant coframe `η¹, …, η⁶` of `H` and its pull-back to the bulk

`η¹ = dy¹ − y² dy³ − y⁴ dy⁵`, `η⁶ = dy⁶ − y² dy⁵ − y³ dy⁴`, `ηᵃ = dyᵃ` (`a = 2,…,5`), as rough
1-forms on the manifold `H` (tangent spaces are `E6 = ℝ⁶`, the chart being `toE6`). The scaled
coframe is `e¹ = L_T η¹`, `e⁶ = L_T η⁶`, `e² = L₂η²`, `e⁴ = L₂η⁴`, `e³ = L₃η³`, `e⁵ = L₃η⁵`. Its
pull-back to `BulkCover` (by `bulkProj`) together with `thetaCover` is the coframe `(θ, e^a)` used
on the bulk.
-/

open scoped ContDiff Manifold
open Topology

namespace EinsteinSmallDiameter.Construction

open EinsteinSmallDiameter.Nil

/-- The coordinate functionals `v ↦ vᵢ` on `ℝ⁶` (index `i = 0,…,5` for `y¹,…,y⁶`). -/
noncomputable abbrev dy (i : Fin 6) : E6 →L[ℝ] ℝ := EuclideanSpace.proj i

/-- The value of `η^{i+1}` at `y`, a linear functional on `T_yH = ℝ⁶`. -/
noncomputable def etaLin (y : H) : Fin 6 → (E6 →L[ℝ] ℝ)
  | 0 => dy 0 - y.y2 • dy 2 - y.y4 • dy 4
  | 5 => dy 5 - y.y2 • dy 4 - y.y3 • dy 3
  | i => dy i

/-- The left-invariant 1-forms `η¹, …, η⁶` of `H`, as rough forms. -/
noncomputable def eta (i : Fin 6) : TauCeti.RoughForm 𝓘(ℝ, E6) H ℝ 1 := fun y =>
  ContinuousAlternatingMap.ofSubsingleton ℝ E6 ℝ (0 : Fin 1) (etaLin y i)

/-- Helper for the coframe computations (single global chart `toE6`). -/
theorem extChartAt_toE6 (x : H) : (extChartAt 𝓘(ℝ, E6) x : H → E6) = toE6 := rfl

/-- Helper for the coframe computations (single global chart `toE6`). -/
theorem extChartAt_symm_toE6 (x : H) (z : E6) : (extChartAt 𝓘(ℝ, E6) x).symm z = toE6.symm z := by
  apply toE6.injective
  have : toE6 ((extChartAt 𝓘(ℝ, E6) x).symm z) = z := (extChartAt 𝓘(ℝ, E6) x).right_inv (by
    simp [extChartAt, chartAt])
  rw [this]; simp

/-- Helper for the coframe computations (single global chart `toE6`). -/
theorem inChartAt_toE6 {k : ℕ} (φ : TauCeti.RoughForm 𝓘(ℝ, E6) H ℝ k) (α : H) (z : E6) :
    φ.inChartAt α z = φ (toE6.symm z) := by
  set β := toE6.symm z with hβ
  have hz : z = extChartAt 𝓘(ℝ, E6) β β := by simp [hβ]
  have hα : extChartAt 𝓘(ℝ, E6) α = extChartAt 𝓘(ℝ, E6) β := rfl
  have hd : mfderivWithin 𝓘(ℝ, E6) 𝓘(ℝ, E6) (extChartAt 𝓘(ℝ, E6) α).symm (Set.range 𝓘(ℝ, E6)) z
      = ContinuousLinearMap.id ℝ _ := by
    rw [hα, hz]; exact mfderivWithin_range_extChartAt_symm
  ext v
  rw [TauCeti.RoughForm.inChartAt_apply, hd]
  have : (extChartAt 𝓘(ℝ, E6) α).symm z = β := extChartAt_symm_toE6 α z
  exact congrArg (fun x => φ x v) this

/-- Helper for the coframe computations (single global chart `toE6`). -/
theorem mextDeriv_toE6 {k : ℕ} (φ : TauCeti.RoughForm 𝓘(ℝ, E6) H ℝ k) (x : H) :
    TauCeti.mextDeriv φ x = extDeriv (fun z : E6 => φ (toE6.symm z)) (toE6 x) := by
  rw [TauCeti.mextDeriv_eq_extDeriv_inChartAt]
  have : φ.inChartAt x = fun z : E6 => φ (toE6.symm z) := funext fun z => inChartAt_toE6 φ x z
  rw [this]
  rfl

/-- Helper for the coframe computations (single global chart `toE6`). -/
theorem extDeriv_oneForm (L : E6 → (E6 →L[ℝ] ℝ)) (hL : Differentiable ℝ L) (z a b : E6) :
    extDeriv (fun z => ContinuousAlternatingMap.ofSubsingleton ℝ E6 ℝ (0 : Fin 1) (L z)) z ![a, b] =
      fderiv ℝ (fun z => L z b) z a - fderiv ℝ (fun z => L z a) z b := by
  have hd : DifferentiableAt ℝ (fun z => ContinuousAlternatingMap.ofSubsingleton ℝ E6 ℝ (0 : Fin 1) (L z)) z :=
    (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E6) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt).comp z (hL z) :)
  rw [extDeriv_apply hd, Fin.sum_univ_two]
  have h0 : (Fin.removeNth 0 ![a, b]) = ![b] := by
    ext i; fin_cases i; rfl
  have h1 : (Fin.removeNth 1 ![a, b]) = ![a] := by
    ext i; fin_cases i; rfl
  rw [h0, h1]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  simp [sub_eq_add_neg]

/-- Helper for the coframe computations (single global chart `toE6`). -/
theorem fderiv_coord (i : Fin 6) (z a : E6) : fderiv ℝ (fun z : E6 => z i) z a = a i :=
by
  have h := ((dy i).hasFDerivAt (x := z)).fderiv
  show fderiv ℝ ⇑(dy i) z a = _
  rw [h]; rfl

/-- Helper for the coframe computations (single global chart `toE6`). -/
theorem etaLin_zero_apply (z w : E6) : etaLin (toE6.symm z) 0 w = w 0 - z 1 * w 2 - z 3 * w 4 := by
  simp [etaLin, dy]

/-- Helper for the coframe computations (single global chart `toE6`). -/
theorem etaLin_five_apply (z w : E6) : etaLin (toE6.symm z) 5 w = w 5 - z 1 * w 4 - z 2 * w 3 := by
  simp [etaLin, dy]

/-- Helper for the coframe computations (single global chart `toE6`). -/
theorem etaLin_mid_apply (i : Fin 6) (h0 : i ≠ 0) (h5 : i ≠ 5) (y : H) : etaLin y i = dy i := by
  fin_cases i <;> simp_all [etaLin]

/-- Helper for the coframe computations (single global chart `toE6`). -/
theorem fderiv_zero (z a b : E6) :
    fderiv ℝ (fun z : E6 => etaLin (toE6.symm z) 0 b) z a = -(a 1 * b 2) - a 3 * b 4 := by
  have e : (fun z : E6 => etaLin (toE6.symm z) 0 b) = fun z : E6 => b 0 - z 1 * b 2 - z 3 * b 4 :=
    funext fun z => etaLin_zero_apply z b
  have h : HasFDerivAt (fun z : E6 => b 0 - z 1 * b 2 - z 3 * b 4) _ z :=
    ((hasFDerivAt_const (b 0) z).sub ((dy 1).hasFDerivAt.mul_const (b 2))).sub
      ((dy 3).hasFDerivAt.mul_const (b 4))
  rw [e, h.fderiv]
  simp [dy]
  ring

/-- Helper for the coframe computations (single global chart `toE6`). -/
theorem fderiv_five (z a b : E6) :
    fderiv ℝ (fun z : E6 => etaLin (toE6.symm z) 5 b) z a = -(a 1 * b 4) - a 2 * b 3 := by
  have e : (fun z : E6 => etaLin (toE6.symm z) 5 b) = fun z : E6 => b 5 - z 1 * b 4 - z 2 * b 3 :=
    funext fun z => etaLin_five_apply z b
  have h : HasFDerivAt (fun z : E6 => b 5 - z 1 * b 4 - z 2 * b 3) _ z :=
    ((hasFDerivAt_const (b 5) z).sub ((dy 1).hasFDerivAt.mul_const (b 4))).sub
      ((dy 2).hasFDerivAt.mul_const (b 3))
  rw [e, h.fderiv]
  simp [dy]
  ring

/-- Helper for the coframe computations (single global chart `toE6`). -/
theorem differentiable_etaLin (i : Fin 6) : Differentiable ℝ (fun z : E6 => etaLin (toE6.symm z) i) := by
  have hc : ∀ j : Fin 6, Differentiable ℝ (fun z : E6 => z j) := fun j => (dy j).differentiable
  fin_cases i
  · show Differentiable ℝ (fun z : E6 => dy 0 - z 1 • dy 2 - z 3 • dy 4)
    exact ((differentiable_const _).sub ((hc 1).smul (differentiable_const _))).sub
      ((hc 3).smul (differentiable_const _))
  · exact differentiable_const _
  · exact differentiable_const _
  · exact differentiable_const _
  · exact differentiable_const _
  · show Differentiable ℝ (fun z : E6 => dy 5 - z 1 • dy 4 - z 2 • dy 3)
    exact ((differentiable_const _).sub ((hc 1).smul (differentiable_const _))).sub
      ((hc 2).smul (differentiable_const _))

/-- Helper for the coframe computations (single global chart `toE6`). -/
theorem eta_structure_one_aux (x : H) (a b : E6) :
    TauCeti.mextDeriv (eta 0) x ![a, b] =
      (-(TauCeti.RoughForm.wedge (eta 1) (eta 2)) - TauCeti.RoughForm.wedge (eta 3) (eta 4)) x
        ![a, b] := by
  rw [mextDeriv_toE6]
  have := extDeriv_oneForm (fun z => etaLin (toE6.symm z) 0) (differentiable_etaLin 0) (toE6 x) a b
  refine this.trans ?_
  rw [fderiv_zero, fderiv_zero]
  simp only [Pi.sub_apply, Pi.neg_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.neg_apply]
  rw [TauCeti.RoughForm.wedge_apply_one_one (eta 1) (eta 2) x a b,
    TauCeti.RoughForm.wedge_apply_one_one (eta 3) (eta 4) x a b]
  simp [eta, etaLin, dy]
  change _ = b 1 * a 2 - a 1 * b 2 - (a 3 * b 4 - b 3 * a 4)
  ring

/-- Helper for the coframe computations (single global chart `toE6`). -/
theorem eta_structure_six_aux (x : H) (a b : E6) :
    TauCeti.mextDeriv (eta 5) x ![a, b] =
      (-(TauCeti.RoughForm.wedge (eta 1) (eta 4)) - TauCeti.RoughForm.wedge (eta 2) (eta 3)) x
        ![a, b] := by
  rw [mextDeriv_toE6]
  have := extDeriv_oneForm (fun z => etaLin (toE6.symm z) 5) (differentiable_etaLin 5) (toE6 x) a b
  refine this.trans ?_
  rw [fderiv_five, fderiv_five]
  simp only [Pi.sub_apply, Pi.neg_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.neg_apply]
  rw [TauCeti.RoughForm.wedge_apply_one_one (eta 1) (eta 4) x a b,
    TauCeti.RoughForm.wedge_apply_one_one (eta 2) (eta 3) x a b]
  simp [eta, etaLin, dy]
  change _ = b 1 * a 4 - a 1 * b 4 - (a 2 * b 3 - b 2 * a 3)
  ring

/-- Helper for the coframe computations (single global chart `toE6`). -/
theorem contDiff_etaLin (i : Fin 6) :
    ContDiff ℝ ∞ (fun z : E6 => etaLin (toE6.symm z) i) := by
  have hc : ∀ j : Fin 6, ContDiff ℝ ∞ (fun z : E6 => z j) := fun j => (dy j).contDiff
  fin_cases i
  · show ContDiff ℝ ∞ (fun z : E6 => dy 0 - z 1 • dy 2 - z 3 • dy 4)
    exact ((contDiff_const).sub ((hc 1).smul contDiff_const)).sub ((hc 3).smul contDiff_const)
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · show ContDiff ℝ ∞ (fun z : E6 => dy 5 - z 1 • dy 4 - z 2 • dy 3)
    exact ((contDiff_const).sub ((hc 1).smul contDiff_const)).sub ((hc 2).smul contDiff_const)

/-- The linear part of the left translation by `a`, in coordinates. -/
noncomputable def leftLin (a : H) : E6 →L[ℝ] E6 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![v 0 + a.y2 * v 2 + a.y4 * v 4, v 1, v 2, v 3, v 4,
        v 5 + a.y2 * v 4 + a.y3 * v 3]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }

/-- Helper for the coframe computations (single global chart `toE6`). -/
theorem leftLin_apply (a : H) (v : E6) :
    leftLin a v = WithLp.toLp 2 ![v 0 + a.y2 * v 2 + a.y4 * v 4, v 1, v 2, v 3, v 4,
        v 5 + a.y2 * v 4 + a.y3 * v 3] := rfl

/-- Helper for the coframe computations (single global chart `toE6`). -/
theorem toE6_mul (a z : H) : toE6 (a * z) = toE6 a + leftLin a (toE6 z) := by
  ext i; fin_cases i
  · show (a * z).y1 = a.y1 + (z.y1 + a.y2 * z.y3 + a.y4 * z.y5)
    simp only [H.mul_y1]; ring
  · show (a * z).y2 = a.y2 + z.y2
    simp only [H.mul_y2]
  · show (a * z).y3 = a.y3 + z.y3
    simp only [H.mul_y3]
  · show (a * z).y4 = a.y4 + z.y4
    simp only [H.mul_y4]
  · show (a * z).y5 = a.y5 + z.y5
    simp only [H.mul_y5]
  · show (a * z).y6 = a.y6 + (z.y6 + a.y2 * z.y5 + a.y3 * z.y4)
    simp only [H.mul_y6]; ring

/-- Helper for the coframe computations (single global chart `toE6`). -/
theorem mfderiv_left (a y : H) (v : E6) :
    mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (fun z : H => a * z) y v = leftLin a v := by
  have e : (fun z : H => a * z) = toE6.symm ∘ (fun w : E6 => toE6 a + leftLin a w) ∘ toE6 := by
    funext z
    apply toE6.injective
    simp [toE6_mul]
  have h1 : MDifferentiableAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) (toE6.symm : E6 → H)
      ((fun w : E6 => toE6 a + leftLin a w) (toE6 y)) :=
    (contMDiff_toE6_symm.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)) _
  have h2 : MDifferentiableAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) (fun w : E6 => toE6 a + leftLin a w) (toE6 y) :=
    ((contDiff_const.add (leftLin a).contDiff).contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)) _
  have h3 : MDifferentiableAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) (toE6 : H → E6) y :=
    (contMDiff_toE6.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)) _
  have hm : MDifferentiableAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) (fun z : H => a * z) y := by
    rw [e]
    exact h1.comp y (h2.comp y h3)
  rw [mfderiv, if_pos hm]
  have hw : (writtenInExtChartAt 𝓘(ℝ, E6) 𝓘(ℝ, E6) y (fun z : H => a * z) : E6 → E6) =
      fun w => toE6 a + leftLin a w := by
    funext w
    show toE6 (a * (extChartAt 𝓘(ℝ, E6) y).symm w) = toE6 a + leftLin a w
    rw [extChartAt_symm_toE6, toE6_mul]
    simp
  rw [hw]
  have hd : fderivWithin ℝ (fun w : E6 => toE6 a + leftLin a w) (Set.range 𝓘(ℝ, E6)) (toE6 y)
      = leftLin a := by
    rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
    exact ((leftLin a).hasFDerivAt.const_add (toE6 a)).fderiv
  exact congrArg (fun L : E6 →L[ℝ] E6 => L v) hd

/-- The forms `ηⁱ` are smooth.

Proof plan: in the single chart `toE6` (`IsOpenEmbedding.singletonChartedSpace_chartAt_eq`) the
form has affine coefficients in `y`; `TauCeti.isSmoothForm_def` reduces to smoothness of the
section of the trivial bundle; `ContDiff` of `y ↦ ofSubsingleton (etaLin y i)`
(`ContinuousLinearMap` combinations with polynomial coefficients, `contDiff_const`,
`ContDiff.smul`, the coordinate functions `toE6 y j`). -/
theorem eta_smooth (i : Fin 6) : TauCeti.IsSmoothForm 𝓘(ℝ, E6) ∞ (eta i) := by
  refine TauCeti.IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun x => ?_
  have : (eta i).inChartAt x = fun z : E6 => eta i (toE6.symm z) :=
    funext fun z => inChartAt_toE6 (eta i) x z
  rw [this]
  refine ContDiff.contDiffWithinAt ?_
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E6) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.contDiff.comp (contDiff_etaLin i)

/-- The forms `ηⁱ` are left-invariant: `L_a^* ηⁱ = ηⁱ`,
stated pointwise with the derivative of the left translation.

Proof plan: `L_a` is affine in the coordinates (`H.mul_y*`), its derivative in the chart is the
linear map `v ↦ (v¹ + a²v³ + a⁴v⁵, v², v³, v⁴, v⁵, v⁶ + a²v⁵ + a³v⁴)` (`mfderiv` in the single
chart, `contMDiff_toE6`, `HasFDerivAt` of an affine map); substitute in `etaLin` and `ring`. -/
theorem eta_leftInvariant (i : Fin 6) (a y : H) (v : E6) :
    eta i (a * y) ![mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (fun z : H => a * z) y v] = eta i y ![v] := by
  rw [mfderiv_left]
  show etaLin (a * y) i (leftLin a v) = etaLin y i v
  fin_cases i <;> simp [etaLin, dy, leftLin_apply, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5] <;> ring

/-- The structure equation `dη¹ = −η²∧η³ − η⁴∧η⁵`.

Proof plan: in the single chart, `η¹ = dy¹ − y²dy³ − y⁴dy⁵` has `d` equal to
`−dy²∧dy³ − dy⁴∧dy⁵`; Tau Ceti `mextDeriv` in a chart is the flat `extDeriv` of the chart
expression (`TauCeti.RoughForm.mextDerivWithin` definition, flat `extDeriv` lemmas for
`f • dy` with `extDeriv_smul`-type rules), and `RoughForm.wedge` of constant forms is the wedge of
covectors; compare on basis vectors (`ContinuousAlternatingMap.ext`, `Fin.cases`). -/
theorem eta_structure_one :
    TauCeti.mextDeriv (eta 0) =
      -(TauCeti.RoughForm.wedge (eta 1) (eta 2)) - TauCeti.RoughForm.wedge (eta 3) (eta 4) := by
  funext x
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  exact eta_structure_one_aux x (v 0) (v 1)

/-- The structure equation `dη⁶ = −η²∧η⁵ − η³∧η⁴`.
Same proof as `eta_structure_one`. -/
theorem eta_structure_six :
    TauCeti.mextDeriv (eta 5) =
      -(TauCeti.RoughForm.wedge (eta 1) (eta 4)) - TauCeti.RoughForm.wedge (eta 2) (eta 3) := by
  funext x
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  exact eta_structure_six_aux x (v 0) (v 1)

/-- `dηᵃ = 0` for `a = 2, …, 5`: `ηᵃ = d yᵃ` has
constant coefficients in the chart (`extDeriv` of a constant form vanishes). -/
theorem eta_structure_base (i : Fin 6) (h0 : i ≠ 0) (h5 : i ≠ 5) :
    TauCeti.mextDeriv (eta i) = 0 := by
  funext x
  rw [mextDeriv_toE6]
  have : (fun z : E6 => eta i (toE6.symm z)) =
      fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ E6 ℝ (0 : Fin 1) (dy i) := by
    funext z
    simp only [eta, etaLin_mid_apply i h0 h5]
    rfl
  rw [this, ContinuousAlternatingMap.extDeriv_const]
  rfl

/-- The scaled coframe `e¹ = L_T η¹`, `e² = L₂η²`, `e³ = L₃η³`, `e⁴ = L₂η⁴`, `e⁵ = L₃η⁵`,
`e⁶ = L_T η⁶`. -/
noncomputable def coframe (P : Params) (i : Fin 6) : TauCeti.RoughForm 𝓘(ℝ, E6) H ℝ 1 :=
  (![P.LT, P.L2, P.L3, P.L2, P.L3, P.LT] i) • eta i

/-- The coframe `e^a` pulled back to the bulk cover by `bulkProj` (interface). With
`thetaCover` it gives the coframe `(θ, e¹, …, e⁶)` on `BulkCover`. -/
noncomputable def coframeCover {P : Params} {F : TauCeti.SmoothForm 𝓘(ℝ, E6) HcircOpens ℝ 2}
    (D : BulkDatum P F) (i : Fin 6) : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover D) ℝ 1 :=
  TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E6) (bulkProj D) (coframe P i)

end EinsteinSmallDiameter.Construction
