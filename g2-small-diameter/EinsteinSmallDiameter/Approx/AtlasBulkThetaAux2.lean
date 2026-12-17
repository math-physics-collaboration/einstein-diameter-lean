import EinsteinSmallDiameter.Approx.AtlasBulkThetaAux1
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-!
# Bulk atlas, fibre part: radial identity for `1`-forms with values in `Alt 1` (generic normed space)

For `α : E → Λ¹E*` of class `C¹` on an open star-shaped `U` with `α_y(y) = ℓ(y)` (`ℓ` a constant covector), one has
`α_x(ξ) = ℓ(ξ) + ∫₀¹ t · (dα)_{tx}(x, ξ) dt`, and `∫₀¹ t ι_x (dα)_{tx} dt = abtBeta (curryLeft) (dα) x`.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory intervalIntegral

namespace EinsteinSmallDiameter
namespace Approx

universe uE

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `curryLeft` as a continuous linear pairing `Alt 2 × E → Alt 1`. -/
noncomputable def abtIota : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1)).toContinuousLinearMap

theorem abtIota_apply (A : E [⋀^Fin 2]→L[ℝ] ℝ) (x ξ : E) : abtIota A x ![ξ] = A ![x, ξ] := by
  show (ContinuousAlternatingMap.curryLeft A x) ![ξ] = _
  rw [ContinuousAlternatingMap.curryLeft_apply_apply]

theorem abtIota_bound (A : E [⋀^Fin 2]→L[ℝ] ℝ) (x : E) : ‖abtIota A x‖ ≤ ‖A‖ * ‖x‖ := by
  have h1 : ‖(abtIota A : E →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ))‖ = ‖A‖ := ContinuousAlternatingMap.norm_curryLeft A
  calc ‖abtIota A x‖ ≤ ‖(abtIota A : E →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ))‖ * ‖x‖ := (abtIota A).le_opNorm x
    _ = ‖A‖ * ‖x‖ := by rw [h1]


/-- The antisymmetrised derivative of a `1`-form with values in `Alt 1`. -/
theorem abt_extDeriv_one {α : E → E [⋀^Fin 1]→L[ℝ] ℝ} {y : E} (h : DifferentiableAt ℝ α y) (x ξ : E) :
    extDeriv α y ![x, ξ] = fderiv ℝ α y x ![ξ] - fderiv ℝ α y ξ ![x] := by
  unfold extDeriv
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have e : Fin.removeNth 1 ![x, ξ] = ![x] := by ext i; fin_cases i; rfl
  simp [Fin.sum_univ_two]
  rw [e]
  ring


/-- **Radial identity.** -/
theorem abt_radial_alt {U : Set E} (hU : IsOpen U) (hstar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U)
    {α : E → E [⋀^Fin 1]→L[ℝ] ℝ} (hα : ContDiffOn ℝ 1 α U) (ℓ : E →L[ℝ] ℝ)
    (hrad : ∀ y ∈ U, α y ![y] = ℓ y) {x : E} (hx : x ∈ U) (ξ : E) :
    α x ![ξ] = ℓ ξ + ∫ t in (0 : ℝ)..1, t * extDeriv α (t • x) ![x, ξ] := by
  set e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1) with he
  have hes : ∀ (a : E [⋀^Fin 1]→L[ℝ] ℝ) (z : E), e.symm a z = a ![z] := fun a z => by
    have h := e.apply_symm_apply a
    conv_rhs => rw [← h]
    rfl
  set b : E → E →L[ℝ] ℝ := fun y => e.symm (α y) - ℓ with hb
  have hbc : ContDiffOn ℝ 1 b U :=
    (e.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hα).sub contDiffOn_const
  have hb0 : ∀ y ∈ U, b y y = 0 := fun y hy => by
    simp only [hb, ContinuousLinearMap.sub_apply]
    rw [show (e.symm (α y)) y = α y ![y] from hes _ _, hrad y hy]; ring
  have hfd : ∀ y ∈ U, fderiv ℝ b y = (e.symm.toContinuousLinearEquiv : _ →L[ℝ] _).comp (fderiv ℝ α y) := by
    intro y hy
    have hd : DifferentiableAt ℝ α y := (hα.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hy)
    have h1 : HasFDerivAt (fun y => e.symm (α y)) ((e.symm.toContinuousLinearEquiv : _ →L[ℝ] _).comp (fderiv ℝ α y)) y :=
      (e.symm.toContinuousLinearEquiv.hasFDerivAt).comp y hd.hasFDerivAt
    exact (h1.sub_const ℓ).fderiv
  have key := abt_radial hU hstar hbc hb0 hx ξ
  have hdf : ∀ y ∈ U, ∀ z w, abt_dform b y z w = extDeriv α y ![z, w] := by
    intro y hy z w
    have hd : DifferentiableAt ℝ α y := (hα.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hy)
    rw [abt_extDeriv_one hd]
    unfold abt_dform
    rw [hfd y hy]
    simp only [ContinuousLinearMap.comp_apply]
    show (e.symm (fderiv ℝ α y z)) w - (e.symm (fderiv ℝ α y w)) z = _
    rw [hes, hes]
  have hint : ∫ t in (0 : ℝ)..1, t * abt_dform b (t • x) x ξ = ∫ t in (0 : ℝ)..1, t * extDeriv α (t • x) ![x, ξ] := by
    refine integral_congr (fun t ht => ?_)
    rw [uIcc_of_le zero_le_one] at ht
    rw [hdf _ (hstar x hx t ht)]
  rw [hint] at key
  have : b x ξ = α x ![ξ] - ℓ ξ := by
    simp only [hb, ContinuousLinearMap.sub_apply]
    rw [show (e.symm (α x)) ξ = α x ![ξ] from hes _ _]
  linarith


/-- Evaluation of the radial integral on a vector. -/
theorem abtBeta_apply {U : Set E} (hstar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U)
    {G : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hG : ContinuousOn G U) {x : E} (hx : x ∈ U) (ξ : E) :
    (abtBeta abtIota G x) ![ξ] = ∫ t in (0 : ℝ)..1, t * G (t • x) ![x, ξ] := by
  set e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1) with he
  have hes : ∀ (a : E [⋀^Fin 1]→L[ℝ] ℝ) (z : E), e.symm a z = a ![z] := fun a z => by
    have h := e.apply_symm_apply a
    conv_rhs => rw [← h]
    rfl
  let L : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ ξ).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ∀ a, L a = a ![ξ] := fun a => hes a ξ
  have hmaps : MapsTo (fun t : ℝ => t • x) (Icc 0 1) U := fun t ht => hstar x hx t ht
  have hcont : ContinuousOn (fun t : ℝ => t • abtIota (G (t • x)) x) (Icc 0 1) := by
    have h1 : ContinuousOn (fun t : ℝ => G (t • x)) (Icc 0 1) :=
      hG.comp (continuous_id.smul continuous_const).continuousOn hmaps
    have h2 : ContinuousOn (fun t : ℝ => abtIota (G (t • x)) x) (Icc 0 1) :=
      ((ContinuousLinearMap.apply ℝ _ x).continuous.comp abtIota.continuous).comp_continuousOn h1
    exact continuousOn_id.smul h2
  have hii : IntervalIntegrable (fun t : ℝ => t • abtIota (G (t • x)) x) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  unfold abtBeta
  rw [← hL, ← ContinuousLinearMap.intervalIntegral_comp_comm L hii]
  refine integral_congr (fun t ht => ?_)
  simp only [hL]
  show (t • (abtIota (G (t • x)) x)) ![ξ] = _
  rw [ContinuousAlternatingMap.smul_apply, abtIota_apply, smul_eq_mul]

end Approx
end EinsteinSmallDiameter
