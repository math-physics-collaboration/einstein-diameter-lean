import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvDef
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxLapForm
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxPoly

open scoped ContDiff ComplexConjugate Matrix

/-!
# Algebraic form of the Riemann components and its perturbation (helper file for `coordRiem_close`)

`coordRiem_eq`: for `P` with differentiable coefficients, `det P ≠ 0` and differentiable first derivatives at `z`,
`coordRiem P z = RexF (P⁻¹) (∂P) (∂∂P)` (an expression in the inverse matrix and the first and second derivatives of `P`,
by `fderiv_inv_entry`); `near_RexF`: the expression `RexF` preserves the relation `Near` (polynomially bounded, exponentially close).
-/

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

/-- `d_i P_{ab}` as a function on `ℂ²`. -/
noncomputable def dAf (P : C2 → Fin 4 → Fin 4 → ℝ) (i a b : Fin 4) : C2 → ℝ := fun z => dP P z i a b
/-- `P⁻¹_{ab}` as a function on `ℂ²`. -/
noncomputable def qAf (P : C2 → Fin 4 → Fin 4 → ℝ) (a b : Fin 4) : C2 → ℝ := fun z => (Matrix.of (P z))⁻¹ a b
/-- `d_i d_j P_{ab}` as a function on `ℂ²`. -/
noncomputable def ddAf (P : C2 → Fin 4 → Fin 4 → ℝ) (i j a b : Fin 4) : C2 → ℝ :=
  fun z => fderiv ℝ (fun w => dP P w j a b) z (basis i)

/-- `D_{jkm} = d_j P_{km} + d_k P_{jm} - d_m P_{jk}`. -/
noncomputable def DtmF (d : Fin 4 → Fin 4 → Fin 4 → C2 → ℝ) (j k m : Fin 4) : C2 → ℝ :=
  fun z => d j k m z + d k j m z - d m j k z

/-- `Γ^l_{jk} = ½ ∑ q_{lm} D_{jkm}` as an expression in `q`, `d`. -/
noncomputable def GamF (q : Fin 4 → Fin 4 → C2 → ℝ) (d : Fin 4 → Fin 4 → Fin 4 → C2 → ℝ) (l j k : Fin 4) :
    C2 → ℝ := fun z => (1 / 2) * ∑ m, q l m z * DtmF d j k m z

/-- `∂_i Γ^l_{jk}` as an expression in `q`, `d`, `dd`. -/
noncomputable def dGamF (q : Fin 4 → Fin 4 → C2 → ℝ) (d : Fin 4 → Fin 4 → Fin 4 → C2 → ℝ)
    (dd : Fin 4 → Fin 4 → Fin 4 → Fin 4 → C2 → ℝ) (i l j k : Fin 4) : C2 → ℝ :=
  fun z => (1 / 2) * ∑ m, ((-∑ a, ∑ b, q l a z * d i a b z * q b m z) * DtmF d j k m z +
    q l m z * (dd i j k m z + dd i k j m z - dd i m j k z))

/-- The Riemann components as an expression in `q`, `d`, `dd`. -/
noncomputable def RexF (q : Fin 4 → Fin 4 → C2 → ℝ) (d : Fin 4 → Fin 4 → Fin 4 → C2 → ℝ)
    (dd : Fin 4 → Fin 4 → Fin 4 → Fin 4 → C2 → ℝ) (l k i j : Fin 4) : C2 → ℝ :=
  fun z => dGamF q d dd i l j k z - dGamF q d dd j l i k z +
    ∑ m, (GamF q d l i m z * GamF q d m j k z - GamF q d l j m z * GamF q d m i k z)

theorem coordGamma_eq (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) (l j k : Fin 4) :
    coordGamma P z l j k = GamF (qAf P) (dAf P) l j k z := by
  unfold coordGamma GamF DtmF qAf dAf
  rfl

/-- Derivative of the Christoffel symbols. -/
theorem fderiv_coordGamma (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2)
    (hPd : ∀ a b, DifferentiableAt ℝ (fun w => P w a b) z) (hu : IsUnit (Matrix.of (P z)).det)
    (hdd : ∀ j a b, DifferentiableAt ℝ (fun w => dP P w j a b) z) (l j k i : Fin 4) :
    fderiv ℝ (fun w => coordGamma P w l j k) z (basis i) =
      dGamF (qAf P) (dAf P) (ddAf P) i l j k z := by
  have hq : ∀ m, HasFDerivAt (fun w => (Matrix.of (P w))⁻¹ l m)
      (fderiv ℝ (fun w => (Matrix.of (P w))⁻¹ l m) z) z := fun m =>
    (differentiableAt_inv_entry P z hPd hu l m).hasFDerivAt
  have hD : ∀ m, HasFDerivAt (fun w => dP P w j k m + dP P w k j m - dP P w m j k)
      (fderiv ℝ (fun w => dP P w j k m) z + fderiv ℝ (fun w => dP P w k j m) z -
        fderiv ℝ (fun w => dP P w m j k) z) z := fun m =>
    (((hdd j k m).hasFDerivAt.add (hdd k j m).hasFDerivAt).sub (hdd m j k).hasFDerivAt)
  have hF : HasFDerivAt (fun w => (1 / 2 : ℝ) * ∑ m, (Matrix.of (P w))⁻¹ l m *
      (dP P w j k m + dP P w k j m - dP P w m j k))
      ((1 / 2 : ℝ) • ∑ m, ((Matrix.of (P z))⁻¹ l m • (fderiv ℝ (fun w => dP P w j k m) z +
        fderiv ℝ (fun w => dP P w k j m) z - fderiv ℝ (fun w => dP P w m j k) z) +
        (dP P z j k m + dP P z k j m - dP P z m j k) • fderiv ℝ (fun w => (Matrix.of (P w))⁻¹ l m) z)) z :=
    (HasFDerivAt.fun_sum fun m _ => (hq m).mul (hD m)).const_mul (1 / 2 : ℝ)
  have e : (fun w => coordGamma P w l j k) = fun w => (1 / 2 : ℝ) * ∑ m, (Matrix.of (P w))⁻¹ l m *
      (dP P w j k m + dP P w k j m - dP P w m j k) := rfl
  rw [e, hF.fderiv]
  simp only [smul_apply, sum_apply, add_apply,
    sub_apply, smul_eq_mul]
  unfold dGamF DtmF qAf dAf ddAf
  refine congrArg (fun t => (1 / 2 : ℝ) * t) (Finset.sum_congr rfl fun m _ => ?_)
  rw [fderiv_inv_entry P z hPd hu l m (basis i)]
  unfold dP
  ring

/-- The Riemann components as an algebraic expression. -/
theorem coordRiem_eq (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2)
    (hPd : ∀ a b, DifferentiableAt ℝ (fun w => P w a b) z) (hu : IsUnit (Matrix.of (P z)).det)
    (hdd : ∀ j a b, DifferentiableAt ℝ (fun w => dP P w j a b) z) (l k i j : Fin 4) :
    coordRiem P z l k i j = RexF (qAf P) (dAf P) (ddAf P) l k i j z := by
  unfold coordRiem
  rw [fderiv_coordGamma P z hPd hu hdd l j k i, fderiv_coordGamma P z hPd hu hdd l i k j]
  unfold RexF
  simp only [coordGamma_eq]

section NearSec
variable {c T : ℝ} (hc : 0 ≤ c) (hT : 1 ≤ T)
include hc hT

theorem near_DtmF {d d' : Fin 4 → Fin 4 → Fin 4 → C2 → ℝ} (hd : ∀ i a b, Near c T (d i a b) (d' i a b))
    (j k m : Fin 4) : Near c T (DtmF d j k m) (DtmF d' j k m) :=
  (((hd j k m).add hT (hd k j m)).sub hT (hd m j k))

theorem near_GamF {q q' : Fin 4 → Fin 4 → C2 → ℝ} {d d' : Fin 4 → Fin 4 → Fin 4 → C2 → ℝ}
    (hq : ∀ a b, Near c T (q a b) (q' a b)) (hd : ∀ i a b, Near c T (d i a b) (d' i a b)) (l j k : Fin 4) :
    Near c T (GamF q d l j k) (GamF q' d' l j k) :=
  (Near.const c T (1 / 2)).mul hc hT (Near.sum hc hT _ fun m _ => (hq l m).mul hc hT (near_DtmF hc hT hd j k m))

theorem near_dGamF {q q' : Fin 4 → Fin 4 → C2 → ℝ} {d d' : Fin 4 → Fin 4 → Fin 4 → C2 → ℝ}
    {dd dd' : Fin 4 → Fin 4 → Fin 4 → Fin 4 → C2 → ℝ}
    (hq : ∀ a b, Near c T (q a b) (q' a b)) (hd : ∀ i a b, Near c T (d i a b) (d' i a b))
    (hdd : ∀ i j a b, Near c T (dd i j a b) (dd' i j a b)) (i l j k : Fin 4) :
    Near c T (dGamF q d dd i l j k) (dGamF q' d' dd' i l j k) := by
  refine (Near.const c T (1 / 2)).mul hc hT (Near.sum hc hT _ fun m _ => ?_)
  have h1 : Near c T (fun z => ∑ a, ∑ b, q l a z * d i a b z * q b m z)
      (fun z => ∑ a, ∑ b, q' l a z * d' i a b z * q' b m z) :=
    Near.sum hc hT _ fun a _ => Near.sum hc hT _ fun b _ =>
      ((hq l a).mul hc hT (hd i a b)).mul hc hT (hq b m)
  have h2 := (h1.neg).mul hc hT (near_DtmF hc hT hd j k m)
  have h3 := (hq l m).mul hc hT ((((hdd i j k m).add hT (hdd i k j m)).sub hT (hdd i m j k)))
  exact h2.add hT h3

theorem near_RexF {q q' : Fin 4 → Fin 4 → C2 → ℝ} {d d' : Fin 4 → Fin 4 → Fin 4 → C2 → ℝ}
    {dd dd' : Fin 4 → Fin 4 → Fin 4 → Fin 4 → C2 → ℝ}
    (hq : ∀ a b, Near c T (q a b) (q' a b)) (hd : ∀ i a b, Near c T (d i a b) (d' i a b))
    (hdd : ∀ i j a b, Near c T (dd i j a b) (dd' i j a b)) (l k i j : Fin 4) :
    Near c T (RexF q d dd l k i j) (RexF q' d' dd' l k i j) := by
  have hg := near_GamF hc hT hq hd
  have hdg := near_dGamF hc hT hq hd hdd
  refine ((hdg i l j k).sub hT (hdg j l i k)).add hT (Near.sum hc hT _ fun m _ => ?_)
  exact (((hg l i m).mul hc hT (hg m j k)).sub hT ((hg l j m).mul hc hT (hg m i k)))

end NearSec

end EinsteinSmallDiameter.Construction.AHEndAux
