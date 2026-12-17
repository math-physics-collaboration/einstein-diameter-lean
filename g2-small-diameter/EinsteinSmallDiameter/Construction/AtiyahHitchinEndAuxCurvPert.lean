import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvG
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxClose
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvF
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvD2

open scoped ContDiff ComplexConjugate Matrix

/-!
# Perturbation of the Riemann components (helper file for `coordRiem_close`)

`riem_perturb`: if `P` is `C²` on `t > T0`, and `P`, `∂P`, `∂∂P` are exponentially close to the model's, then
`coordRiem P - coordRiem GTN` is exponentially small for `t > T1` (`inv_near_of_close` is the `P⁻¹` part of `lap_perturb`;
the algebraic expression is `RexF`, see `AuxCurvF`).
-/

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

/-- The inverse of `P` is polynomially bounded and exponentially close to `GTN⁻¹` (extracted from `lap_perturb`). -/
theorem inv_near_of_close {c T0 : ℝ} (hc : 0 < c) (hT0 : 3 ≤ T0) (P : C2 → Fin 4 → Fin 4 → ℝ)
    (hE0 : ∀ a b, ExpS c T0 (fun z => P z a b - GTN z a b)) :
    ∃ T1, T0 ≤ T1 ∧ (∀ z, T1 < sqNorm z → 0 < (Matrix.of (P z)).det) ∧
      ∀ a b, Near c T1 (qAf P a b) (qAf GTN a b) := by
  have hT1 : (1:ℝ) ≤ T0 := by linarith
  have hc0 : 0 ≤ c := hc.le
  -- bounding functions
  set gF : C2 → ℝ := fun z => ∑ a : Fin 4, ∑ b : Fin 4, |(Matrix.of (GTN z))⁻¹ a b| with hgF
  set eF : C2 → ℝ := fun z => ∑ a : Fin 4, ∑ b : Fin 4, |P z a b - GTN z a b| with heF
  have hgP : PolyB T0 gF := PolyB.sum hT1 _ fun a _ => PolyB.sum hT1 _ fun b _ => (PolyB.ginv hT0 a b).abs
  have heE : ExpS c T0 eF := ExpS.sum hT1 _ fun a _ => ExpS.sum hT1 _ fun b _ => (hE0 a b).abs
  have hφ : ExpS c T0 (fun z => 16 * gF z * eF z) :=
    (((PolyB.const T0 16).mul hgP).mul_expS heE)
  obtain ⟨T1, hT1le, hsmall⟩ := hφ.small hc hT1 (δ := 1 / 2) (by norm_num)
  have hT1' : (1:ℝ) ≤ T1 := le_trans hT1 hT1le
  -- the pointwise facts for t > T1
  have hdetB : ∀ z, T1 < sqNorm z → 0 < (Matrix.of (GTN z)).det := fun z hz => by
    rw [GTN_det z (by linarith)]
    have : sqNorm z - 2 ≠ 0 := by linarith
    positivity
  have hsm : ∀ z, T1 < sqNorm z → 16 * gF z * eF z ≤ 1 / 2 := fun z hz => by
    have := hsmall z hz
    exact (le_abs_self _).trans this
  have hdetA : ∀ z, T1 < sqNorm z → 0 < (Matrix.of (P z)).det := by
    intro z hz
    have := det_add_pos (Matrix.of (GTN z)) (Matrix.of fun a b => P z a b - GTN z a b) (gF z) (eF z)
      (hdetB z hz) (fun a b => entry_le_sum (fun a b => (Matrix.of (GTN z))⁻¹ a b) a b)
      (fun a b => entry_le_sum (fun a b => P z a b - GTN z a b) a b) (hsm z hz)
    convert this using 2
    ext a b; simp
  have hinvA : ∀ z, T1 < sqNorm z → ∀ a b, |(Matrix.of (P z))⁻¹ a b| ≤ 2 * gF z := by
    intro z hz a b
    have := inv_add_entry_le (Matrix.of (GTN z)) (Matrix.of fun a b => P z a b - GTN z a b) (gF z) (eF z)
      (isUnit_iff_ne_zero.2 (hdetB z hz).ne')
      (fun a b => entry_le_sum (fun a b => (Matrix.of (GTN z))⁻¹ a b) a b)
      (fun a b => entry_le_sum (fun a b => P z a b - GTN z a b) a b) (hsm z hz) a b
    have e : Matrix.of (GTN z) + Matrix.of (fun a b => P z a b - GTN z a b) = Matrix.of (P z) := by
      ext a b; simp
    rwa [e] at this
  have hgT : PolyB T0 gF := hgP
  set qA : Fin 4 → Fin 4 → C2 → ℝ := fun a b z => (Matrix.of (P z))⁻¹ a b with hqAdef
  set qB : Fin 4 → Fin 4 → C2 → ℝ := fun a b z => (Matrix.of (GTN z))⁻¹ a b with hqBdef
  have hqA : ∀ a b, PolyB T1 (qA a b) := by
    intro a b
    obtain ⟨C, N, hC⟩ := hgT
    refine ⟨2 * C, N, fun z hz => ?_⟩
    have h1 := hinvA z hz a b
    have h2 : gF z ≤ C * (2 * sqNorm z) ^ N := (le_abs_self _).trans (hC z (lt_of_le_of_lt hT1le hz))
    show |(Matrix.of (P z))⁻¹ a b| ≤ _
    linarith
  have hqB : ∀ a b, PolyB T1 (qB a b) := fun a b => (PolyB.ginv hT0 a b).mono hT1le
  have hqdiff : ∀ a b, ExpS c T1 (fun z => qA a b z - qB a b z) := by
    intro a b
    have hterm : ∀ k l, ExpS c T1 (fun z => (qA a k z * qB l b z) * (P z k l - GTN z k l)) := fun k l =>
      ((hqA a k).mul (hqB l b)).mul_expS ((hE0 k l).mono hT1le)
    have hsum : ExpS c T1 (fun z => -∑ k : Fin 4, ∑ l : Fin 4, (qA a k z * qB l b z) * (P z k l - GTN z k l)) :=
      (ExpS.sum hT1' _ fun k _ => ExpS.sum hT1' _ fun l _ => hterm k l).neg
    refine ExpS.congr (fun z hz => ?_) hsum
    have hid := inv_add_sub_inv (Matrix.of (GTN z)) (Matrix.of fun a b => P z a b - GTN z a b)
      (isUnit_iff_ne_zero.2 (hdetB z hz).ne') (by
        have e : Matrix.of (GTN z) + Matrix.of (fun a b => P z a b - GTN z a b) = Matrix.of (P z) := by
          ext a b; simp
        rw [e]; exact isUnit_iff_ne_zero.2 (hdetA z hz).ne')
    have e : Matrix.of (GTN z) + Matrix.of (fun a b => P z a b - GTN z a b) = Matrix.of (P z) := by
      ext a b; simp
    rw [e] at hid
    have := congrFun (congrFun hid a) b
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply] at this
    have e2 : ∑ l, (∑ k, (Matrix.of (P z))⁻¹ a k * (Matrix.of fun a b => P z a b - GTN z a b) k l) *
        (Matrix.of (GTN z))⁻¹ l b = ∑ k, ∑ l, ((Matrix.of (P z))⁻¹ a k * (Matrix.of (GTN z))⁻¹ l b) *
          (P z k l - GTN z k l) := by
      simp only [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [Matrix.of_apply]; ring
    have goal_eq : (Matrix.of (P z))⁻¹ a b - (Matrix.of (GTN z))⁻¹ a b = -∑ k : Fin 4, ∑ l : Fin 4,
        ((Matrix.of (P z))⁻¹ a k * (Matrix.of (GTN z))⁻¹ l b) * (P z k l - GTN z k l) := by
      rw [← e2]; exact this
    exact goal_eq.symm
  have hqnear : ∀ a b, Near c T1 (qA a b) (qB a b) := fun a b => ⟨hqA a b, hqB a b, hqdiff a b⟩
  exact ⟨T1, hT1le, hdetA, fun a b => hqnear a b⟩


/-- **Perturbation of the Riemann components.** -/
theorem riem_perturb {c T0 : ℝ} (hc : 0 < c) (hT0 : 3 ≤ T0) (P : C2 → Fin 4 → Fin 4 → ℝ)
    (hPs : ∀ z, T0 < sqNorm z → ∀ a b, ContDiffAt ℝ 2 (fun w => P w a b) z)
    (hE0 : ∀ a b, ExpS c T0 (fun z => P z a b - GTN z a b))
    (hE1 : ∀ i a b, ExpS c T0 (fun z => dAf P i a b z - dAf GTN i a b z))
    (hE2 : ∀ i j a b, ExpS c T0 (fun z => ddAf P i j a b z - ddAf GTN i j a b z)) :
    ∃ T1, T0 ≤ T1 ∧ ∀ l k i j, ExpS c T1 (fun z => coordRiem P z l k i j - coordRiem GTN z l k i j) := by
  obtain ⟨T1, hT1le, hdetP, hqnear⟩ := inv_near_of_close hc hT0 P hE0
  have hT1 : (1:ℝ) ≤ T0 := by linarith
  have hT1' : (1:ℝ) ≤ T1 := le_trans hT1 hT1le
  have hc0 : 0 ≤ c := hc.le
  refine ⟨T1, hT1le, fun l k i j => ?_⟩
  have hdnear : ∀ i a b, Near c T1 (dAf P i a b) (dAf GTN i a b) := by
    intro i a b
    have hB : PolyB T1 (dAf GTN i a b) := ((DPoly.gtn hT0 a b).2.2 i).mono hT1le
    have hD : ExpS c T1 (fun z => dAf P i a b z - dAf GTN i a b z) := (hE1 i a b).mono hT1le
    refine ⟨?_, hB, hD⟩
    refine PolyB.congr (φ := fun z => dAf GTN i a b z + (dAf P i a b z - dAf GTN i a b z)) (fun z hz => by ring)
      (hB.add hT1' (hD.toPoly hc0))
  have hddnear : ∀ i j a b, Near c T1 (ddAf P i j a b) (ddAf GTN i j a b) := by
    intro i j a b
    have hB : PolyB T1 (ddAf GTN i j a b) := (((DPoly2.gtn hT0 a b).2.2 j).2.2 i).mono hT1le
    have hD : ExpS c T1 (fun z => ddAf P i j a b z - ddAf GTN i j a b z) := (hE2 i j a b).mono hT1le
    refine ⟨?_, hB, hD⟩
    refine PolyB.congr (φ := fun z => ddAf GTN i j a b z + (ddAf P i j a b z - ddAf GTN i j a b z))
      (fun z hz => by ring) (hB.add hT1' (hD.toPoly hc0))
  have key := near_RexF hc0 hT1' hqnear hdnear hddnear l k i j
  refine ExpS.congr (fun z hz => ?_) key.2.2
  have hz0 : T0 < sqNorm z := lt_of_le_of_lt hT1le hz
  have hz2 : 2 < sqNorm z := by linarith
  have eP := coordRiem_eq P z (fun a b => (hPs z hz0 a b).differentiableAt (by norm_num))
    (isUnit_iff_ne_zero.2 (hdetP z hz).ne')
    (fun j a b => (((hPs z hz0 a b).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const (basis j))) l k i j
  have hdetG : 0 < (Matrix.of (GTN z)).det := by
    rw [GTN_det z hz2]
    have : sqNorm z - 2 ≠ 0 := by linarith
    positivity
  have eG := coordRiem_eq GTN z (fun a b => (GTN_contDiffAt z hz2 a b).differentiableAt (by simp))
    (isUnit_iff_ne_zero.2 hdetG.ne')
    (fun j a b => (((GTN_contDiffAt z hz2 a b).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const (basis j))) l k i j
  rw [eP, eG]

end EinsteinSmallDiameter.Construction.AHEndAux
