import EinsteinSmallDiameter.Approx.ExtGammaExtAux1
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry

/-!
# `ExtGammaExtAux2`: `phiExtNX` evaluated on vectors, and `phiExt_iota0`

`hv Fm c p u = e^{c+1}(D chartFE p u)` (explicit by `hatE_eq`), `w2`, `w3` the determinants of the 1-forms `hv`.
`phiExt_eval` : `phiExtNX P Fm Ah p ![u, v, w]` as an explicit scalar expression.
`phiExt_iota0_X4`: the proof of `ExtGammaLeaves.phiExt_iota0` (statement repeated here with the same hypotheses).
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace ExtX4

open Construction Existence Nil Curv EndDefs BulkTorsion

theorem wedge12_applyX4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E [⋀^Fin 1]→L[ℝ] ℝ)
    (ψ : E [⋀^Fin 2]→L[ℝ] ℝ) (v0 v1 v2 : E) :
    ContinuousAlternatingMap.wedge (k := 1) (l := 2) φ ψ ![v0, v1, v2] =
      φ ![v0] * ψ ![v1, v2] - φ ![v1] * ψ ![v0, v2] + φ ![v2] * ψ ![v0, v1] := by
  obtain ⟨a, rfl⟩ := (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).surjective φ
  have h := ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_apply_eq_wedge a ψ ![v0, v1, v2]
  have e : (![v0, v1, v2] ∘ Fin.cast (show 1 + 2 = 2 + 1 by omega)) = ![v0, v1, v2] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  rw [← h]
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ]
  have r1 : Fin.removeNth 1 ![v0, v1, v2] = ![v0, v2] := by funext i; fin_cases i <;> rfl
  have r2 : Fin.removeNth 2 ![v0, v1, v2] = ![v0, v1] := by funext i; fin_cases i <;> rfl
  rw [r1, r2]; ring

/-- `e^{c+1}(D chartFE p u)`, explicit. -/
noncomputable def hv (P : Params) (Fm : Fam) (c : Fin 6) (p u : NX) : ℝ :=
  psiSign Fm c * iotaV P p u (psiPerm Fm c)

noncomputable def w2 (P : Params) (Fm : Fam) (p : NX) (a b : Fin 6) (u v : NX) : ℝ :=
  hv P Fm a p u * hv P Fm b p v - hv P Fm a p v * hv P Fm b p u

noncomputable def w3 (P : Params) (Fm : Fam) (p : NX) (a b c : Fin 6) (u v w : NX) : ℝ :=
  hv P Fm a p u * w2 P Fm p b c v w - hv P Fm a p v * w2 P Fm p b c u w + hv P Fm a p w * w2 P Fm p b c u v

noncomputable def j0v (P : Params) (Fm : Fam) (p : NX) (u v : NX) : ℝ :=
  -w2 P Fm p 0 5 u v - w2 P Fm p 1 3 u v + w2 P Fm p 2 4 u v

theorem baseE_comp_apply (P : Params) (Fm : Fam) (c : Fin 6) (p u : NX) :
    ((baseE P c (chartF P Fm p.1 p.2)).compContinuousLinearMap (fderiv ℝ (chartFE P Fm) p)) ![u] = hv P Fm c p u := by
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, baseE, hv]
  rw [← hatE_eq]
  simp [Function.comp_def]

theorem pullB_baseE3_apply (P : Params) (Fm : Fam) (a b c : Fin 6) (p u v w : NX) :
    nxPullB P Fm (baseE3 P a b c) p ![u, v, w] = w3 P Fm p a b c u v w := by
  unfold nxPullB baseE3
  rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    ← ContinuousAlternatingMap.wedge_compContinuousLinearMap]
  rw [wedge12_applyX4]
  simp only [ContinuousAlternatingMap.wedge_apply_one_one, baseE_comp_apply, w3, w2]

theorem pull_wedge11_apply (P : Params) (Fm : Fam) (a b : Fin 6) (p u v : NX) :
    ((ContinuousAlternatingMap.wedge (k := 1) (l := 1) (baseE P a (chartF P Fm p.1 p.2))
      (baseE P b (chartF P Fm p.1 p.2))).compContinuousLinearMap (fderiv ℝ (chartFE P Fm) p)) ![u, v] =
      w2 P Fm p a b u v := by
  rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap]
  simp only [ContinuousAlternatingMap.wedge_apply_one_one, baseE_comp_apply, w2]

theorem pullB_baseJ0_apply (P : Params) (Fm : Fam) (p u v : NX) :
    nxPullB P Fm (baseJ0 P) p ![u, v] = j0v P Fm p u v := by
  unfold nxPullB baseJ0 j0v
  have h1 := pull_wedge11_apply P Fm 0 5 p u v
  have h2 := pull_wedge11_apply P Fm 1 3 p u v
  have h3 := pull_wedge11_apply P Fm 2 4 p u v
  rw [← h1, ← h2, ← h3]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply]

/-- `phiExtNX` evaluated on three vectors. -/
theorem phiExt_eval (P : Params) (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)) (p u v w : NX) :
    phiExtNX P Fm Ah p ![u, v, w] =
      ((Ah p u - thetaLinNX P p ![u]) * j0v P Fm p v w - (Ah p v - thetaLinNX P p ![v]) * j0v P Fm p u w +
        (Ah p w - thetaLinNX P p ![w]) * j0v P Fm p u v) +
      ((cF P Fam.F0 (chartF P Fm p.1 p.2) - wA P Fm Fam.F0 p.2) * w3 P Fm p 0 1 2 u v w +
        (cF P Fam.F3 (chartF P Fm p.1 p.2) - wA P Fm Fam.F3 p.2) * w3 P Fm p 0 3 4 u v w +
        (cF P Fam.F1 (chartF P Fm p.1 p.2) - wA P Fm Fam.F1 p.2) * w3 P Fm p 2 3 5 u v w +
        (cF P Fam.F2 (chartF P Fm p.1 p.2) - wA P Fm Fam.F2 p.2) * w3 P Fm p 1 4 5 u v w) := by
  have e0 : nxPullB P Fm (baseV P Fam.F0) = nxPullB P Fm (baseE3 P 0 1 2) := rfl
  have e3 : nxPullB P Fm (baseV P Fam.F3) = nxPullB P Fm (baseE3 P 0 3 4) := rfl
  have e1 : nxPullB P Fm (baseV P Fam.F1) = nxPullB P Fm (baseE3 P 2 3 5) := rfl
  have e2 : nxPullB P Fm (baseV P Fam.F2) = nxPullB P Fm (baseE3 P 1 4 5) := rfl
  unfold phiExtNX
  rw [ContinuousAlternatingMap.add_apply, wedge12_applyX4]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, e0, e3, e1, e2,
    pullB_baseE3_apply, pullB_baseJ0_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero]

theorem lam123NX_eval (P : Params) (p u v w : NX) :
    lam123NX P p ![u, v, w] = lamCoef P 0 p.1 u.1 * (lamCoef P 1 p.1 v.1 * lamCoef P 2 p.1 w.1 -
        lamCoef P 1 p.1 w.1 * lamCoef P 2 p.1 v.1) -
      lamCoef P 0 p.1 v.1 * (lamCoef P 1 p.1 u.1 * lamCoef P 2 p.1 w.1 - lamCoef P 1 p.1 w.1 * lamCoef P 2 p.1 u.1) +
      lamCoef P 0 p.1 w.1 * (lamCoef P 1 p.1 u.1 * lamCoef P 2 p.1 v.1 - lamCoef P 1 p.1 v.1 * lamCoef P 2 p.1 u.1) := by
  unfold lam123NX
  rw [wedge12_applyX4]
  simp [lamNX]

theorem chartF_zero (P : Params) (Fm : Fam) (n : E3) :
    chartF P Fm n 0 = Phi Fm ⟨n 0, n 1, n 2, 0, 0, 0⟩ := by
  simp [chartF, prodChart]

theorem phiExt_iota0_X4 (I : ConstructionInput) (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)) (n : E3) :
    (phiExtNX I.P Fm Ah (n, 0)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ E3 E3) =
      aCoreN I Fm n • (lam123NX I.P (n, 0)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ E3 E3) := by
  ext v
  have e : ∀ om : NX [⋀^Fin 3]→L[ℝ] ℝ, (om.compContinuousLinearMap (ContinuousLinearMap.inl ℝ E3 E3)) v =
      om ![((v 0, 0) : NX), (v 1, 0), (v 2, 0)] := by
    intro om
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i; fin_cases i <;> rfl
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, e, e, phiExt_eval, lam123NX_eval]
  have h0 := chartF_zero I.P Fm (n)
  unfold aCoreN
  cases Fm <;> simp [w3, w2, j0v, hv, iotaV, psiSign, psiPerm, thetaLinNX, lamNX, lamCoef, wA, h0] <;> (left; ring)

end ExtX4
end Approx
end EinsteinSmallDiameter
