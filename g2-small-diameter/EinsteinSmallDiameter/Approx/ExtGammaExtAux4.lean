import EinsteinSmallDiameter.Approx.ExtGammaExtAux3
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux3
import EinsteinSmallDiameter.Approx.ShellSplitAux2
import EinsteinSmallDiameter.Construction.NearPlaneDoubled2

/-!
# `ExtGammaExtAux4`: invariance of `φ_ext` (`phiExt_inv`)

`phiExt_inv_of_signs`: if a map `T` of `NX` with derivative `D` at `p` acts on the explicit coframe `iotaV` by signs `τ`,
on `Ah` and `θ_lin` by the sign `w` (`w² = 1`), lemmas `c_F − w_F` unchanged, and the sign pattern is compatible with `J₀`
(pairs `(1,6), (2,4), (3,5)`: sign `w`) and the four `V_F` (sign `1`), then `T^*φ_ext = φ_ext` at `p`.
Instantiated for `σ(n, X) = (n, −X)` and for `coreActNX g`.
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace ExtX4

open Construction Existence Nil Curv Construction.PrequantumCert EndDefs BulkTorsion X3b

theorem hv_T (P : Params) (Fm : Fam) (T : NX → NX) (p : NX) (D : NX →L[ℝ] NX) (τ : Fin 6 → ℝ)
    (h1 : ∀ u j, iotaV P (T p) (D u) j = τ j * iotaV P p u j) (c : Fin 6) (u : NX) :
    hv P Fm c (T p) (D u) = τ (psiPerm Fm c) * hv P Fm c p u := by
  unfold hv
  rw [h1]
  ring

theorem w2_T (P : Params) (Fm : Fam) (T : NX → NX) (p : NX) (D : NX →L[ℝ] NX) (τ : Fin 6 → ℝ)
    (h1 : ∀ u j, iotaV P (T p) (D u) j = τ j * iotaV P p u j) (a b : Fin 6) (u v : NX) :
    w2 P Fm (T p) a b (D u) (D v) = τ (psiPerm Fm a) * τ (psiPerm Fm b) * w2 P Fm p a b u v := by
  simp only [w2, hv_T P Fm T p D τ h1]
  ring

theorem w3_T (P : Params) (Fm : Fam) (T : NX → NX) (p : NX) (D : NX →L[ℝ] NX) (τ : Fin 6 → ℝ)
    (h1 : ∀ u j, iotaV P (T p) (D u) j = τ j * iotaV P p u j) (a b c : Fin 6) (u v w : NX) :
    w3 P Fm (T p) a b c (D u) (D v) (D w) =
      τ (psiPerm Fm a) * τ (psiPerm Fm b) * τ (psiPerm Fm c) * w3 P Fm p a b c u v w := by
  simp only [w3, w2_T P Fm T p D τ h1, hv_T P Fm T p D τ h1]
  ring

theorem phiExt_inv_of_signs (P : Params) (Fm : Fam) (Ah : NX → NX →L[ℝ] ℝ) (T : NX → NX) (p : NX)
    (D : NX →L[ℝ] NX) (τ : Fin 6 → ℝ) (w : ℝ) (hw : w * w = 1)
    (h1 : ∀ u j, iotaV P (T p) (D u) j = τ j * iotaV P p u j)
    (h2 : ∀ u, Ah (T p) (D u) = w * Ah p u)
    (h3 : ∀ u, thetaLinNX P (T p) ![D u] = w * thetaLinNX P p ![u])
    (h4 : ∀ F, cF P F (chartF P Fm (T p).1 (T p).2) - wA P Fm F (T p).2 =
      cF P F (chartF P Fm p.1 p.2) - wA P Fm F p.2)
    (hJ05 : τ (psiPerm Fm 0) * τ (psiPerm Fm 5) = w) (hJ13 : τ (psiPerm Fm 1) * τ (psiPerm Fm 3) = w)
    (hJ24 : τ (psiPerm Fm 2) * τ (psiPerm Fm 4) = w)
    (hV012 : τ (psiPerm Fm 0) * τ (psiPerm Fm 1) * τ (psiPerm Fm 2) = 1)
    (hV034 : τ (psiPerm Fm 0) * τ (psiPerm Fm 3) * τ (psiPerm Fm 4) = 1)
    (hV235 : τ (psiPerm Fm 2) * τ (psiPerm Fm 3) * τ (psiPerm Fm 5) = 1)
    (hV145 : τ (psiPerm Fm 1) * τ (psiPerm Fm 4) * τ (psiPerm Fm 5) = 1) :
    (phiExtNX P Fm Ah (T p)).compContinuousLinearMap D = phiExtNX P Fm Ah p := by
  have hj : ∀ u v : NX, j0v P Fm (T p) (D u) (D v) = w * j0v P Fm p u v := by
    intro u v
    simp only [j0v, w2_T P Fm T p D τ h1]
    rw [hJ05, hJ13, hJ24]
    ring
  ext v
  have e : (phiExtNX P Fm Ah (T p)).compContinuousLinearMap D v =
      phiExtNX P Fm Ah (T p) ![D (v 0), D (v 1), D (v 2)] := by
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i; fin_cases i <;> rfl
  have e2 : phiExtNX P Fm Ah p v = phiExtNX P Fm Ah p ![v 0, v 1, v 2] :=
    congrArg (fun x => phiExtNX P Fm Ah p x) (by funext i; fin_cases i <;> rfl)
  rw [e, e2, phiExt_eval, phiExt_eval]
  simp only [h2, h3, h4, hj, w3_T P Fm T p D τ h1, hV012, hV034, hV235, hV145]
  linear_combination
    ((Ah p (v 0) - thetaLinNX P p ![v 0]) * j0v P Fm p (v 1) (v 2) -
      (Ah p (v 1) - thetaLinNX P p ![v 1]) * j0v P Fm p (v 0) (v 2) +
      (Ah p (v 2) - thetaLinNX P p ![v 2]) * j0v P Fm p (v 0) (v 1)) * hw

/-- The linear part of `σ(n, X) = (n, −X)`. -/
noncomputable def sigmaCLM : NX →L[ℝ] NX :=
  (ContinuousLinearMap.fst ℝ E3 E3).prod (-(ContinuousLinearMap.snd ℝ E3 E3))

theorem nxSigma_eq : nxSigma = ⇑sigmaCLM := by
  funext p
  rfl

theorem fderiv_nxSigma (p : NX) : fderiv ℝ nxSigma p = sigmaCLM := by
  rw [nxSigma_eq]
  exact sigmaCLM.fderiv

/-- signs of `σ` on the six frame coefficients. -/
def tauSigma : Fin 6 → ℝ := ![1, 1, 1, -1, -1, -1]

theorem iotaV_sigma (P : Params) (p : NX) (u : NX) (j : Fin 6) :
    iotaV P (nxSigma p) (sigmaCLM u) j = tauSigma j * iotaV P p u j := by
  fin_cases j <;> simp [iotaV, tauSigma, nxSigma, sigmaCLM] <;> ring

theorem cF_chart_sigma (P : Params) (h23 : P.L2 = P.L3) (Fm F : Fam) (p : NX) :
    cF P F (chartF P Fm (nxSigma p).1 (nxSigma p).2) = cF P F (chartF P Fm p.1 p.2) := by
  obtain ⟨g, -, hg⟩ := exists_reflection P Fm
  have := aux2_cF_invariant P h23 F g.2 (chartF P Fm p.1 p.2)
  rw [hg] at this
  exact this

theorem phiExt_inv_sigma_X4 (P : Params) (h23 : P.L2 = P.L3) (Fm : Fam) (Ah : NX → NX →L[ℝ] ℝ)
    (hodd : ∀ p : NX, (Ah (nxSigma p)).comp (fderiv ℝ nxSigma p) = -Ah p) (p : NX) :
    (phiExtNX P Fm Ah (nxSigma p)).compContinuousLinearMap (fderiv ℝ nxSigma p) = phiExtNX P Fm Ah p := by
  rw [fderiv_nxSigma]
  refine phiExt_inv_of_signs P Fm Ah nxSigma p sigmaCLM tauSigma (-1) (by norm_num) (fun u j => iotaV_sigma P p u j)
    (fun u => ?_) (fun u => ?_) (fun F => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have := congrArg (fun L => L u) (hodd p)
    rw [fderiv_nxSigma] at this
    simpa using this
  · simp [thetaLinNX, lamNX, lamCoef, nxSigma, sigmaCLM]
    ring
  · rw [cF_chart_sigma P h23 Fm F p]
    simp [wA, nxSigma]
  all_goals cases Fm <;> simp [psiPerm, tauSigma]

/-- Data of the action of `g ∈ coreGroup` on `NX`: `coreActNX g = (coreN g n, M X)` with `M = diag(s4, s5, s6)`, and the
explicit affine form of `coreN g`. -/
theorem core_data (g : coreGroup) :
    ∃ (d1 d2 d3 : ℝ) (A M : E3 →L[ℝ] E3),
      (∀ n : E3, HasFDerivAt (coreN g.1) A n) ∧
      (∀ n : E3, coreN g.1 n 0 = d1 + s6 g.1 * n 0 + d2 * s5 g.1 * n 2) ∧
      (∀ n : E3, coreN g.1 n 1 = d2 + s4 g.1 * n 1) ∧ (∀ n : E3, coreN g.1 n 2 = d3 + s5 g.1 * n 2) ∧
      (∀ u : E3, A u = WithLp.toLp 2 ![s6 g.1 * u 0 + d2 * s5 g.1 * u 2, s4 g.1 * u 1, s5 g.1 * u 2]) ∧
      (∀ X : E3, M X = WithLp.toLp 2 ![s4 g.1 * X 0, s5 g.1 * X 1, s6 g.1 * X 2]) ∧
      (∀ p : NX, coreActNX g p = (coreN g.1 p.1, M p.2)) := by
  obtain ⟨d1, d2, d3, h0, h1, h2⟩ := cc_coreN_form g.2
  obtain ⟨d2', hd1, hd⟩ := cc_coreN_hasFDeriv g.2
  have e2 : d2' = d2 := by
    have a := hd1 0
    have b := h1 0
    simp at a b
    linarith
  subst e2
  refine ⟨d1, d2', d3, LinearMap.toContinuousLinearMap (ccA (s4 g.1) (s5 g.1) (s6 g.1) d2'),
    LinearMap.toContinuousLinearMap (mCore_def (s4 g.1) (s5 g.1) (s6 g.1)), hd, h0, h1, h2, fun u => rfl,
    fun X => rfl, fun p => ?_⟩
  refine Prod.ext rfl ?_
  show _ = WithLp.toLp 2 ![s4 g.1 * p.2 0, s5 g.1 * p.2 1, s6 g.1 * p.2 2]
  ext i
  fin_cases i <;> simp [coreActNX, xtOf, xOfXt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, rho_val, rhoMat] <;> ring

theorem chart_core (P : Params) (g : coreGroup) (M : E3 →L[ℝ] E3)
    (hM : ∀ X : E3, M X = WithLp.toLp 2 ![s4 g.1 * X 0, s5 g.1 * X 1, s6 g.1 * X 2]) (Fm : Fam) (n X : E3) :
    chartF P Fm (coreN g.1 n) (M X) = (Phi Fm * g.1 * (Phi Fm)⁻¹) (chartF P Fm n X) := by
  have h := stab_prodChart g.2 n (X 0 / P.L2) (X 1 / P.L3) (X 2 / P.LT)
  have h1 : ∀ y : H, (Phi Fm)⁻¹ (Phi Fm y) = y := fun y => by simp
  simp only [chartF, Equiv.Perm.mul_apply, h1, hM]
  rw [h]
  congr 2 <;> simp [mul_div_assoc]

/-- signs of `coreActNX g` on the six frame coefficients. -/
def tauCore (g : coreGroup) : Fin 6 → ℝ := ![s6 g.1, s4 g.1, s5 g.1, s4 g.1, s5 g.1, s6 g.1]

theorem iotaV_core (P : Params) (g : coreGroup) (d1 d2 d3 : ℝ) (A M : E3 →L[ℝ] E3)
    (hc1 : ∀ n : E3, coreN g.1 n 1 = d2 + s4 g.1 * n 1)
    (hAe : ∀ u : E3, A u = WithLp.toLp 2 ![s6 g.1 * u 0 + d2 * s5 g.1 * u 2, s4 g.1 * u 1, s5 g.1 * u 2])
    (hMe : ∀ X : E3, M X = WithLp.toLp 2 ![s4 g.1 * X 0, s5 g.1 * X 1, s6 g.1 * X 2])
    (h6 : s6 g.1 = s4 g.1 * s5 g.1) (p u : NX) (j : Fin 6) :
    iotaV P (coreN g.1 p.1, M p.2) (A u.1, M u.2) j = tauCore g j * iotaV P p u j := by
  have e1 := hc1 p.1
  fin_cases j
  · simp only [iotaV, tauCore, hAe, hMe, e1, h6]
    simp
    ring
  · simp only [iotaV, tauCore, hAe, hMe, e1, h6]
    simp
    ring
  · simp only [iotaV, tauCore, hAe, hMe, e1, h6]
    simp
    ring
  · simp only [iotaV, tauCore, hAe, hMe, e1, h6]
    simp
  · simp only [iotaV, tauCore, hAe, hMe, e1, h6]
    simp
  · simp only [iotaV, tauCore, hAe, hMe, e1, h6]
    simp
    ring

theorem thetaLin_apply (P : Params) (p u : NX) :
    thetaLinNX P p ![u] = Scales.mt P * ((-5 * p.2 2) * (P.LT * (u.1 0 - p.1 1 * u.1 2)) +
      (3 * p.2 0) * (P.L2 * u.1 1) - (3 * p.2 1) * (P.L3 * u.1 2)) := by
  simp [thetaLinNX, lamNX, lamCoef]

theorem thetaLin_core (P : Params) (g : coreGroup) (d2 : ℝ) (A M : E3 →L[ℝ] E3)
    (hc1 : ∀ n : E3, coreN g.1 n 1 = d2 + s4 g.1 * n 1)
    (hAe : ∀ u : E3, A u = WithLp.toLp 2 ![s6 g.1 * u 0 + d2 * s5 g.1 * u 2, s4 g.1 * u 1, s5 g.1 * u 2])
    (hMe : ∀ X : E3, M X = WithLp.toLp 2 ![s4 g.1 * X 0, s5 g.1 * X 1, s6 g.1 * X 2])
    (h6 : s6 g.1 = s4 g.1 * s5 g.1) (hs4 : s4 g.1 * s4 g.1 = 1) (hs5 : s5 g.1 * s5 g.1 = 1) (p u : NX) :
    thetaLinNX P (coreN g.1 p.1, M p.2) ![(A u.1, M u.2)] = thetaLinNX P p ![u] := by
  rw [thetaLin_apply, thetaLin_apply]
  simp only [hAe, hMe, hc1, h6, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination
    ((Scales.mt P * (-5 * p.2 2 * (P.LT * (u.1 0 - p.1 1 * u.1 2)))) * (s5 g.1 * s5 g.1) +
      Scales.mt P * (3 * p.2 0 * (P.L2 * u.1 1))) * hs4 +
    ((Scales.mt P * (-5 * p.2 2 * (P.LT * (u.1 0 - p.1 1 * u.1 2)))) -
      Scales.mt P * (3 * p.2 1 * (P.L3 * u.1 2))) * hs5

theorem norm_M_core (g : coreGroup) (M : E3 →L[ℝ] E3)
    (hMe : ∀ X : E3, M X = WithLp.toLp 2 ![s4 g.1 * X 0, s5 g.1 * X 1, s6 g.1 * X 2]) (X : E3) : ‖M X‖ = ‖X‖ := by
  obtain ⟨h4, h5, h6⟩ := core_signs g
  rw [hMe]
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  congr 1
  simp
  rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> simp [h4, h5, h6]

theorem phiExt_inv_core_X4 (P : Params) (h23 : P.L2 = P.L3) (Fm : Fam) (Ah : NX → NX →L[ℝ] ℝ) (g : coreGroup)
    (p : NX)
    (hequiv : (Ah (coreActNX g p)).comp (fderiv ℝ (coreActNX g) p) = Ah p) :
    (phiExtNX P Fm Ah (coreActNX g p)).compContinuousLinearMap (fderiv ℝ (coreActNX g) p) = phiExtNX P Fm Ah p := by
  obtain ⟨d1, d2, d3, A, M, hA, hc0, hc1, hc2, hAe, hMe, hT⟩ := core_data g
  obtain ⟨h4, h5, h6⟩ := core_signs g
  have hs4 : s4 g.1 * s4 g.1 = 1 := by rcases h4 with h4 | h4 <;> rw [h4] <;> norm_num
  have hs5 : s5 g.1 * s5 g.1 = 1 := by rcases h5 with h5 | h5 <;> rw [h5] <;> norm_num
  set D : NX →L[ℝ] NX := (A.comp (ContinuousLinearMap.fst ℝ E3 E3)).prod (M.comp (ContinuousLinearMap.snd ℝ E3 E3))
    with hD
  have hDeriv : HasFDerivAt (coreActNX g) D p := by
    have hTf : coreActNX g = fun q : NX => (coreN g.1 q.1, M q.2) := funext hT
    rw [hTf]
    exact ((hA p.1).comp p (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt).prodMk
      (M.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt)
  rw [hDeriv.fderiv] at hequiv ⊢
  have hDu : ∀ u : NX, D u = (A u.1, M u.2) := fun u => rfl
  have hTp : coreActNX g p = (coreN g.1 p.1, M p.2) := hT p
  refine phiExt_inv_of_signs P Fm Ah (coreActNX g) p D (tauCore g) 1 (by norm_num) (fun u j => ?_)
    (fun u => ?_) (fun u => ?_) (fun F => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hTp, hDu]
    exact iotaV_core P g d1 d2 d3 A M hc1 hAe hMe h6 p u j
  · have := congrArg (fun L => L u) hequiv
    simpa using this
  · rw [hTp, hDu, thetaLin_core P g d2 A M hc1 hAe hMe h6 hs4 hs5 p u, one_mul]
  · have e1 : cF P F (chartF P Fm (coreActNX g p).1 (coreActNX g p).2) = cF P F (chartF P Fm p.1 p.2) := by
      rw [hTp]
      simp only
      rw [chart_core P g M hMe Fm p.1 p.2]
      exact aux2_cF_invariant P h23 F (nearPlane_phiConj_mem (Nil.Pi_le_Pihat g.2.1) Fm) _
    have e2 : wA P Fm F (coreActNX g p).2 = wA P Fm F p.2 := by
      rw [hTp]
      simp only [wA]
      rw [norm_M_core g M hMe]
    rw [e1, e2]
  all_goals
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> cases Fm <;> simp [psiPerm, tauCore, h4, h5, h6]

theorem phiExt_inv_X4 (P : Params) (h23 : P.L2 = P.L3) (Fm : Fam) (Ah : NX → NX →L[ℝ] ℝ)
    (hodd : ∀ p : NX, (Ah (nxSigma p)).comp (fderiv ℝ nxSigma p) = -Ah p)
    (hequiv : ∀ (g : coreGroup) (p : NX), ‖p.2‖ < 3 * P.LT / 8 →
      (Ah (coreActNX g p)).comp (fderiv ℝ (coreActNX g) p) = Ah p) :
    NXInv (phiExtNX P Fm Ah) nxSigma {p : NX | ‖p.2‖ < 3 * P.LT / 8} ∧
      ∀ g : coreGroup, NXInv (phiExtNX P Fm Ah) (coreActNX g) {p : NX | ‖p.2‖ < 3 * P.LT / 8} :=
  ⟨fun p _ => phiExt_inv_sigma_X4 P h23 Fm Ah hodd p,
    fun g p hp => phiExt_inv_core_X4 P h23 Fm Ah g p (hequiv g p hp)⟩

end ExtX4
end Approx
end EinsteinSmallDiameter
