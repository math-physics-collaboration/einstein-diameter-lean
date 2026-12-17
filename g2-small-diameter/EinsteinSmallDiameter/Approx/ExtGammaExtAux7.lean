import EinsteinSmallDiameter.Approx.ExtGammaExtAux6

/-!
# `ExtGammaExtAux7`: `split_identity`, the model side

* `endE_apply`: the coframe `e^{c+1}` of the product-frame lemma (`endE`) on a vector of `W` is `iotaV` at `(n, g_s Xt z)`.
* `endPhiA_eval`: `φ_A` on three vectors as a scalar expression in the same language as `phiExt_eval`.
* sign tables `j0v_perm`, `wA_table`: `Φ_F^*J₀ = J₀`, `Φ_F^*V_{F'} = V_{π_F F'}`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ExtX4

open Construction Existence Nil AHEndModel AHEndAux PcbPlus EndDefs BulkTorsion
open Models

theorem endDX_apply (P : Params) (a : Fin 3) (z : C2) (v : W) :
    endDX P a z ![v] = P.gs * fderiv ℝ Xt z v.2 a := by
  simp [endDX, sndForm]

theorem lamEnd_apply (P : Params) (i : Fin 3) (n : E3) (v : W) :
    lamEnd P i n ![v] = lamCoef P i n v.1 := by
  fin_cases i <;> simp [lamEnd, lamCoef, dnW, fstForm]

theorem endE_apply (P : Params) (c : Fin 6) (w : W) (v : W) :
    endE P c w.1 w.2 ![v] = iotaV P (ptX P w) (udX P w v) c := by
  fin_cases c
  · simp [endE, iotaV, ptX, udX, endDX_apply, lamEnd_apply, lamCoef, endX]
  · simp [endE, iotaV, ptX, udX, lamEnd_apply, lamCoef]
  · simp [endE, iotaV, ptX, udX, lamEnd_apply, lamCoef]
  · simp [endE, iotaV, ptX, udX, endDX_apply]
  · simp [endE, iotaV, ptX, udX, endDX_apply]
  · simp [endE, iotaV, ptX, udX, endDX_apply, lamEnd_apply, lamCoef, endX]
    ring

theorem j0v_perm (P : Params) (Fm : Fam) (p u v : NX) :
    j0v P Fm p u v = j0v P Fam.F0 p u v := by
  cases Fm <;> simp [j0v, w2, hv, psiSign, psiPerm] <;> ring

theorem V_table (P : Params) (Fm : Fam) (p u v w : NX) (V : ℝ) :
    ((if Fam.F0 = Fm then 1 else V) * ExtX4.w3 P Fm p 0 1 2 u v w +
      (if Fam.F3 = Fm then 1 else V) * ExtX4.w3 P Fm p 0 3 4 u v w +
      (if Fam.F1 = Fm then 1 else V) * ExtX4.w3 P Fm p 2 3 5 u v w +
      (if Fam.F2 = Fm then 1 else V) * ExtX4.w3 P Fm p 1 4 5 u v w) =
    ExtX4.w3 P Fam.F0 p 0 1 2 u v w + V * (ExtX4.w3 P Fam.F0 p 0 3 4 u v w + ExtX4.w3 P Fam.F0 p 2 3 5 u v w +
      ExtX4.w3 P Fam.F0 p 1 4 5 u v w) := by
  cases Fm <;> simp [ExtX4.w3, w2, hv, psiSign, psiPerm] <;> ring

theorem hv_F0 (P : Params) (c : Fin 6) (p u : NX) : hv P Fam.F0 c p u = iotaV P p u c := by
  fin_cases c <;> simp [hv, psiSign, psiPerm]

theorem endTheta_apply (z : C2) (v : W) : endTheta z ![v] = theta z v.2 := by
  simp [endTheta, sndForm, thetaCLM_apply]

theorem endThetaLin_apply (P : Params) (w v : W) :
    endThetaLin P w.1 w.2 ![v] = thetaLinNX P (ptX P w) ![udX P w v] := by
  rw [thetaLin_apply]
  simp [endThetaLin, lamEnd_apply, lamCoef, endX, ptX, udX]

theorem endPhiA_eval (P : Params) (w a b c : W) :
    endPhiA P w.1 w.2 ![a, b, c] =
      ((P.gs * theta w.2 a.2 + thetaLinNX P (ptX P w) ![udX P w a]) * j0v P Fam.F0 (ptX P w) (udX P w b) (udX P w c) -
        (P.gs * theta w.2 b.2 + thetaLinNX P (ptX P w) ![udX P w b]) * j0v P Fam.F0 (ptX P w) (udX P w a) (udX P w c) +
        (P.gs * theta w.2 c.2 + thetaLinNX P (ptX P w) ![udX P w c]) * j0v P Fam.F0 (ptX P w) (udX P w a) (udX P w b)) +
      (ExtX4.w3 P Fam.F0 (ptX P w) 0 1 2 (udX P w a) (udX P w b) (udX P w c) +
        endV w.2 * (ExtX4.w3 P Fam.F0 (ptX P w) 0 3 4 (udX P w a) (udX P w b) (udX P w c) +
          ExtX4.w3 P Fam.F0 (ptX P w) 2 3 5 (udX P w a) (udX P w b) (udX P w c) +
          ExtX4.w3 P Fam.F0 (ptX P w) 1 4 5 (udX P w a) (udX P w b) (udX P w c))) := by
  unfold endPhiA
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    wedge12_applyX4, endThetaA, endJ0, endE3, EndDefs.w3, w2, EndDefs.w2, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.wedge_apply_one_one, endE_apply, endTheta_apply,
    endThetaLin_apply]
  simp only [j0v, ExtX4.w3, ExtX4.w2, hv_F0]
  ring

end ExtX4
end Approx
end EinsteinSmallDiameter
