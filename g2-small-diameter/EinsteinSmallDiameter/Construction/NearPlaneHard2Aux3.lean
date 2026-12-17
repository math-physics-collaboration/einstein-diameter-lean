import EinsteinSmallDiameter.Construction.NearPlaneHard2Aux2

/-!
# Helpers of `NearPlaneHard2`: the model connection and `Xt` under an `SU(2)` lift `L` of `ρ(g)`
-/

open scoped ContDiff Manifold
open Topology ComplexConjugate
namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel

/-- the Hermitian form `⟨z, w⟩ = z̄₁w₁ + z̄₂w₂` -/
noncomputable def nph2Herm (z w : C2) : ℂ := conj z.1 * w.1 + conj z.2 * w.2

theorem nph2Herm_re (z w : C2) : (nph2Herm z w).re = (sqNorm (z + w) - sqNorm z - sqNorm w) / 2 := by
  simp only [nph2Herm, sqNorm, Complex.normSq_apply, Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem nph2Herm_I (z w : C2) : nph2Herm z (Complex.I • w) = Complex.I * nph2Herm z w := by
  simp only [nph2Herm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem nph2_theta_L (L : C2 →L[ℝ] C2) (hL1 : ∀ z, sqNorm (L z) = sqNorm z)
    (hL2 : ∀ z, L (Complex.I • z) = Complex.I • L z) (z w : C2) : theta (L z) (L w) = theta z w := by
  have hre : ∀ a b : C2, (nph2Herm (L a) (L b)).re = (nph2Herm a b).re := by
    intro a b
    rw [nph2Herm_re, nph2Herm_re, ← map_add, hL1, hL1, hL1]
  have him : ∀ a b : C2, (nph2Herm (L a) (L b)).im = (nph2Herm a b).im := by
    intro a b
    have h1 := hre a (Complex.I • b)
    rw [hL2, nph2Herm_I, nph2Herm_I] at h1
    simpa using h1
  unfold theta
  rw [hL1]
  have := him z w
  simp only [nph2Herm] at this
  rw [this]

theorem nph2_Xt_L' (g : coreGroup) (L : C2 →L[ℝ] C2)
    (hL4 : ∀ z, xh (L z) = Matrix.mulVec ((rho g : SO3) : Matrix (Fin 3) (Fin 3) ℝ) (xh z)) (z : C2) :
    Xt (L z) = nph2S g.1 (Xt z) := by
  have hrho : ((rho g : SO3) : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![s6 g.1, s4 g.1, s5 g.1] := rfl
  have h := hL4 z
  rw [hrho] at h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  simp only [Matrix.mulVec_diagonal] at e0 e1 e2
  rw [nph2S_apply]
  ext i
  fin_cases i
  · simp [Xt, e1]
  · simp [Xt, e2]
  · simp [Xt, e0]

theorem nph2_dXt_L (g : coreGroup) (L : C2 →L[ℝ] C2)
    (hL4 : ∀ z, xh (L z) = Matrix.mulVec ((rho g : SO3) : Matrix (Fin 3) (Fin 3) ℝ) (xh z)) (z w : C2) :
    fderiv ℝ Xt (L z) (L w) = nph2S g.1 (fderiv ℝ Xt z w) := by
  have h1 : HasFDerivAt (fun z' => Xt (L z')) ((fderiv ℝ Xt (L z)).comp L) z :=
    (npd_Xt_diff (L z)).hasFDerivAt.comp z L.hasFDerivAt
  have h2 : HasFDerivAt (fun z' => nph2S g.1 (Xt z')) ((nph2S g.1).comp (fderiv ℝ Xt z)) z :=
    (nph2S g.1).hasFDerivAt.comp z (npd_Xt_diff z).hasFDerivAt
  have e : (fun z' => Xt (L z')) = fun z' => nph2S g.1 (Xt z') := funext (nph2_Xt_L' g L hL4)
  rw [e] at h1
  have := congrArg (fun T => T w) (h1.unique h2)
  simpa using this

end EinsteinSmallDiameter.Construction.PrequantumCert
