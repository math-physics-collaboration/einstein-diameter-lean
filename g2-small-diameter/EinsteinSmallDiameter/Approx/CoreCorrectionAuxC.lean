import EinsteinSmallDiameter.Approx.CoreCorrectionAuxB

/-!
# Flat computations for `phi1Of_d`: `dλ¹ = dλ² = 0`, `dλ⁰ = −2m̃ λ¹∧λ²` on `ℝ³`.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence

variable (P : Params)

theorem cc_dE_closed (j : Fin 3) :
    TauCeti.mextDeriv (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, E3) (fun m : E3 ↦ m j))) = 0 := by
  have hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun m : E3 ↦ m j) :=
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff.contMDiff
  exact TauCeti.mextDeriv_mextDeriv_ofFunction (hf.of_le (by simp))

theorem cc_dlamN1 : TauCeti.mextDeriv (lamN P 1) = 0 := by
  have : lamN P 1 = P.L2 • TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, E3) (fun m : E3 ↦ m 1)) := by
    funext n; show P.L2 • dn 1 = P.L2 • _; rw [cc_dE]
  rw [this, TauCeti.mextDeriv_smul, cc_dE_closed, smul_zero]

theorem cc_dlamN2 : TauCeti.mextDeriv (lamN P 2) = 0 := by
  have : lamN P 2 = P.L3 • TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, E3) (fun m : E3 ↦ m 2)) := by
    funext n; show P.L3 • dn 2 = P.L3 • _; rw [cc_dE]
  rw [this, TauCeti.mextDeriv_smul, cc_dE_closed, smul_zero]

section Gen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem cc_mextDeriv_add {k : ℕ} {a b : TauCeti.RoughForm I M ℝ k}
    (ha : TauCeti.IsSmoothForm I ∞ a) (hb : TauCeti.IsSmoothForm I ∞ b) (x : M) :
    TauCeti.mextDeriv (fun y => a y + b y) x = TauCeti.mextDeriv a x + TauCeti.mextDeriv b x := by
  have hd1 := ((ha.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)
  have hd2 := ((hb.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)
  exact TauCeti.mextDeriv_add (φ := a) (η := b) (x := x) hd1 hd2

end Gen

theorem cc_dlamN0 : TauCeti.mextDeriv (lamN P 0) =
    (-2 * Scales.mt P) • (TauCeti.RoughForm.wedge (lamN P 1) (lamN P 2) : TauCeti.RoughForm 𝓘(ℝ, E3) E3 ℝ 2) := by
  have hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun m : E3 ↦ m 1) :=
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.contMDiff
  let A : TauCeti.RoughForm 𝓘(ℝ, E3) E3 ℝ 1 :=
    TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, E3) (fun m : E3 ↦ m 0))
  let D2 : TauCeti.RoughForm 𝓘(ℝ, E3) E3 ℝ 1 :=
    TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, E3) (fun m : E3 ↦ m 2))
  let B : TauCeti.RoughForm 𝓘(ℝ, E3) E3 ℝ 1 := fun n => n 1 • D2 n
  have hA : TauCeti.IsSmoothForm 𝓘(ℝ, E3) ∞ A := cc_dE_smooth 0
  have hD2 : TauCeti.IsSmoothForm 𝓘(ℝ, E3) ∞ D2 := cc_dE_smooth 2
  have hB : TauCeti.IsSmoothForm 𝓘(ℝ, E3) ∞ B := hD2.fun_smul hf
  have e : lamN P 0 = P.LT • (A + (-1 : ℝ) • B) := by
    funext n
    have hA' : A n = dn 0 := cc_dE 0 n
    have hD' : D2 n = dn 2 := cc_dE 2 n
    show P.LT • (dn 0 - n 1 • dn 2) = P.LT • (A n + (-1 : ℝ) • (n 1 • D2 n))
    rw [hA', hD']
    congr 1
    ext w
    simp only [dn, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    show (w 0 0 - n 1 * w 0 2) = (w 0 0 + (-1) * (n 1 * w 0 2))
    ring
  rw [e, TauCeti.mextDeriv_smul]
  funext n
  have hAc : TauCeti.mextDeriv A = 0 := cc_dE_closed 0
  have hD2c : TauCeti.mextDeriv D2 = 0 := cc_dE_closed 2
  have hadd : TauCeti.mextDeriv (A + (-1 : ℝ) • B) n =
      TauCeti.mextDeriv A n + TauCeti.mextDeriv ((-1 : ℝ) • B) n := cc_mextDeriv_add hA (hB.smul (-1 : ℝ)) n
  have hBd : ∀ (a b : E3), TauCeti.mextDeriv B n ![a, b] = a 1 * b 2 - b 1 * a 2 := by
    intro a b
    have hfd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun m : E3 ↦ m 1) n :=
      (hf.mdifferentiable (by simp)) n
    have hαd := hD2.contMDiff.mdifferentiableAt (by simp) (x := n)
    have := TauCeti.mextDeriv_fun_smul_apply (x := n) (f := fun m : E3 ↦ m 1) (α := D2) hfd hαd a b
    have h1 : TauCeti.mextDeriv B n ![a, b] = _ := this
    have hD' : D2 n = dn 2 := cc_dE 2 n
    have hd : fderiv ℝ (fun m : E3 => m 1) n = (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) :=
      (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).fderiv
    rw [h1, hD2c, hD', mvfderiv_eq_fderiv, hd]
    show a 1 * b 2 - b 1 * a 2 + n 1 * 0 = a 1 * b 2 - b 1 * a 2
    ring
  have hA0 : TauCeti.mextDeriv A n = 0 := by rw [hAc]; rfl
  have key : ∀ a b : E3, P.LT * (TauCeti.mextDeriv (A + (-1 : ℝ) • B) n ![a, b]) =
      (-2 * Scales.mt P) * (TauCeti.RoughForm.wedge (lamN P 1) (lamN P 2) n ![a, b]) := by
    intro a b
    have hB := hBd a b
    have hw : (TauCeti.RoughForm.wedge (lamN P 1) (lamN P 2) : TauCeti.RoughForm 𝓘(ℝ, E3) E3 ℝ 2) n ![a, b] =
        P.L2 * a 1 * (P.L3 * b 2) - P.L2 * b 1 * (P.L3 * a 2) := by
      show (ContinuousAlternatingMap.wedge (lamN P 1 n) (lamN P 2 n)) ![a, b] = _
      refine (ContinuousAlternatingMap.wedge_apply_one_one (lamN P 1 n) (lamN P 2 n) a b).trans ?_
      show P.L2 * a 1 * (P.L3 * b 2) - P.L2 * b 1 * (P.L3 * a 2) = _
      ring
    rw [hadd, TauCeti.mextDeriv_smul, hw]
    simp only [ContinuousAlternatingMap.add_apply, hA0, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    rw [hB]
    unfold Scales.mt
    have h2 := P.L2_pos
    have h3 := P.L3_pos
    field_simp
    ring
  ext v
  have hv : v = ![v 0, v 1] := by funext j; fin_cases j <;> rfl
  rw [hv]
  exact key (v 0) (v 1)

end Approx
end EinsteinSmallDiameter
