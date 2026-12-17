import EinsteinSmallDiameter.Existence.CoreStep1HarmForms

/-!
# `d(∗𝖲η)`, `d(∗𝖳η)` for `fN_codiff_zero'`
-/

open scoped ContDiff Manifold Topology
open Set

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep1Harm

open Construction G2 CoreStep1HarmPt

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable (Y : CoreY)

theorem star_opT_form (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) :
    (fun y => starφ (phiN Y y) (deg7 (show 3 + 4 = 7 from rfl)) (opTφ (phiN Y y) (η y))) =
      fun y => (starEta Y η + (-(7 / 9) : ℝ) • fTheta Y (CoreKernel.fN Y η) :
        TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4) y := by
  funext y
  refine (star_opTφ Y y (η y)).trans ?_
  have e1 : (7 / 9 * (inner3φ (phiN Y y) (η y) (phiN Y y) / 7) : ℝ) • Theta (phiN Y y) =
      (7 / 9 : ℝ) • (CoreKernel.fN Y η y • Theta (phiN Y y)) := by
    rw [smul_smul]; rfl
  rw [e1]
  simp only [Pi.add_apply, Pi.smul_apply, starEta_apply, fTheta_apply]
  ext v
  have hadd : ∀ a b : Alt 4, (a + b) v = a v + b v := fun a b => rfl
  refine Eq.trans ?_ (hadd _ _).symm
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hs : (((-(7 / 9) : ℝ) • CoreKernel.fN Y η y • Theta (phiN Y y) : Alt 4)) v =
      (-(7 / 9) : ℝ) * (CoreKernel.fN Y η y * Theta (phiN Y y) v) := rfl
  refine (sub_eq_add_neg _ _).trans (congrArg (_ + ·) ?_)
  exact (by ring : -(7 / 9 * (CoreKernel.fN Y η y * Theta (phiN Y y) v)) =
    (-(7 / 9) : ℝ) * (CoreKernel.fN Y η y * Theta (phiN Y y) v)).trans hs.symm


/-- `d(a•A + b•B) = a•dA + b•dB` for smooth forms. -/
theorem d_comb {k : ℕ} {A B : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (hA : TauCeti.IsSmoothForm 𝓘₇ ∞ A) (hB : TauCeti.IsSmoothForm 𝓘₇ ∞ B) (a b : ℝ) :
    TauCeti.mextDeriv (a • A + b • B) = a • TauCeti.mextDeriv A + b • TauCeti.mextDeriv B := by
  rw [TauCeti.IsSmoothForm.mextDeriv_add ((hA.smul a).of_le (by simp)) ((hB.smul b).of_le (by simp)),
    TauCeti.mextDeriv_smul, TauCeti.mextDeriv_smul]

theorem alg_dE {V : Type*} [AddCommGroup V] [Module ℝ V] (dE dfT dW : V)
    (h : (-1 : ℝ) • dE + (7 / 3 : ℝ) • dfT + (2 : ℝ) • dW = 0) :
    dE = (7 / 3 : ℝ) • dfT + (2 : ℝ) • dW := by
  linear_combination (norm := module) (-1 : ℝ) • h

/-- **Stage 2a.** From `d(∗𝖲η) = 0`: `d(∗η) = (7/3) df ∧ ψ + 2 dα ∧ φ`. -/
theorem dStarEta {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3} (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η)
    (hS : ∀ x, atPoint (k := 5) (TauCeti.mextDeriv
      (fun y => starφ (phiN Y y) three_add_four (opSφ (phiN Y y) (η y)))) x = 0) (p : E3 × Y.ah.Y) :
    atPoint (k := 5) (TauCeti.mextDeriv (starEta Y η)) p =
      (7 / 3 : ℝ) • (ContinuousAlternatingMap.wedge
        (atPoint (k := 1) (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ (CoreKernel.fN Y η))) p)
        (Theta (phiN Y p)) : Alt 5) +
      (2 : ℝ) • (ContinuousAlternatingMap.wedge (atPoint (k := 2) (TauCeti.mextDeriv (alphaF Y η)) p)
        (phiA Y p) : Alt 5) := by
  have hf := CoreStep1Aux4.fN_smooth' Y hη
  have hE : TauCeti.IsSmoothForm 𝓘₇ ∞ (starEta Y η) := CoreHodgeN.starN_smooth Y _ hη
  have hα := alphaF_smooth Y hη
  have hfT : TauCeti.IsSmoothForm 𝓘₇ ∞ (fTheta Y (CoreKernel.fN Y η)) :=
    (CoreStep1Aux4.ThetaN_smooth' Y).fun_smul hf
  have hW : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.wedge (alphaF Y η) (phiN Y) :
      TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4) := hα.wedge (CoreStep1.phiN_smooth Y)
  have hS' : (fun y => starφ (phiN Y y) three_add_four (opSφ (phiN Y y) (η y))) =
      ((-1 : ℝ) • (starEta Y η) + (7 / 3 : ℝ) • fTheta Y (CoreKernel.fN Y η)) +
        (2 : ℝ) • TauCeti.RoughForm.wedge (alphaF Y η) (phiN Y) := by
    refine (star_opS_form Y η).trans ?_
    funext y
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, neg_smul, one_smul]
  have hX := (hE.smul (-1 : ℝ)).add (hfT.smul (7 / 3 : ℝ))
  have hdS : TauCeti.mextDeriv (fun y => starφ (phiN Y y) three_add_four (opSφ (phiN Y y) (η y))) = 0 :=
    funext fun x => hS x
  rw [hS'] at hdS
  have hd1 := TauCeti.IsSmoothForm.mextDeriv_add (hX.of_le (by simp)) (((hW.smul (2 : ℝ))).of_le (by simp))
  have hd2 := d_comb Y hE hfT (-1) (7 / 3)
  have hd3 := TauCeti.mextDeriv_smul (I := 𝓘₇) (M := E3 × Y.ah.Y) (F := ℝ) (2 : ℝ)
    (TauCeti.RoughForm.wedge (alphaF Y η) (phiN Y) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4)
  have h0 := hd1.symm.trans hdS
  rw [hd2, hd3] at h0
  have h1 := congrFun h0 p
  have e1 : atPoint (k := 5) (TauCeti.mextDeriv (fTheta Y (CoreKernel.fN Y η))) p = _ :=
    d_fun_smul_Theta Y hf p
  have e2 : atPoint (k := 5) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge (alphaF Y η) (phiN Y)
      : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4)) p = _ := d_wedge_phiN Y hα p
  have h2 : (-1 : ℝ) • atPoint (k := 5) (TauCeti.mextDeriv (starEta Y η)) p +
      (7 / 3 : ℝ) • atPoint (k := 5) (TauCeti.mextDeriv (fTheta Y (CoreKernel.fN Y η))) p +
      (2 : ℝ) • atPoint (k := 5) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge (alphaF Y η) (phiN Y)
        : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4)) p = 0 := h1
  rw [e1, e2] at h2
  exact alg_dE (V := Alt 5) _ _ _ h2


theorem alg_dT {V : Type*} [AddCommGroup V] [Module ℝ V] (dT dE a b dfT : V)
    (hT : dT = (1 : ℝ) • dE + (-(7 / 9) : ℝ) • dfT) (hE : dE = (7 / 3 : ℝ) • a + (2 : ℝ) • b)
    (hf : dfT = a) : dT = (14 / 9 : ℝ) • a + (2 : ℝ) • b := by
  subst hf; subst hE; rw [hT]; module

/-- **Stage 2b.** `d(∗𝖳η) = (14/9) df ∧ ψ + 2 dα ∧ φ`. -/
theorem dStarT {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3} (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η)
    (hS : ∀ x, atPoint (k := 5) (TauCeti.mextDeriv
      (fun y => starφ (phiN Y y) three_add_four (opSφ (phiN Y y) (η y)))) x = 0) (p : E3 × Y.ah.Y) :
    atPoint (k := 5) (TauCeti.mextDeriv
      (fun y => starφ (phiN Y y) three_add_four (opTφ (phiN Y y) (η y)))) p =
      (14 / 9 : ℝ) • (ContinuousAlternatingMap.wedge
        (atPoint (k := 1) (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ (CoreKernel.fN Y η))) p)
        (Theta (phiN Y p)) : Alt 5) +
      (2 : ℝ) • (ContinuousAlternatingMap.wedge (atPoint (k := 2) (TauCeti.mextDeriv (alphaF Y η)) p)
        (phiA Y p) : Alt 5) := by
  have hf := CoreStep1Aux4.fN_smooth' Y hη
  have hE : TauCeti.IsSmoothForm 𝓘₇ ∞ (starEta Y η) := CoreHodgeN.starN_smooth Y _ hη
  have hfT : TauCeti.IsSmoothForm 𝓘₇ ∞ (fTheta Y (CoreKernel.fN Y η)) :=
    (CoreStep1Aux4.ThetaN_smooth' Y).fun_smul hf
  have hT' : (fun y => starφ (phiN Y y) three_add_four (opTφ (phiN Y y) (η y))) =
      (1 : ℝ) • starEta Y η + (-(7 / 9) : ℝ) • fTheta Y (CoreKernel.fN Y η) := by
    refine (star_opT_form Y η).trans ?_
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, one_smul]
  have h0 := congrArg (fun F => atPoint (k := 5) (TauCeti.mextDeriv F) p) hT'
  have h1 := d_comb Y hE hfT 1 (-(7 / 9))
  have e1 : atPoint (k := 5) (TauCeti.mextDeriv (fTheta Y (CoreKernel.fN Y η))) p = _ :=
    d_fun_smul_Theta Y hf p
  refine alg_dT (V := Alt 5) _ (atPoint (k := 5) (TauCeti.mextDeriv (starEta Y η)) p) _ _
    (atPoint (k := 5) (TauCeti.mextDeriv (fTheta Y (CoreKernel.fN Y η))) p) ?_
    (dStarEta Y hη hS p) e1
  exact (h0.trans (congrFun h1 p))

end CoreStep1Harm
end Existence
end EinsteinSmallDiameter
