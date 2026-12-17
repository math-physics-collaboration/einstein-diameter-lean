import EinsteinSmallDiameter.Existence.CoreVectorV
import EinsteinSmallDiameter.Existence.CoreStep1HarmForms
import EinsteinSmallDiameter.Existence.CoreStep1UAux

/-!
# `u_codiff_zero'` : `d*du = 0` for `(V, u)` in the kernel of `𝔻̂₀` (the Dirac lemma, (ii))

Same statement as `CoreStep1.u_codiff_zero` (which cannot import `CoreVectorV`);
consumers use `CoreStep1U.u_codiff_zero'`. Uses only the first component of `IsKernelDhat0`,
`CoreVectorV.lie_Theta` (lemma), and the pointwise `CoreStep1UAux.ptN_u`.
-/

open scoped ContDiff Manifold Topology RealInnerProductSpace
open Module TauCeti

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep1U

open G2 E7 CoreStep1HarmPt Construction CoreStep1Harm

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable (Y : CoreY)

set_option maxRecDepth 20000 in
/-- `μ(V,u) = d(ι_Vψ) + du ∧ φ_N` at a point (`μ = d(ι_Vψ + uφ)`, `dφ_N = 0`). -/
theorem muGen_atPoint (V : (p : E3 × Y.ah.Y) → TangentSpace 𝓘₇ p) (u : E3 × Y.ah.Y → ℝ)
    (hV : ContMDiff 𝓘₇ (𝓘(ℝ, E7)).tangent ∞
      (fun p => (⟨p, V p⟩ : TangentBundle 𝓘₇ (E3 × Y.ah.Y))))
    (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) (p : E3 × Y.ah.Y) :
    atPoint (k := 4) (muGen (phiN Y) V u) p =
      atPoint (k := 4) (TauCeti.mextDeriv
        (TauCeti.RoughForm.interior V (fun y => (Theta (phiN Y y) : Alt 4)))) p +
      (ContinuousAlternatingMap.wedge
        (atPoint (k := 1) (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ u)) p) (phiA Y p) : Alt 4) := by
  have hA : TauCeti.IsSmoothForm 𝓘₇ ∞
      (TauCeti.RoughForm.interior V (fun y => (Theta (phiN Y y) : Alt 4))) :=
    (CoreStep1Aux4.ThetaN_smooth' Y).interior hV
  have hB : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun y => u y • phiN Y y) :=
    (CoreStep1.phiN_smooth Y).fun_smul hu
  have h1 : muGen (phiN Y) V u = TauCeti.mextDeriv
      (TauCeti.RoughForm.interior V (fun y => (Theta (phiN Y y) : Alt 4)) + fun y => u y • phiN Y y) := rfl
  rw [h1, hA.of_le (by simp) |>.mextDeriv_add (hB.of_le (by simp))]
  have h2 := d_fun_smul_form Y hu (CoreStep1.phiN_smooth Y) (fun q => CoreStep1.phiN_closed Y q) p
  show _ + atPoint (k := 3 + 1) (TauCeti.mextDeriv (fun y => u y • phiN Y y)) p = _
  rw [h2]
  unfold castAlt
  rfl



/-- Under the first kernel equation, `d(ι_Vφ_N) ∧ φ_N = 4 ∗du` pointwise (`lie_Theta` and `ptN_u`). -/
theorem wedge_eq_star_du (V : (p : E3 × Y.ah.Y) → TangentSpace 𝓘₇ p) (u : E3 × Y.ah.Y → ℝ)
    (hV : ContMDiff 𝓘₇ (𝓘(ℝ, E7)).tangent ∞
      (fun p => (⟨p, V p⟩ : TangentBundle 𝓘₇ (E3 × Y.ah.Y))))
    (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) (hker : IsKernelDhat0 (phiN Y) V u) (q : E3 × Y.ah.Y) :
    (ContinuousAlternatingMap.wedge
      (atPoint (k := 3) (TauCeti.mextDeriv (TauCeti.RoughForm.interior V (phiN Y))) q) (phiA Y q) : Alt 6) =
      (4 : ℝ) • starφ (phiA Y q) one_add_six
        (atPoint (k := 1) (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ u)) q) := by
  refine CoreStep1UAux.ptN_u Y q _ _ (fun Z => ?_)
  have h := hker.1 q Z
  rw [muGen_atPoint Y V u hV hu q, CoreVectorV.lie_Theta Y V hV q] at h
  exact h

/-- **`u_codiff_zero` (the Dirac lemma, (ii)), identical statement to `CoreStep1.u_codiff_zero`.** For `(V,u)` in
the kernel of `𝔻̂₀`, `d*du = 0`. Proof: `4∗du = dβ ∧ φ_N` with `β = ι_Vφ_N`, and `dβ ∧ φ_N = d(β ∧ φ_N)` (`dφ_N = 0`), so
`d∗du = (1/4) d² (β ∧ φ_N) = 0`.
Depends on the lemma `CoreVectorV.lie_Theta`. -/
theorem u_codiff_zero' (V : (p : E3 × Y.ah.Y) → TangentSpace 𝓘₇ p) (u : E3 × Y.ah.Y → ℝ)
    (hV : ContMDiff 𝓘₇ (𝓘(ℝ, E7)).tangent ∞
      (fun p => (⟨p, V p⟩ : TangentBundle 𝓘₇ (E3 × Y.ah.Y))))
    (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) (hker : IsKernelDhat0 (phiN Y) V u) (p : E3 × Y.ah.Y) :
    codiff1 (phiN Y) (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ u)) p = 0 := by
  have hβ : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.interior V (phiN Y)) :=
    (CoreStep1.phiN_smooth Y).interior hV
  have hW : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.wedge
      (TauCeti.RoughForm.interior V (phiN Y)) (phiN Y) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 5) :=
    hβ.wedge (CoreStep1.phiN_smooth Y)
  have hg : (fun y => starφ (phiN Y y) one_add_six
      (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ u) y)) =
      (1 / 4 : ℝ) • TauCeti.mextDeriv (TauCeti.RoughForm.wedge
        (TauCeti.RoughForm.interior V (phiN Y)) (phiN Y) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 5) := by
    funext y
    have h := d_wedge_form Y hβ (CoreStep1.phiN_smooth Y) (fun q => CoreStep1.phiN_closed Y q) y
    have hs := wedge_eq_star_du Y V u hV hu hker y
    show _ = (1 / 4 : ℝ) • atPoint (k := 6) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge
        (TauCeti.RoughForm.interior V (phiN Y)) (phiN Y) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 5)) y
    rw [h]
    have hc : castAlt (show 2 + 1 + 3 = 2 + 3 + 1 by omega)
        (ContinuousAlternatingMap.wedge
          (atPoint (k := 2 + 1) (TauCeti.mextDeriv (TauCeti.RoughForm.interior V (phiN Y))) y)
          (atPoint (phiN Y) y)) =
        (ContinuousAlternatingMap.wedge
          (atPoint (k := 3) (TauCeti.mextDeriv (TauCeti.RoughForm.interior V (phiN Y))) y) (phiA Y y) : Alt 6) := by
      unfold castAlt
      rfl
    rw [hc, hs, smul_smul]
    norm_num
    rfl
  have hd0 : TauCeti.mextDeriv (fun y => starφ (phiN Y y) one_add_six
      (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ u) y)) =
      (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 7) := by
    rw [hg]
    have h2 := TauCeti.mextDeriv_smul (I := 𝓘₇) (M := E3 × Y.ah.Y) (F := ℝ) (1 / 4 : ℝ)
      (TauCeti.mextDeriv (TauCeti.RoughForm.wedge
        (TauCeti.RoughForm.interior V (phiN Y)) (phiN Y) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 5) :
        TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 6)
    have h3 := CoreHodgeNAuxA5.chna_dd_zero Y hW
    exact h2.trans ((congrArg (fun X => (1 / 4 : ℝ) • X) h3).trans (smul_zero _))
  have h7 : atPoint (k := 7) (TauCeti.mextDeriv (fun y => starφ (phiN Y y) one_add_six
      (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ u) y))) p = 0 := by
    exact congrArg (fun G => atPoint (k := 7) G p) hd0
  unfold codiff1
  rw [h7]
  erw [CorePi7.starφ_zero']
  simp

end CoreStep1U
end Existence
end EinsteinSmallDiameter
