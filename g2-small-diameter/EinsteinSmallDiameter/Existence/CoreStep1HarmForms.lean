import EinsteinSmallDiameter.Existence.CoreStep1HarmFrame
import EinsteinSmallDiameter.Existence.CoreHodgeN

/-!
# Smoothness of `alpha` and the Leibniz lemmas for `fN_codiff_zero'`
-/

open scoped ContDiff Manifold Topology
open Set

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep1Harm

open Construction G2 CoreStep1HarmPt

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable (Y : CoreY)

/-- The 6-form field `η ∧ φ_N`. -/
noncomputable def wedgePhi (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) :
    TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 6 :=
  fun p => (ContinuousAlternatingMap.wedge (η p) (phiA Y p) : Alt 6)

theorem wedgePhi_smooth {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3}
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) : TauCeti.IsSmoothForm 𝓘₇ ∞ (wedgePhi Y η) :=
  hη.wedge (CoreStep1.phiN_smooth Y)

/-- The 1-form field `α(η) = -(1/4) ∗_N(η ∧ φ_N)` (so `∗π₇η = α ∧ φ_N`). -/
noncomputable def alphaF (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) :
    TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1 :=
  (-(1 / 4 : ℝ)) • CoreHodgeN.starN Y (k := 6) (l := 1) (deg7 (show 6 + 1 = 7 from rfl)) (wedgePhi Y η)

theorem alphaF_apply (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) (p : E3 × Y.ah.Y) :
    alphaF Y η p = alphaPt Y p (η p) := rfl

/-- **Stage 1.** `α(η)` is a smooth 1-form (`starN_smooth` for the Hodge star of `g_{φ_N}`). -/
theorem alphaF_smooth {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3}
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) : TauCeti.IsSmoothForm 𝓘₇ ∞ (alphaF Y η) :=
  (CoreHodgeN.starN_smooth Y _ (wedgePhi_smooth Y hη)).smul _

/-- Leibniz for a smooth `k`-form times a form with `dψ = 0` at a point (generic degrees). -/
theorem d_wedge_closed_right {k l : ℕ} {φ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    {ψ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ l} (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hψ : TauCeti.IsSmoothForm 𝓘₇ ∞ ψ) (hdψ : ∀ q, TauCeti.mextDeriv ψ q = 0)
    (p : E3 × Y.ah.Y) (v : Fin (k + l + 1) → E7) :
    TauCeti.mextDeriv (TauCeti.RoughForm.wedge φ ψ) p v =
      (ContinuousAlternatingMap.wedge (TauCeti.mextDeriv φ p) (ψ p))
        (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) := by
  have h := TauCeti.SmoothForm.mextDeriv_wedge_apply (I := 𝓘₇)
    (⟨φ, TauCeti.IsSmoothForm.mem_smoothBundleForms hφ⟩ : TauCeti.SmoothForm 𝓘₇ (E3 × Y.ah.Y) ℝ k)
    (⟨ψ, TauCeti.IsSmoothForm.mem_smoothBundleForms hψ⟩ : TauCeti.SmoothForm 𝓘₇ (E3 × Y.ah.Y) ℝ l) p v
  simp only at h
  have h0 : TauCeti.mextDeriv ψ = 0 := funext hdψ
  rw [h0] at h
  have hz : (TauCeti.RoughForm.wedge φ (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (l + 1)) p)
      (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) = 0 := by
    have hw : ContinuousAlternatingMap.wedge (φ p : Alt k) (0 : Alt (l + 1)) = 0 :=
      ContinuousAlternatingMap.wedge_zero_right _
    exact congrArg (fun F => F (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega))) hw
  rw [hz, smul_zero, add_zero] at h
  exact h

/-- Leibniz for a smooth function times a form with `dψ = 0` (generic degree). -/
theorem d_fun_smul_closed {l : ℕ} {f : E3 × Y.ah.Y → ℝ} (hf : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f)
    {ψ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ l} (hψ : TauCeti.IsSmoothForm 𝓘₇ ∞ ψ)
    (hdψ : ∀ q, TauCeti.mextDeriv ψ q = 0) (p : E3 × Y.ah.Y) (v : Fin (l + 1) → E7) :
    TauCeti.mextDeriv (fun y => f y • ψ y) p v =
      (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ f)).wedge ψ p
        (v ∘ Fin.cast (show 0 + 1 + l = l + 1 by omega)) := by
  have hψ' := TauCeti.IsSmoothForm.contMDiff (I := 𝓘₇) (n := ∞) hψ
  have h := TauCeti.mextDeriv_fun_smul (I := 𝓘₇) (M := E3 × Y.ah.Y) (x := p) (f := f) (φ := ψ)
    (hf.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘₇ 𝓘(ℝ, ℝ) f p)
    ((hψ' p).mdifferentiableAt (by simp)) v
  have h0 : TauCeti.mextDeriv ψ p v = 0 := by rw [hdψ p]; rfl
  rw [h0, mul_zero, add_zero] at h
  exact h

/-- Transport of an alternating form along an equality of degrees. -/
def castAlt {m n : ℕ} (h : m = n) (X : Alt m) : Alt n := h ▸ X

theorem castAlt_apply {m n : ℕ} (h : m = n) (X : Alt m) (v : Fin n → E7) :
    castAlt h X v = X (v ∘ Fin.cast h) := by
  subst h; rfl

/-- Form-level Leibniz rule `d(φ ∧ ψ) = dφ ∧ ψ` for `dψ = 0` (generic degrees). -/
theorem d_wedge_form {k l : ℕ} {φ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    {ψ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ l} (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hψ : TauCeti.IsSmoothForm 𝓘₇ ∞ ψ) (hdψ : ∀ q, TauCeti.mextDeriv ψ q = 0) (p : E3 × Y.ah.Y) :
    atPoint (k := k + l + 1) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge φ ψ)) p =
      castAlt (show k + 1 + l = k + l + 1 by omega)
        (ContinuousAlternatingMap.wedge (atPoint (k := k + 1) (TauCeti.mextDeriv φ) p) (atPoint ψ p)) := by
  ext v
  rw [castAlt_apply]
  exact d_wedge_closed_right Y hφ hψ hdψ p v

/-- Form-level Leibniz rule `d(f ψ) = df ∧ ψ` for `dψ = 0` (generic degree). -/
theorem d_fun_smul_form {l : ℕ} {f : E3 × Y.ah.Y → ℝ} (hf : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f)
    {ψ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ l} (hψ : TauCeti.IsSmoothForm 𝓘₇ ∞ ψ)
    (hdψ : ∀ q, TauCeti.mextDeriv ψ q = 0) (p : E3 × Y.ah.Y) :
    atPoint (k := l + 1) (TauCeti.mextDeriv (fun y => f y • ψ y)) p =
      castAlt (show 0 + 1 + l = l + 1 by omega)
        (ContinuousAlternatingMap.wedge
          (atPoint (k := 0 + 1) (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ f)) p) (atPoint ψ p)) := by
  ext v
  rw [castAlt_apply]
  exact d_fun_smul_closed Y hf hψ hdψ p v

/-- `d(f ψ_N) = df ∧ ψ_N` (`dψ_N = 0`). -/
theorem d_fun_smul_Theta {f : E3 × Y.ah.Y → ℝ} (hf : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f) (p : E3 × Y.ah.Y) :
    atPoint (k := 5) (TauCeti.mextDeriv (fun y => f y • Theta (phiN Y y))) p =
      (ContinuousAlternatingMap.wedge
        (atPoint (k := 1) (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ f)) p)
        (Theta (phiN Y p)) : Alt 5) := by
  have h := d_fun_smul_form Y hf (CoreStep1Aux4.ThetaN_smooth' Y)
    (fun q => CoreStep1.ThetaN_closed Y q) p
  refine h.trans ?_
  have e : atPoint (fun q => Theta (phiN Y q)) p = Theta (phiN Y p) := rfl
  rw [e]
  unfold castAlt
  rfl

/-- `d(α ∧ φ_N) = dα ∧ φ_N` (`dφ_N = 0`). -/
theorem d_wedge_phiN {α : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1}
    (hα : TauCeti.IsSmoothForm 𝓘₇ ∞ α) (p : E3 × Y.ah.Y) :
    atPoint (k := 5) (TauCeti.mextDeriv (TauCeti.RoughForm.wedge α (phiN Y))) p =
      (ContinuousAlternatingMap.wedge (atPoint (k := 2) (TauCeti.mextDeriv α) p) (phiA Y p) : Alt 5) := by
  have h := d_wedge_form Y hα (CoreStep1.phiN_smooth Y) (fun q => CoreStep1.phiN_closed Y q) p
  refine h.trans ?_
  have e : atPoint (phiN Y) p = phiA Y p := rfl
  rw [e]
  unfold castAlt
  rfl

/-- The three summands of `∗𝖲η`, `∗𝖳η`: `∗η`. -/
noncomputable abbrev starEta (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) :
    TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4 :=
  CoreHodgeN.starN Y (k := 3) (l := 4) (deg7 (show 3 + 4 = 7 from rfl)) η

/-- The 4-form field `f ψ_N`. -/
noncomputable def fTheta (f : E3 × Y.ah.Y → ℝ) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4 :=
  fun z => f z • Theta (phiN Y z)

theorem starEta_apply (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) (y : E3 × Y.ah.Y) :
    starEta Y η y = starφ (phiN Y y) (deg7 (show 3 + 4 = 7 from rfl)) (η y) := rfl

theorem fTheta_apply (f : E3 × Y.ah.Y → ℝ) (y : E3 × Y.ah.Y) :
    fTheta Y f y = f y • Theta (phiN Y y) := rfl

theorem wedgeF_apply (a : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1) (y : E3 × Y.ah.Y) :
    (TauCeti.RoughForm.wedge a (phiN Y) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4) y =
      (ContinuousAlternatingMap.wedge (a y) (phiA Y y) : Alt 4) := rfl

/-- Pointwise: `∗𝖲η = -∗η + (7/3) f ψ + 2 α ∧ φ` as forms. -/
theorem star_opS_form (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) :
    (fun y => starφ (phiN Y y) (deg7 (show 3 + 4 = 7 from rfl)) (opSφ (phiN Y y) (η y))) =
      fun y => ((-(starEta Y η) + (7 / 3 : ℝ) • fTheta Y (CoreKernel.fN Y η)) +
        (2 : ℝ) • TauCeti.RoughForm.wedge (alphaF Y η) (phiN Y) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4) y := by
  funext y
  refine (star_opSφ Y y (η y)).trans ?_
  have e1 : (7 / 3 * (inner3φ (phiN Y y) (η y) (phiN Y y) / 7) : ℝ) • Theta (phiN Y y) =
      (7 / 3 : ℝ) • (CoreKernel.fN Y η y • Theta (phiN Y y)) := by
    rw [smul_smul]; rfl
  rw [e1]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, starEta_apply, fTheta_apply, wedgeF_apply,
    alphaF_apply]
  rfl

end CoreStep1Harm
end Existence
end EinsteinSmallDiameter
