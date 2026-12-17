import EinsteinSmallDiameter.Existence.SolvInstDiracFredAux7
import EinsteinSmallDiameter.Existence.PackageSplitStokes1
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitDtAux3
import EinsteinSmallDiameter.Existence.SolvInstOpsAux9

/-!
# `index_nonneg_dirac1`, auxiliary file 8: the multiplier form `n(V,u)` and the identity for `Λ`

`nF D V u = ι_Vψ + uφ` (so `muGen = d (nF D V u)`), `wedge_phi_nF : φ ∧ n = -4 ⋆V♭`, and
`Lam_eq : topRatio(φ ∧ dn) = -4 d*V♭ + topRatio(n ∧ dφ)` (Leibniz for `d(φ ∧ n)` with
`φ ∧ n = -4 ⋆V♭` and `d*V♭ = -⋆d⋆V♭`).
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace DiracSym

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable (D : G2Datum)

/-- The 3-form `n(V,u) = ι_Vψ + uφ`, with `μ(V,u) = d n(V,u)`. -/
noncomputable def nF (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ) :
    TauCeti.RoughForm 𝓘₇ D.M ℝ 3 :=
  fun x => atPoint (k := 3)
    (TauCeti.RoughForm.interior V (fun y => (Theta (D.φ y) : Alt 4))) x + u x • atPoint (k := 3) D.φ x

theorem muGen_eq_mextDeriv_nF (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ) :
    muGen D.φ V u = TauCeti.mextDeriv (nF D V u) := rfl

theorem nF_apply (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ) (p : D.M) :
    atPoint (k := 3) (nF D V u) p =
      ((Theta (atPoint (k := 3) D.φ p)).curryLeft (V p) + u p • atPoint (k := 3) D.φ p : Alt 3) := rfl

theorem nF_smooth (V : (x : D.M) → TangentSpace 𝓘₇ x) (hV : SmoothVF D.toSevenManifold V)
    (u : D.M → ℝ) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) : TauCeti.IsSmoothForm 𝓘₇ ∞ (nF D V u) := by
  have ha : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.interior V D.ψ) :=
    (SolvOpsAux.sdo_ψ_smooth D).interior hV
  have hb : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun y => u y • atPoint (k := 3) D.φ y) :=
    D.smooth.fun_smul hu
  exact ha.add hb

/-- `a ∧ a = 0` for an odd form. -/
theorem wedge_self_odd {k : ℕ} (hk : Odd k) (a : Alt k) :
    (ContinuousAlternatingMap.wedge a a : Alt (k + k)) = 0 := by
  ext v
  have h := ContinuousAlternatingMap.wedge_comm a a v
  have e : v ∘ Fin.cast (Nat.add_comm k k) = v := by funext i; simp
  rw [e, (hk.mul hk).neg_one_pow] at h
  simp only [neg_smul, one_smul] at h
  have h2 : (ContinuousAlternatingMap.wedge a a : Alt (k + k)) v = 0 := by linarith
  simpa using h2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
/-- `φ ∧ n(V,u) = -4 ⋆_φ V♭` pointwise (degree `3 + 3 = 6`). -/
theorem wedge_phi_nF (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ) (p : D.M) :
    (ContinuousAlternatingMap.wedge (atPoint (k := 3) D.φ p) (atPoint (k := 3) (nF D V u) p) : Alt 6) =
      (-4 : ℝ) • SolvOpsAux.starFlatL D p (V p) := by
  rw [nF_apply, ContinuousAlternatingMap.wedge_add_right, ContinuousAlternatingMap.wedge_smul_right]
  have h0 : (ContinuousAlternatingMap.wedge (atPoint (k := 3) D.φ p) (atPoint (k := 3) D.φ p) : Alt 6) = 0 :=
    wedge_self_odd (by decide) _
  have h1 := wedge_curry_Theta (D.positive p) (V p)
  rw [SolvOpsAux.starFlatL_apply]
  rw [h0, smul_zero, add_zero]
  exact h1

set_option maxRecDepth 200000 in
theorem codiff1_eq_top (V : (x : D.M) → TangentSpace 𝓘₇ x) (p : D.M) :
    codiff1 D.φ (flatφ D.φ V) p = - topRatio (atPoint (k := 3) D.φ p)
      (atPoint (k := 7) (TauCeti.mextDeriv
        (show TauCeti.RoughForm 𝓘₇ D.M ℝ 6 from fun x => SolvOpsAux.starFlatL D x (V x))) p) := by
  unfold codiff1
  rw [← GrpC.starφ_top_eq]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
/-- **The identity for `Λ`.** `topRatio(φ ∧ dn) = -4 d*V♭ + topRatio(n ∧ dφ)`. -/
theorem Lam_eq (V : (x : D.M) → TangentSpace 𝓘₇ x) (hV : SmoothVF D.toSevenManifold V)
    (u : D.M → ℝ) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) (p : D.M) :
    siaI D D.φ (muGen D.φ V u) p =
      (-4 : ℝ) * codiff1 D.φ (flatφ D.φ V) p + siaI D (nF D V u) (TauCeti.mextDeriv D.φ) p := by
  have hn := nF_smooth D V hV u hu
  have h1 := SolvJetAux.ps_topRatio_leib (atPoint (k := 3) D.φ p) D.φ (nF D V u)
    (D.smooth.of_le (by simp)) (hn.of_le (by simp)) p
  have hW : (TauCeti.RoughForm.wedge D.φ (nF D V u) : TauCeti.RoughForm 𝓘₇ D.M ℝ 6) =
      (-4 : ℝ) • (show TauCeti.RoughForm 𝓘₇ D.M ℝ 6 from fun x => SolvOpsAux.starFlatL D x (V x)) := by
    funext x
    refine (SolvJetAux.ps_wedge_ev D.φ (nF D V u) x).trans ?_
    exact wedge_phi_nF D V u x
  rw [hW, TauCeti.mextDeriv_smul] at h1
  have h2 : (atPoint (k := 7) ((-4 : ℝ) • TauCeti.mextDeriv
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 6 from fun x => SolvOpsAux.starFlatL D x (V x))) p : Alt 7) =
      (-4 : ℝ) • atPoint (k := 7) (TauCeti.mextDeriv
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 6 from fun x => SolvOpsAux.starFlatL D x (V x))) p := rfl
  rw [h2, SolvJetAux.ps_topRatio_smul] at h1
  have hc := codiff1_eq_top D V p
  have e1 : siaI D D.φ (muGen D.φ V u) p = topRatio (atPoint (k := 3) D.φ p)
      (ContinuousAlternatingMap.wedge (atPoint (k := 3) D.φ p)
        (atPoint (k := 4) (TauCeti.mextDeriv (nF D V u)) p)) := rfl
  have e2 : siaI D (nF D V u) (TauCeti.mextDeriv D.φ) p = topRatio (atPoint (k := 3) D.φ p)
      (ContinuousAlternatingMap.wedge (atPoint (k := 3) (nF D V u) p)
        (atPoint (k := 4) (TauCeti.mextDeriv D.φ) p)) := rfl
  rw [e1, e2, hc]
  linarith

end DiracSym
end Existence
end EinsteinSmallDiameter
