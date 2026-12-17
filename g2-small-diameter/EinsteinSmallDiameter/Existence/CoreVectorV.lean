import EinsteinSmallDiameter.Existence.CorePi7
import EinsteinSmallDiameter.Existence.CoreStep1HarmFrame
import EinsteinSmallDiameter.Existence.CorePi7Aux1
import EinsteinSmallDiameter.Existence.CoreVectorVAux
import EinsteinSmallDiameter.Existence.CoreVectorVAux2
import EinsteinSmallDiameter.Existence.CoreVectorVAux3
import EinsteinSmallDiameter.Existence.CoreStep1Aux4

/-!
# Decomposition of `CoreVector.corevector_V_zero` (the core Liouville proposition for gauge pairs, `V = 0` once `u = 0`)

`corevector_V_zero'` is used in `CoreLiouville.prop_corevector`.

Route (W) (no shortcut through closed 1-forms: after `u = 0` the kernel equations give
only `d*V♭ = 0` and `π₇ dV♭ = 0`). Plan, all exterior calculus plus pointwise G₂ algebra:
1. `muGen φ V 0 = d(ι_Vψ)`, and on the torsion-free `φ_N`: `d(ι_Vψ) = L_Vψ = Θ'(L_Vφ) = ∗𝖲 d(ι_Vφ)`
   (`lie_Theta`; naturality of `Θ`, `GaugeOperators.fderiv_Theta_eq_star_opS`).
2. The first kernel equation `ι_Zψ ∧ ∗𝖲σ = 0 ∀Z` gives `σ ∧ φ = 0` for `σ = d(ι_Vφ)`
   (`wedge_phi_zero_of_dhat`; `𝖲 = 1` on `Λ³₇`).
3. `d(ι_Vφ) ∧ φ = d(ι_Vφ ∧ φ) = c d∗(ι_Vφ)` (`ι_Vφ ∈ Λ²₇`, `wedge_interior_phi`, `c = 2`), and
   `∗(ι_Vφ) = c' V♭ ∧ ψ` (`star_interior_phi`, `c' = 1`), so `d(V♭ ∧ ψ) = dV♭ ∧ ψ = 0`
   (`curl_zero_of_dhat`). The chain "[ι_Zψ ∧ d(ι_Vψ) = 0 ∀Z] ⇔ [dV♭ ∧ ψ = 0]" holds.
4. With `d*V♭ = 0` (second kernel equation) `CorePi7.curl_div_free_eq_zero` gives `V♭ = 0`.
-/

open scoped ContDiff Manifold Topology
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreVectorV

open Construction CoreProduct CoreHodgeN

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)

/-! ### Lemmas (pointwise) -/

/-- Helper: the transported `V♭` is `⟪A V, ·⟫`. -/
theorem pull_flat_cvv (V : (p : (E3 × Y.ah.Y)) → TangentSpace 𝓘₇ p) (p : (E3 × Y.ah.Y)) :
    pullAlt (((frame (phiN Y p)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (flatφ (phiN Y) V p)
      = ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)
        (innerSL ℝ ((frame (phiN Y p) : E7 ≃L[ℝ] E7) (V p))) := by
  unfold pullAlt flatφ
  ext v
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]

/-- **Lemma V1 (pointwise).** `|V♭|_{φ_N} ≤ |V|_{φ_N}`: the transported 1-form is
`⟪A V, ·⟫` (`flatφ`, `formNorm` unfold; `pullAlt` by `A⁻¹`), whose operator norm is `‖A V‖`
(`innerSL` norm, `norm_innerSL_le`). -/
theorem formNorm_flat_le (V : (p : (E3 × Y.ah.Y)) → TangentSpace 𝓘₇ p) (p : (E3 × Y.ah.Y)) :
    formNorm (phiN Y p) (flatφ (phiN Y) V p) ≤ ‖(frame (phiN Y p) : E7 ≃L[ℝ] E7) (V p)‖ := by
  unfold formNorm
  rw [pull_flat_cvv]
  rw [ContinuousAlternatingMap.norm_ofSubsingleton]
  exact le_of_eq (innerSL_apply_norm ℝ _)

/-- **Lemma V2 (pointwise).** `V♭_p = 0 ⇒ V_p = 0` (`⟪A V, A V⟫ = 0`, `A` injective). -/
theorem eq_zero_of_flat (V : (p : (E3 × Y.ah.Y)) → TangentSpace 𝓘₇ p) (p : (E3 × Y.ah.Y))
    (h : flatφ (phiN Y) V p = 0) : V p = 0 := by
  have h1 := congrArg (fun η => η (fun _ => (V p : E7))) h
  have h3 : inner ℝ ((frame (phiN Y p) : E7 ≃L[ℝ] E7) (V p)) ((frame (phiN Y p) : E7 ≃L[ℝ] E7) (V p)) = 0 := h1
  have h2 : (frame (phiN Y p) : E7 ≃L[ℝ] E7) (V p) = 0 := inner_self_eq_zero.mp h3
  exact (ContinuousLinearEquiv.map_eq_zero_iff _).mp h2

/-- **Lemma V3.** Evaluation of the interior product (Tau Ceti
`RoughForm.interior_def`, `bundleInterior` evaluation lemma: insertion in the first slot). -/
theorem atPoint_interior {k : ℕ} (V : (p : (E3 × Y.ah.Y)) → TangentSpace 𝓘₇ p)
    (ϑ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 1)) (p : (E3 × Y.ah.Y)) :
    atPoint (TauCeti.RoughForm.interior V ϑ) p = (atPoint ϑ p).curryLeft (V p) := by
  rfl

/-- **Lemma V4 (pointwise G₂ algebra).** If `ι_Zψ ∧ ∗𝖲σ = 0` (as a ratio to the volume form)
for all `Z`, then `σ ∧ φ = 0`
(`ι_Zψ ∧ ∗𝖲σ = ⟨ι_Zψ, σ⟩ vol`, and `ker ⟨ι_Zψ, ·⟩ = ker (· ∧ φ)` on 3-forms: ranks 7, 7, 7).
Proof: transport to `φ₀` (`frame_spec`; `topRatio` is the ratio to `volφ`, nonzero on the frame
`(frame w).symm (E7.e i)`); finite linear algebra in the 35 coordinates of `σ`. -/
theorem wedge_phi_zero_of_dhat (p : (E3 × Y.ah.Y)) (σ : Alt 3)
    (h : ∀ Z, topRatio (atPoint (phiN Y) p) (((Theta (atPoint (phiN Y) p)).curryLeft Z).wedge
      (starφ (atPoint (phiN Y) p) three_add_four (opSφ (atPoint (phiN Y) p) σ))) = 0) :
    σ.wedge (atPoint (phiN Y) p) = 0 := by
  exact CoreVectorVAux2.v4_gen _ (phiN_positive Y p) σ h

open G2 CoreStep1Harm CorePi7Aux1 in
/-- **Lemma V5 (pointwise G₂ algebra).** `ι_vφ ∧ φ = c ∗(ι_vφ)`, universal `c ≠ 0`
(`c = 2`: the pointwise identity on `Λ²₇`). -/
theorem wedge_interior_phi : ∃ c : ℝ, c ≠ 0 ∧ ∀ (p : (E3 × Y.ah.Y)) (v : E7),
    ((atPoint (phiN Y) p).curryLeft v).wedge (atPoint (phiN Y) p) =
      c • starφ (atPoint (phiN Y) p) (fr7 rfl : 2 + 5 = Module.finrank ℝ E7) ((atPoint (phiN Y) p).curryLeft v) := by
  refine ⟨2, two_ne_zero, fun p v => ?_⟩
  simp only [atPoint]
  rw [CoreFrame.starφ_phiN, phiN_eq_Bp Y p, pullAlt_curryLeft, pullAlt_symm_pullAlt, ← pullAlt_wedge,
    ← cfa_pullAlt_smul]
  refine congrArg (pullAlt (Bp Y p)) ?_
  exact iota_phi0_wedge_phi0 ((Bp Y p) v)

open G2 CoreStep1Harm CorePi7Aux1 in
/-- **Lemma V6 (pointwise G₂ algebra).** `∗(ι_Vφ) = c V♭ ∧ ψ`, universal `c ≠ 0` (`c = 1`).
Proof: transport to `φ₀` (`flatφ` is
`⟪A V, A ·⟫`, i.e. the transported 1-form is `(A V)♭`); seven cases `v = eₘ`. -/
theorem star_interior_phi : ∃ c : ℝ, c ≠ 0 ∧ ∀ (V : (p : (E3 × Y.ah.Y)) → TangentSpace 𝓘₇ p) (p : (E3 × Y.ah.Y)),
    starφ (atPoint (phiN Y) p) (fr7 rfl : 2 + 5 = Module.finrank ℝ E7) ((atPoint (phiN Y) p).curryLeft (V p)) =
      c • (atPoint (flatφ (phiN Y) V) p).wedge (Theta (atPoint (phiN Y) p)) := by
  refine ⟨1, one_ne_zero, fun V p => ?_⟩
  have hf : atPoint (flatφ (phiN Y) V) p = pullAlt (Bp Y p) (flat (Bp Y p (V p))) := flatPt_eq Y p (V p)
  have key : ∀ v : E7, starφ (atPoint (phiN Y) p) (fr7 rfl : 2 + 5 = Module.finrank ℝ E7)
      ((atPoint (phiN Y) p).curryLeft v) =
      (1 : ℝ) • (pullAlt (Bp Y p) (flat (Bp Y p v))).wedge (Theta (atPoint (phiN Y) p)) := by
    intro v
    simp only [atPoint]
    rw [CoreFrame.starφ_phiN, Theta_phiN_eq_Bp, phiN_eq_Bp Y p, pullAlt_curryLeft, pullAlt_symm_pullAlt,
      ← pullAlt_wedge, one_smul]
    refine congrArg (pullAlt (Bp Y p)) ?_
    have h1 := interior_phi0 (Bp Y p v)
    have h2 := o7.formHodgeStar_formHodgeStar (deg7 (show 5 + 2 = 7 from rfl))
      (deg7 (show 2 + 5 = 7 from rfl)) (TauCeti.wedgeCovector (Bp Y p v) 4 psi0)
    rw [h1, h2, show ((-1 : ℝ)) ^ (5 * 2) = 1 by norm_num, one_smul]
    ext w
    rw [wedgeCovector_eq_wedge]
    exact congrArg ((flat (Bp Y p v)).wedge psi0) (funext fun i => congrArg w (Fin.ext rfl))
  rw [hf]
  exact key (V p)

/-! ### Lemmas (differential) -/

/-- **Lemma V7.** `V♭` is smooth (as `CorePi7.alphaN_smooth`: `flatφ` is a natural smooth
function of `φ_N` and `V` in the chart; smooth local frame `ThetaSmooth.exists_local_frame`). -/
theorem flat_smooth (V : (p : (E3 × Y.ah.Y)) → TangentSpace 𝓘₇ p)
    (hV : ContMDiff 𝓘₇ (𝓘(ℝ, E7)).tangent ∞
      (fun p => (⟨p, V p⟩ : TangentBundle 𝓘₇ (E3 × Y.ah.Y)))) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (flatφ (phiN Y) V) := by
  exact cvv_isSmoothForm_flatφ (phiN Y) (CoreStep1.phiN_smooth Y) (phiN_positive Y) V hV

/-- **Lemma V8 (the one Lie-derivative computation).** On the torsion-free `φ_N`:
`d(ι_Vψ) = ∗𝖲 d(ι_Vφ)` for a smooth vector field `V`.
Proof (in the chart at `p`, flat calculus on `E7`): the readings satisfy `Θ(φ)~ = Θ(φ̃)` (naturality
`ThetaSmooth.Theta_pullAlt`); flat Cartan `d ι_V = L_V - ι_V d` (Tau Ceti
`lieDerivForm_eq_curryLeft_extDeriv_add`) with `dΘ(φ̃) = 0` (`CoreStep1.ThetaN_closed`) and
`dφ̃ = 0` (`CoreStep1.phiN_closed`); the flat Lie derivative is
`L_Vϑ = Dϑ(V) + derivAct(DV)ϑ` (definition of `TauCeti.lieDerivForm`); chain rule
`D(Θ∘φ̃)(V) = DΘ_{φ̃}(Dφ̃(V))` and `DΘ_w(derivAct a w) = derivAct a (Θ w)`
(`ThetaSmooth.fderiv_Theta_derivAct`) give `L_VΘ(φ̃) = DΘ_{φ̃}(L_Vφ̃)`; finally
`DΘ_w = ∗_w 𝖲_w` (`GaugeOperators.fderiv_Theta_eq_star_opS`). -/
theorem lie_Theta (V : (p : (E3 × Y.ah.Y)) → TangentSpace 𝓘₇ p)
    (hV : ContMDiff 𝓘₇ (𝓘(ℝ, E7)).tangent ∞
      (fun p => (⟨p, V p⟩ : TangentBundle 𝓘₇ (E3 × Y.ah.Y)))) (p : (E3 × Y.ah.Y)) :
    atPoint (TauCeti.mextDeriv
        (TauCeti.RoughForm.interior V (fun y => (Theta (phiN Y y) : Alt 4)))) p =
      starφ (atPoint (phiN Y) p) three_add_four
        (opSφ (atPoint (phiN Y) p) (atPoint (TauCeti.mextDeriv (TauCeti.RoughForm.interior V (phiN Y))) p)) := by
  exact CoreVectorVAux3.lie_Theta_gen (phiN Y) (CoreStep1.phiN_smooth Y) (phiN_positive Y)
    (CoreStep1Aux4.ThetaN_smooth' Y) V hV p (CoreStep1.phiN_closed Y p) (CoreStep1.ThetaN_closed Y p)

set_option maxHeartbeats 800000 in
/-- **Lemma V9 (assembly of V3-V8 with Leibniz).** If `(V, 0)` is in the kernel of `𝔻̂₀`,
then `dV♭ ∧ ψ = 0`.
Proof: `muGen (phiN Y) V 0 = d(ι_Vψ)` (`0 • φ = 0`, `add_zero`); `lie_Theta` and
`wedge_phi_zero_of_dhat` give `d(ι_Vφ) ∧ φ = 0` everywhere; Leibniz (`TauCeti.mextDeriv_wedge`,
`CoreStep1.phiN_closed`, `phiN_smooth`, `TauCeti.IsSmoothForm.interior`): `d(ι_Vφ ∧ φ) = 0`;
`wedge_interior_phi` (with `atPoint_interior`): `d∗(ι_Vφ) = 0`; `star_interior_phi`:
`d(V♭ ∧ ψ) = 0`; Leibniz again with `dψ = 0` (`CoreStep1.ThetaN_closed`; `Θ ∘ φ_N` smooth by
`ThetaSmooth.contDiffOn_Theta` and `phiN_positive`): `dV♭ ∧ ψ = 0`. -/
theorem curl_zero_of_dhat (V : (p : (E3 × Y.ah.Y)) → TangentSpace 𝓘₇ p)
    (hV : ContMDiff 𝓘₇ (𝓘(ℝ, E7)).tangent ∞
      (fun p => (⟨p, V p⟩ : TangentBundle 𝓘₇ (E3 × Y.ah.Y))))
    (hker : IsKernelDhat0 (phiN Y) V (fun _ => 0)) (p : (E3 × Y.ah.Y)) :
    (atPoint (TauCeti.mextDeriv (flatφ (phiN Y) V)) p).wedge (Theta (atPoint (phiN Y) p)) = 0 := by
  have hφ := CoreStep1.phiN_smooth Y
  have hψ := CoreStep1Aux4.ThetaN_smooth' Y
  have hη : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.interior V (phiN Y)) := hφ.interior hV
  have hfl := flat_smooth Y V hV
  -- Step 1
  have step1 : ∀ q, (atPoint (TauCeti.mextDeriv (TauCeti.RoughForm.interior V (phiN Y))) q).wedge
      (atPoint (phiN Y) q) = 0 := by
    intro q
    refine wedge_phi_zero_of_dhat Y q _ (fun Z => ?_)
    have hmu : atPoint (k := 4) (muGen (phiN Y) V (fun _ => 0)) q =
        starφ (atPoint (phiN Y) q) three_add_four
          (opSφ (atPoint (phiN Y) q)
            (atPoint (TauCeti.mextDeriv (TauCeti.RoughForm.interior V (phiN Y))) q)) := by
      have : muGen (phiN Y) V (fun _ => 0) = TauCeti.mextDeriv
          (TauCeti.RoughForm.interior V (fun y => (Theta (phiN Y y) : Alt 4))) := by
        unfold muGen
        congr 1
        funext x
        simp only [zero_smul, add_zero]
        rfl
      rw [this]
      exact lie_Theta Y V hV q
    have := hker.1 q Z
    rwa [hmu] at this
  -- Step 2: d(ι_Vφ ∧ φ) = 0
  have step2 : ∀ q, TauCeti.mextDeriv (TauCeti.RoughForm.wedge
      (TauCeti.RoughForm.interior V (phiN Y)) (phiN Y)) q = 0 := by
    intro q
    ext v
    rw [CoreVectorVAux3.leib_gen hη hφ q v]
    have h0 : atPoint (k := 4) (TauCeti.mextDeriv (phiN Y)) q = 0 := CoreStep1.phiN_closed Y q
    have e : ∀ {k l : ℕ} (a : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k)
        (b : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ l) (x : E3 × Y.ah.Y),
        TauCeti.RoughForm.wedge a b x = (atPoint a x).wedge (atPoint b x) := fun _ _ _ => rfl
    rw [e, e, h0, step1 q]
    simp
    rfl
  -- Step 3: ι_Vφ ∧ φ = c • (V♭ ∧ ψ)
  obtain ⟨c1, hc1, h1⟩ := wedge_interior_phi Y
  obtain ⟨c2, hc2, h2⟩ := star_interior_phi Y
  have step3 : TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior V (phiN Y)) (phiN Y) =
      (c1 * c2) • TauCeti.RoughForm.wedge (flatφ (phiN Y) V)
        (fun y => (Theta (phiN Y y) : Alt 4) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4) := by
    funext q
    have a1 := h1 q (V q)
    have a2 := h2 V q
    have e0 : TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior V (phiN Y)) (phiN Y) q =
        (atPoint (TauCeti.RoughForm.interior V (phiN Y)) q).wedge (atPoint (phiN Y) q) := rfl
    have e1 : TauCeti.RoughForm.wedge (flatφ (phiN Y) V)
        (fun y => (Theta (phiN Y y) : Alt 4) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4) q =
        (atPoint (flatφ (phiN Y) V) q).wedge (Theta (atPoint (phiN Y) q)) := rfl
    have eη := atPoint_interior Y V (phiN Y) q
    rw [Pi.smul_apply, e0, e1, eη, a1, a2, smul_smul]
    rfl
  have step4 : ∀ q, TauCeti.mextDeriv (TauCeti.RoughForm.wedge (flatφ (phiN Y) V)
      (fun y => (Theta (phiN Y y) : Alt 4) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4)) q = 0 := by
    intro q
    have h := step2 q
    rw [step3, TauCeti.mextDeriv_smul] at h
    have hc : c1 * c2 ≠ 0 := mul_ne_zero hc1 hc2
    exact (smul_eq_zero.mp h).resolve_left hc
  -- Step 5
  have hd : TauCeti.mextDeriv (fun y => (Theta (phiN Y y) : Alt 4) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 4) p = 0 :=
    CoreStep1.ThetaN_closed Y p
  exact CoreVectorVAux3.final_gen_cvv hfl hψ p hd (step4 p)


/-! ### Assembly from the lemmas -/

/-- `CoreVector.corevector_V_zero` from the lemmas (identical statement). -/
theorem corevector_V_zero' {δ C : ℝ} (hδ : δ < 0)
    (V : (p : E3 × Y.ah.Y) → TangentSpace 𝓘₇ p) (u : E3 × Y.ah.Y → ℝ)
    (hV : ContMDiff 𝓘₇ (𝓘(ℝ, E7)).tangent ∞
      (fun p => (⟨p, V p⟩ : TangentBundle 𝓘₇ (E3 × Y.ah.Y))))
    (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) (hker : IsKernelDhat0 (phiN Y) V u)
    (hdecay : ∀ p, ‖(frame (phiN Y p) : E7 ≃L[ℝ] E7) (V p)‖ + |u p| ≤
      C * (1 + Y.ah.r p.2) ^ δ)
    (hu0 : ∀ p, u p = 0) : ∀ p, V p = 0 := by
  have hu' : u = fun _ => 0 := funext hu0
  subst hu'
  have hα := flat_smooth Y V hV
  have hc : codiffN1 Y (flatφ (phiN Y) V) = 0 := by
    funext q
    ext v
    have hv : v = ![] := Subsingleton.elim _ _
    subst hv
    rw [codiffN1_apply]
    exact hker.2 q
  have h0 := CorePi7.curl_div_free_eq_zero Y hα hc (curl_zero_of_dhat Y V hV hker) hδ
    (fun p => by
      have h1 := formNorm_flat_le Y V p
      have h2 := hdecay p
      have h3 := abs_nonneg ((fun _ : E3 × Y.ah.Y => (0 : ℝ)) p)
      linarith)
  exact fun p => eq_zero_of_flat Y V p (h0 p)

end CoreVectorV
end Existence
end EinsteinSmallDiameter
