import EinsteinSmallDiameter.Existence.CoreHodgeN
import EinsteinSmallDiameter.Existence.CorePi7Aux1
import EinsteinSmallDiameter.Existence.CorePi7Aux3
import EinsteinSmallDiameter.Existence.CorePi7Aux4

/-!
# Decomposition of `CoreKernel.core_pi7_zero` (Step 1 of the core Liouville proposition for `α`)

`core_pi7_zero'` is used in `CoreLiouville.prop_core`.

Plan. `π₇η = ι_{α♯}ψ` with the 1-form `α = alphaN η` (`α(Z) = ⟨η, ι_Zψ⟩/4`, `pi7_eq_zero_of_alphaN`).
With `π₁η = 0` (`f = 0`):
* `η ∧ φ = c ∗α` pointwise (`wedge_phiN_eq_star_alphaN`, `c = 4`), and `d(η ∧ φ) = dη ∧ φ = 0`,
  so `d∗α = 0`: `codiffN1 α = 0` (`alphaN_codiff_zero`);
* the `𝖲`-equation gives `d∗η = 2d∗π₇η = 2c' d(α∧φ) = 2c' dα ∧ φ` and the gauge `π₇ d*η = 0`
  (`𝖳η = η`, `dφ = 0`) then gives `π₇ dα = 0`, i.e. `dα ∧ ψ = 0` (`alphaN_curl_zero`);
* `dα ∧ ψ = 0` means `dα ∈ Ω²₁₄`, so `∗dα = c'' dα ∧ φ` and `d∗dα = 0`: `codiffN2 (dα) = 0`
  (`codiffN2_d_eq_zero_of_curl`; shared with `CoreVectorV`);
* so `Δα = 0` and `CoreHodgeN.harmonic1_eq_zero` (decay `alphaN_decay`) gives `α = 0`.
-/

open scoped ContDiff Manifold Topology
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
namespace CorePi7

open Construction CoreProduct CoreHodgeN

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)

/-- The vector field `V_η` with `π₇η = ι_{V_η}ψ` (coefficients `⟨η, ι_{eₘ}ψ⟩/4` in the frame). -/
noncomputable def vecN (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) : (q : (E3 × Y.ah.Y)) → TangentSpace 𝓘₇ q :=
  fun q => ((frame (phiN Y q)).symm : E7 ≃L[ℝ] E7)
    (∑ m, (altInner3 (pullAlt (((frame (phiN Y q)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (η q))
      (iotaPsi m) / 4) • E7.e m)

/-- The 1-form `α = V_η♭` of the `Λ³₇` part of `η` (`η = fφ + ∗(α∧φ) + γ` up to a constant). -/
noncomputable def alphaN (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1 :=
  flatφ (phiN Y) (vecN Y η)

/-- `ζ ∧ φ_N` as a rough form. -/
noncomputable def wedgePhi {k : ℕ} (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k) :
    TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ (k + 3) :=
  fun q => (atPoint ζ q).wedge (atPoint (phiN Y) q)

/-! ### Small helpers -/

/-- `pullAlt` of `0` (early copy). -/
theorem pullAlt_zero_cp7 {m : ℕ} (B : E7 →L[ℝ] E7) : pullAlt B (0 : Alt m) = 0 := by
  ext v; simp [pullAlt]

/-- `pullAlt` of `-β` (early copy). -/
theorem pullAlt_neg_cp7 {m : ℕ} (B : E7 →L[ℝ] E7) (β : Alt m) : pullAlt B (-β) = -pullAlt B β := by
  ext v; simp [pullAlt]

/-- `pullAlt` is homogeneous. -/
theorem pullAlt_smul_cp7 {m : ℕ} (B : E7 →L[ℝ] E7) (c : ℝ) (β : Alt m) :
    pullAlt B (c • β) = c • pullAlt B β := by
  ext v; rfl

/-- `π₁` of the pulled-back form vanishes if the transported `π₁` does. -/
theorem pi1_zero_of_transport (w : Alt 3) (η : Alt 3) (h : transport3 w pi1 η = 0) :
    pi1 (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η) = 0 := by
  have := congrArg (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) h
  unfold transport3 at this
  rw [pullAlt_symm_pullAlt, pullAlt_zero_cp7] at this
  exact this

/-! ### Lemmas (pointwise) -/

/-- **Lemma P1 (pointwise).** If `α_p = 0` then `π₇η_p = 0`.
Proof: `flatφ` at `p` is `Z ↦ ⟪A V, A Z⟫` (`A = frame (phiN Y p)` surjective), so `A V = 0`, i.e. all
coefficients `altInner3 (A⁻¹^*η) (iotaPsi m) / 4` vanish (`E7.e` linearly independent); unfold
`transport3`, `pi7`. -/
theorem pi7_eq_zero_of_alphaN (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) (p : (E3 × Y.ah.Y))
    (h : alphaN Y η p = 0) : transport3 (phiN Y p) pi7 (η p) = 0 :=
  CorePi7Aux1.pi7_transport_eq_zero Y p (η p) h

/-- **Lemma P2 (pointwise).** `|α| ≤ K|η|`. Proof: `formNorm (flatφ …) = ‖A V‖`
(the transported 1-form is `⟪A V, ·⟫`, operator norm `‖A V‖`), `A V = Σ cₘ eₘ` with
`|cₘ| ≤ ‖iotaPsi m‖-type const · ‖A⁻¹^*η‖` (bound `altInner3` by the operator norm, finite sums,
as in `CoreKernel.fN_le_formNorm`). -/
theorem alphaN_decay : ∃ K : ℝ, 0 ≤ K ∧ ∀ (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) (p : (E3 × Y.ah.Y)),
    formNorm (phiN Y p) (alphaN Y η p) ≤ K * formNorm (phiN Y p) (η p) := by
  obtain ⟨K, hK0, hK⟩ := CorePi7Aux1.formNorm_flatPt_le Y
  exact ⟨K, hK0, fun η p => hK p (η p)⟩

/-- **Lemma P3 (pointwise G₂ algebra).** `η ∧ φ_N = c ∗α` with a universal `c ≠ 0`
(`c = 4` with the determinant normalisation of the wedge; only `Λ³₇` contributes).
Proof: transport to `φ₀`
(`frame_spec`, `pullAlt` of a wedge is the wedge of the `pullAlt`s, `starφ` unfolds); at `φ₀` a
finite identity: `ι_{eₘ}ψ₀ ∧ φ₀ = c ∗₀ e^m` (seven cases, `G2/` tables, `o7.formHodgeStar` on basis
forms) and `Λ³₁ ∧ φ₀ = Λ³₂₇ ∧ φ₀ = 0` (decompose `ζ = π₁ζ + π₇ζ + π₂₇ζ`; or check all 35 basis
3-forms directly). -/
theorem wedge_phiN_eq_star_alphaN : ∃ c : ℝ, c ≠ 0 ∧ ∀ (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) (p : (E3 × Y.ah.Y)),
    (atPoint η p).wedge (atPoint (phiN Y) p) =
      c • starφ (phiN Y p) one_add_six (atPoint (alphaN Y η) p) :=
  ⟨4, by norm_num, fun η p => CorePi7Aux1.wedge_phiN_eq_star_flat Y p (η p)⟩

/-- **Lemma P4 (pointwise G₂ algebra).** On `Λ²₁₄` (`ϑ ∧ ψ = 0`): `∗ϑ = c ϑ ∧ φ`, universal
`c ≠ 0` (`c = -1`; `∗(ϑ∧φ) = 2π₇ϑ - π₁₄ϑ`; with `∗∗ = 1`). Proof: transport to `φ₀`; there `ϑ ∧ ψ₀ = 0` is
7 linear conditions cutting out `𝔤₂` (14-dim); check the identity on a basis of `𝔤₂` (or on all
21 basis 2-forms for the map `ϑ ↦ ∗(ϑ ∧ φ₀)` and its eigen-decomposition). -/
theorem star_eq_wedge_of_curl : ∃ c : ℝ, c ≠ 0 ∧ ∀ (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 2)
    (p : (E3 × Y.ah.Y)), (atPoint ζ p).wedge (Theta (atPoint (phiN Y) p)) = 0 →
      atPoint (starN Y (fr7 rfl : 2 + 5 = Module.finrank ℝ E7) ζ) p =
        c • atPoint (wedgePhi Y ζ) p :=
  ⟨-1, by norm_num, fun ζ p h => by
    have := CorePi7Aux3.star_eq_wedge_pt Y p (atPoint ζ p) (fr7 rfl : 2 + 5 = Module.finrank ℝ E7) h
    have e1 : atPoint (starN Y (fr7 rfl : 2 + 5 = Module.finrank ℝ E7) ζ) p =
        starφ (phiN Y p) (fr7 rfl : 2 + 5 = Module.finrank ℝ E7) (atPoint ζ p) := rfl
    have e2 : atPoint (wedgePhi Y ζ) p = (atPoint ζ p).wedge (phiN Y p) := rfl
    rw [e1, e2]
    exact this⟩

/-- **Lemma P5 (pointwise).** With `π₁η = 0`: `𝖲η = -η + 2π₇η`. Proof: unfold `opSφ`,
`transport3`, `opS`; `π₁` of the transported form is `0` because `pullAlt (frame …)` is injective;
`pullAlt A (pullAlt A⁻¹ η) = η`. -/
theorem opSφ_of_pi1 (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) (p : (E3 × Y.ah.Y))
    (h : transport3 (phiN Y p) pi1 (η p) = 0) :
    opSφ (phiN Y p) (atPoint η p) =
      -atPoint η p + (2 : ℝ) • transport3 (phiN Y p) pi7 (atPoint η p) := by
  have h0 : pi1 (pullAlt (((frame (phiN Y p)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (atPoint η p)) = 0 :=
    pi1_zero_of_transport _ _ h
  unfold opSφ transport3 opS
  rw [h0, smul_zero, add_zero, pullAlt_add, pullAlt_neg_cp7, pullAlt_smul_cp7, pullAlt_pullAlt_symm]

/-- **Lemma P6 (pointwise).** With `π₁η = 0`: `𝖳η = η` (same proof). -/
theorem opTφ_of_pi1 (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) (p : (E3 × Y.ah.Y))
    (h : transport3 (phiN Y p) pi1 (η p) = 0) : opTφ (phiN Y p) (atPoint η p) = atPoint η p := by
  have h0 : pi1 (pullAlt (((frame (phiN Y p)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (atPoint η p)) = 0 :=
    pi1_zero_of_transport _ _ h
  unfold opTφ transport3 opT
  rw [h0, smul_zero, sub_zero, pullAlt_pullAlt_symm]

/-- **Lemma P7 (pointwise G₂ algebra).** `∗π₇η = c α ∧ φ`, universal `c ≠ 0` (`c = -1`).
Proof: as `wedge_phiN_eq_star_alphaN`:
`∗₀ ι_{eₘ}ψ₀ = c e^m ∧ φ₀` (seven cases). -/
theorem star_pi7_eq : ∃ c : ℝ, c ≠ 0 ∧ ∀ (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) (p : (E3 × Y.ah.Y)),
    starφ (phiN Y p) three_add_four (transport3 (phiN Y p) pi7 (η p)) =
      c • (atPoint (alphaN Y η) p).wedge (atPoint (phiN Y) p) :=
  ⟨-1, by norm_num, fun η p => CorePi7Aux1.star_pi7_eq_flat Y p (η p)⟩

/-- **Lemma P8 (pointwise G₂ algebra).** If `⟨ι_Zφ, ∗(ϑ ∧ φ)⟩ = 0` for all `Z`, then
`ϑ ∧ ψ = 0`. (`⟨ι_Zφ, ∗(ϑ∧φ)⟩ =
2⟨ι_Zφ, ϑ⟩`, and the kernels of `ϑ ↦ (⟨ι_Zφ, ϑ⟩)_Z` and `ϑ ↦ ϑ ∧ ψ` coincide: ranks 7, 7, 7.)
Proof: transport to `φ₀` (`inner2φ` is the transported `altInner2`); finite linear algebra on the
21 coordinates of `ϑ`. -/
theorem curl_of_inner (p : (E3 × Y.ah.Y)) (ϑ : Alt 2)
    (h : ∀ Z, inner2φ (phiN Y p) ((atPoint (phiN Y) p).curryLeft Z)
      (starφ (phiN Y p) five_add_two (ϑ.wedge (atPoint (phiN Y) p))) = 0) :
    ϑ.wedge (Theta (atPoint (phiN Y) p)) = 0 :=
  CorePi7Aux3.curl_of_inner_pt Y p ϑ h

/-! ### Helpers (differential part; proofs of the lemmas below) -/

theorem wedgePhi_eq {k : ℕ} (ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k) :
    wedgePhi Y ζ = ζ.wedge (phiN Y) := rfl

theorem wedgePhi_smooth {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) : TauCeti.IsSmoothForm 𝓘₇ ∞ (wedgePhi Y ζ) :=
  hζ.wedge (CoreStep1.phiN_smooth Y)

set_option maxRecDepth 8000 in
theorem mextDeriv_wedge_phiN_of_closed_aux {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3}
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) (hd : ∀ p, atPoint (TauCeti.mextDeriv η) p = 0) :
    TauCeti.mextDeriv (wedgePhi Y η) = 0 := by
  funext x
  ext v
  have h := TauCeti.mextDeriv_wedge (φ := η) (ψ := phiN Y) (x := x)
    ((hη.contMDiff).mdifferentiableAt (by simp)) (((CoreStep1.phiN_smooth Y).contMDiff).mdifferentiableAt (by simp)) v
  have h1 : TauCeti.mextDeriv η x = 0 := hd x
  have h2 : TauCeti.mextDeriv (phiN Y) x = 0 := CoreStep1.phiN_closed Y x
  rw [wedgePhi_eq, h, TauCeti.RoughForm.wedge_apply, TauCeti.RoughForm.wedge_apply, h1, h2]
  simp

set_option maxRecDepth 8000 in
theorem mextDeriv_dwedge_phiN_aux {α : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1}
    (hα : TauCeti.IsSmoothForm 𝓘₇ ∞ α) :
    TauCeti.mextDeriv (wedgePhi Y (TauCeti.mextDeriv α)) = 0 := by
  have hdd : TauCeti.mextDeriv (TauCeti.mextDeriv α) = 0 := by
    apply TauCeti.mextDeriv_mextDeriv
    rw [TauCeti.isSmoothBundleForm_def]
    exact hα.contMDiff.of_le (by simp)
  have hda := mextDeriv_smooth Y hα
  funext x
  ext v
  have h := TauCeti.mextDeriv_wedge (φ := TauCeti.mextDeriv α) (ψ := phiN Y) (x := x)
    ((hda.contMDiff).mdifferentiableAt (by simp)) (((CoreStep1.phiN_smooth Y).contMDiff).mdifferentiableAt (by simp)) v
  have h2 : TauCeti.mextDeriv (phiN Y) x = 0 := CoreStep1.phiN_closed Y x
  rw [wedgePhi_eq, h, TauCeti.RoughForm.wedge_apply, TauCeti.RoughForm.wedge_apply, hdd, h2]
  simp

theorem starφ_smul' (w : Alt 3) {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (c : ℝ) (β : Alt k) :
    starφ w hkl (c • β) = c • starφ w hkl β := by
  unfold starφ
  rw [pullAlt_smul_cp7, map_smul, pullAlt_smul_cp7]

theorem starφ_inv_smul (w : Alt 3) (c : ℝ) (hc : c ≠ 0) {k l : ℕ} (h1 : k + l = Module.finrank ℝ E7)
    (h2 : l + k = Module.finrank ℝ E7) (β : Alt k) (hss : starφ w h2 (starφ w h1 β) = β) :
    c⁻¹ • starφ w h2 (c • starφ w h1 β) = β := by
  rw [starφ_smul', hss, smul_smul, inv_mul_cancel₀ hc, one_smul]

set_option maxRecDepth 8000 in
theorem alphaN_smooth_aux {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3}
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) : TauCeti.IsSmoothForm 𝓘₇ ∞ (alphaN Y η) := by
  obtain ⟨c, hc, hw⟩ := wedge_phiN_eq_star_alphaN Y
  have hs : alphaN Y η = c⁻¹ • starN Y (fr7 rfl : 3 + 3 + 1 = Module.finrank ℝ E7) (wedgePhi Y η) := by
    funext q
    have e := hw η q
    have e1 : atPoint (starN Y (fr7 rfl : 3 + 3 + 1 = Module.finrank ℝ E7) (wedgePhi Y η)) q =
        starφ (phiN Y q) (fr7 rfl : 3 + 3 + 1 = Module.finrank ℝ E7) (atPoint (wedgePhi Y η) q) := rfl
    have e2 : atPoint (wedgePhi Y η) q = (atPoint η q).wedge (phiN Y q) := rfl
    have e3 : (c⁻¹ • starN Y (fr7 rfl : 3 + 3 + 1 = Module.finrank ℝ E7) (wedgePhi Y η)) q =
        c⁻¹ • atPoint (starN Y (fr7 rfl : 3 + 3 + 1 = Module.finrank ℝ E7) (wedgePhi Y η)) q := rfl
    rw [e3, e1, e2]
    have e' : (atPoint η q).wedge (phiN Y q) = c • starφ (phiN Y q) one_add_six (atPoint (alphaN Y η) q) := e
    have mid := starφ_inv_smul (phiN Y q) c hc one_add_six (fr7 rfl : 6 + 1 = Module.finrank ℝ E7)
      (atPoint (alphaN Y η) q) (by
        rw [CorePi7Aux4.starφ_starφ_phiN Y q one_add_six (fr7 rfl)]; norm_num)
    rw [e']
    exact mid.symm
  rw [hs]
  exact (starN_smooth Y _ (wedgePhi_smooth Y hη)).smul _

/-! ### Lemmas (differential) -/

/-- **Lemma P9.** `α = alphaN η` is smooth. Proof: as `CoreStep1.fN_smooth`: in the chart
the value is a smooth natural function of the readings of `φ_N` (positive) and `η`
(`ThetaSmooth.exists_local_frame` gives a smooth frame near any positive form; `vecN` and `flatφ`
are frame-independent, cf. `CoreHodgeN.starφ_pullAlt`). -/
theorem alphaN_smooth {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3} (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (alphaN Y η) := by
  exact alphaN_smooth_aux Y hη

/-- **Lemma P10 (Leibniz).** For a smooth closed 3-form `η`, `d(η ∧ φ_N) = 0`.
Proof: `TauCeti.mextDeriv_wedge` (Leibniz, smooth forms: `CoreStep1.phiN_smooth`),
`dη = 0`, `CoreStep1.phiN_closed`. -/
theorem mextDeriv_wedge_phiN_of_closed {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3}
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) (hd : ∀ p, atPoint (TauCeti.mextDeriv η) p = 0) :
    TauCeti.mextDeriv (wedgePhi Y η) = 0 := by
  exact mextDeriv_wedge_phiN_of_closed_aux Y hη hd

/-- **Lemma P11 (Leibniz).** For a smooth 1-form `α`, `d(dα ∧ φ_N) = 0`
(`mextDeriv_wedge`, `d∘d = 0` = `TauCeti.mextDeriv_mextDeriv`, `CoreStep1.phiN_closed`). -/
theorem mextDeriv_dwedge_phiN {α : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1}
    (hα : TauCeti.IsSmoothForm 𝓘₇ ∞ α) :
    TauCeti.mextDeriv (wedgePhi Y (TauCeti.mextDeriv α)) = 0 := by
  exact mextDeriv_dwedge_phiN_aux Y hα

/-! ### Helpers for the assembly -/

theorem starφ_add_aux (w : Alt 3) {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (a b : Alt k) :
    starφ w hkl (a + b) = starφ w hkl a + starφ w hkl b := by
  unfold starφ
  rw [cfa_pullAlt_add, map_add, cfa_pullAlt_add]

theorem starφ_neg_smul_abs (w : Alt 3) {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (c : ℝ) (x : Alt k) :
    -(starφ w hkl (c • x)) = (-c) • starφ w hkl x := by
  rw [starφ_smul']; exact (neg_smul c _).symm

/-- Abstract form of `∗𝖲η = -∗η + 2c a`. -/
theorem star_opS_abs (w x T : Alt 3) (a : Alt 4) (c : ℝ)
    (hx : opSφ w x = -x + (2 : ℝ) • T) (hT : starφ w three_add_four T = c • a) :
    starφ w three_add_four (opSφ w x) = (-1 : ℝ) • starφ w three_add_four x + (2 * c) • a := by
  rw [hx, starφ_add_aux, starφ_smul', hT, smul_smul]
  have : -x = (-1 : ℝ) • x := (neg_one_smul ℝ x).symm
  rw [this, starφ_smul']

/-- Pointwise `∗𝖲η = -∗η + 2c(α ∧ φ)` when `π₁η = 0`. -/
theorem star_opSφ_aux {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3}
    (h1 : ∀ p, transport3 (phiN Y p) pi1 (η p) = 0) {c : ℝ}
    (hc : ∀ (η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3) (p : (E3 × Y.ah.Y)),
      starφ (phiN Y p) three_add_four (transport3 (phiN Y p) pi7 (η p)) =
        c • (atPoint (alphaN Y η) p).wedge (atPoint (phiN Y) p)) (q : E3 × Y.ah.Y) :
    starφ (phiN Y q) three_add_four (opSφ (phiN Y q) (η q)) =
      (-1 : ℝ) • starφ (phiN Y q) three_add_four (η q) + (2 * c) • atPoint (wedgePhi Y (alphaN Y η)) q :=
  star_opS_abs _ _ _ _ c (opSφ_of_pi1 Y η q (h1 q)) (hc η q)

set_option maxRecDepth 8000 in
theorem mextDeriv_wedgePhi_one {α : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1}
    (hα : TauCeti.IsSmoothForm 𝓘₇ ∞ α) (x : E3 × Y.ah.Y) :
    TauCeti.mextDeriv (wedgePhi Y α) x = wedgePhi Y (TauCeti.mextDeriv α) x := by
  ext v
  have h := TauCeti.mextDeriv_wedge (φ := α) (ψ := phiN Y) (x := x)
    ((hα.contMDiff).mdifferentiableAt (by simp)) (((CoreStep1.phiN_smooth Y).contMDiff).mdifferentiableAt (by simp)) v
  have h2 : TauCeti.mextDeriv (phiN Y) x = 0 := CoreStep1.phiN_closed Y x
  rw [wedgePhi_eq, h, TauCeti.RoughForm.wedge_apply (φ := α) (ψ := TauCeti.mextDeriv (phiN Y)), h2, wedgePhi_eq]
  simp

set_option maxRecDepth 8000 in
theorem alphaN_curl_zero_aux {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3}
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η)
    (hker : IsKernelDT0 (phiN Y) η) (h1 : ∀ p, transport3 (phiN Y p) pi1 (η p) = 0) (p : (E3 × Y.ah.Y)) :
    (atPoint (TauCeti.mextDeriv (alphaN Y η)) p).wedge (Theta (atPoint (phiN Y) p)) = 0 := by
  obtain ⟨c, hc, hs⟩ := star_pi7_eq Y
  have hα := alphaN_smooth Y hη
  have hSeq : (fun y => starφ (phiN Y y) three_add_four (opSφ (phiN Y y) (η y))) =
      (-1 : ℝ) • starN Y (fr7 rfl : 3 + 4 = Module.finrank ℝ E7) η +
        (2 * c) • wedgePhi Y (alphaN Y η) := by
    funext q
    exact star_opSφ_aux Y h1 hs q
  have hsm1 : TauCeti.IsSmoothForm 𝓘₇ 1 ((-1 : ℝ) • starN Y (fr7 rfl : 3 + 4 = Module.finrank ℝ E7) η) :=
    ((starN_smooth Y _ hη).smul _).of_le (by simp)
  have hsm2 : TauCeti.IsSmoothForm 𝓘₇ 1 ((2 * c) • wedgePhi Y (alphaN Y η)) :=
    ((wedgePhi_smooth Y hα).smul _).of_le (by simp)
  have hdS := hker.2.1 p
  rw [hSeq, TauCeti.IsSmoothForm.mextDeriv_add hsm1 hsm2, TauCeti.mextDeriv_smul, TauCeti.mextDeriv_smul] at hdS
  have hdS' : TauCeti.mextDeriv (starN Y (fr7 rfl : 3 + 4 = Module.finrank ℝ E7) η) p =
      (2 * c) • wedgePhi Y (TauCeti.mextDeriv (alphaN Y η)) p := by
    have e : (-1 : ℝ) • TauCeti.mextDeriv (starN Y (fr7 rfl : 3 + 4 = Module.finrank ℝ E7) η) p +
        (2 * c) • TauCeti.mextDeriv (wedgePhi Y (alphaN Y η)) p = 0 := hdS
    rw [mextDeriv_wedgePhi_one Y hα p] at e
    have e2 := eq_neg_of_add_eq_zero_right e
    rw [neg_smul, one_smul, neg_neg] at e2
    exact e2.symm
  have hζ : (fun y => opTφ (phiN Y y) (η y)) = η := funext fun y => opTφ_of_pi1 Y η y (h1 y)
  have hdφ : TauCeti.mextDeriv (phiN Y) p = 0 := CoreStep1.phiN_closed Y p
  refine curl_of_inner Y p (atPoint (TauCeti.mextDeriv (alphaN Y η)) p) (fun Z => ?_)
  have hg := hker.2.2 p Z
  unfold gaugeFun at hg
  rw [hζ] at hg
  have k1 : codiff3 (phiN Y) η p = (-(2 * c)) • starφ (phiN Y p) five_add_two
      (wedgePhi Y (TauCeti.mextDeriv (alphaN Y η)) p) := by
    show -(starφ (phiN Y p) five_add_two (TauCeti.mextDeriv (starN Y (fr7 rfl : 3 + 4 = Module.finrank ℝ E7) η) p)) = _
    rw [hdS']
    exact starφ_neg_smul_abs _ five_add_two _ _
  have k2 : inner3φ (phiN Y p) ((atPoint (k := 4) (TauCeti.mextDeriv (phiN Y)) p).curryLeft Z) (η p) = 0 := by
    have : atPoint (k := 4) (TauCeti.mextDeriv (phiN Y)) p = 0 := hdφ
    rw [this]
    have h0 : (0 : Alt 4).curryLeft Z = 0 := by ext v; simp
    rw [h0]
    exact CorePi7Aux4.inner3φ_zero_left Y p _
  rw [k1, k2, CorePi7Aux4.inner2φ_smul_right, add_zero] at hg
  have hne : -(2 * c) ≠ 0 := by simpa using hc
  exact (mul_eq_zero.1 hg).resolve_left hne

/-- **Lemma P12 (assembly of P5-P8, with `f = 0`).** Under the hypotheses of
`core_pi7_zero`, `dα ∧ ψ = 0`.
Proof: `opSφ_of_pi1` and `star_pi7_eq` give `∗𝖲η = -∗η + 2c(α ∧ φ)` pointwise; with
`hker.2.1` and additivity of `d` on smooth forms (`CoreHodgeN.starN_smooth`, `alphaN_smooth`,
`TauCeti.IsSmoothForm.mextDeriv_add`) and Leibniz (`dφ = 0`): `d∗η = 2c dα ∧ φ`. The gauge
(`hker.2.2`, `opTφ_of_pi1`, the `dφ` term vanishes by `CoreStep1.phiN_closed`) says
`⟨ι_Zφ, codiff3 η⟩ = 0`, and `codiff3 η = -∗d∗η = -2c ∗(dα ∧ φ)`; conclude by `curl_of_inner`. -/
theorem alphaN_curl_zero {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3} (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η)
    (hker : IsKernelDT0 (phiN Y) η) (h1 : ∀ p, transport3 (phiN Y p) pi1 (η p) = 0) (p : (E3 × Y.ah.Y)) :
    (atPoint (TauCeti.mextDeriv (alphaN Y η)) p).wedge (Theta (atPoint (phiN Y) p)) = 0 := by
  exact alphaN_curl_zero_aux Y hη hker h1 p

/-! ### Assembly from the lemmas -/

/-- `pullAlt` of `0`. -/
theorem pullAlt_zero' {m : ℕ} (B : E7 →L[ℝ] E7) : pullAlt B (0 : Alt m) = 0 := by
  ext v; simp [pullAlt]

/-- `pullAlt` of `-β`. -/
theorem pullAlt_neg' {m : ℕ} (B : E7 →L[ℝ] E7) (β : Alt m) : pullAlt B (-β) = -pullAlt B β := by
  ext v; simp [pullAlt]

/-- `starφ` maps `0` to `0`. -/
theorem starφ_zero' {k l : ℕ} (w : Alt 3) (hkl : k + l = Module.finrank ℝ E7) :
    starφ w hkl (0 : Alt k) = 0 := by
  unfold starφ; rw [pullAlt_zero', map_zero, pullAlt_zero']

/-- `starφ` commutes with negation. -/
theorem starφ_neg' {k l : ℕ} (w : Alt 3) (hkl : k + l = Module.finrank ℝ E7) (β : Alt k) :
    starφ w hkl (-β) = -starφ w hkl β := by
  unfold starφ; rw [pullAlt_neg', map_neg, pullAlt_neg']

/-- `d∗α = 0` for `α = alphaN η`. -/
theorem alphaN_codiff_zero {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3}
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η)
    (hd : ∀ p, atPoint (TauCeti.mextDeriv η) p = 0) : codiffN1 Y (alphaN Y η) = 0 := by
  obtain ⟨c, hc, hw⟩ := wedge_phiN_eq_star_alphaN Y
  have hs : starN Y (fr7 rfl : 1 + 6 = Module.finrank ℝ E7) (alphaN Y η) = c⁻¹ • wedgePhi Y η := by
    funext q
    have e := hw η q
    show starφ (phiN Y q) one_add_six (atPoint (alphaN Y η) q) = c⁻¹ • atPoint (wedgePhi Y η) q
    rw [show atPoint (wedgePhi Y η) q = (atPoint η q).wedge (atPoint (phiN Y) q) from rfl, e,
      smul_smul, inv_mul_cancel₀ hc, one_smul]
  have e : TauCeti.mextDeriv (starN Y (fr7 rfl : 1 + 6 = Module.finrank ℝ E7) (alphaN Y η)) = 0 := by
    rw [hs]
    exact (TauCeti.mextDeriv_smul c⁻¹ (wedgePhi Y η)).trans
      (by rw [mextDeriv_wedge_phiN_of_closed Y hη hd, smul_zero])
  funext q
  have e1 : codiffN1 Y (alphaN Y η) q = ((-1 : ℝ) ^ (0 + 1)) • starφ (atPoint (phiN Y) q) (fr7 rfl)
      (atPoint (TauCeti.mextDeriv (starN Y (fr7 rfl : 1 + 6 = Module.finrank ℝ E7)
        (alphaN Y η))) q) := rfl
  rw [e1, e]
  have hz : ∀ m : ℕ, atPoint (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ m) q = 0 := fun _ => rfl
  rw [hz, starφ_zero', smul_zero]
  rfl

/-- A 2-form `ζ` with `ζ ∧ ψ = 0` and `d(ζ ∧ φ) = 0` is co-closed. -/
theorem codiffN2_eq_zero_of_curl {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 2}
    (hd : TauCeti.mextDeriv (wedgePhi Y ζ) = 0)
    (hcurl : ∀ p, (atPoint ζ p).wedge (Theta (atPoint (phiN Y) p)) = 0) :
    codiffN2 Y ζ = 0 := by
  obtain ⟨c, -, hw⟩ := star_eq_wedge_of_curl Y
  have hs : starN Y (fr7 rfl : 2 + 5 = Module.finrank ℝ E7) ζ = c • wedgePhi Y ζ := by
    funext q
    exact hw ζ q (hcurl q)
  have e : TauCeti.mextDeriv (starN Y (fr7 rfl : 2 + 5 = Module.finrank ℝ E7) ζ) = 0 := by
    rw [hs]
    exact (TauCeti.mextDeriv_smul c (wedgePhi Y ζ)).trans (by rw [hd, smul_zero])
  funext q
  have e1 : codiffN2 Y ζ q = ((-1 : ℝ) ^ (1 + 1)) • starφ (atPoint (phiN Y) q) (fr7 rfl)
      (atPoint (TauCeti.mextDeriv (starN Y (fr7 rfl : 2 + 5 = Module.finrank ℝ E7) ζ)) q) := rfl
  rw [e1, e]
  have hz : ∀ m : ℕ, atPoint (0 : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ m) q = 0 := fun _ => rfl
  rw [hz, starφ_zero', smul_zero]
  rfl

/-- **Shared (also `CoreVectorV`).** If `dα ∧ ψ = 0` then `d*dα = 0`. -/
theorem codiffN2_d_eq_zero_of_curl {α : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1}
    (hα : TauCeti.IsSmoothForm 𝓘₇ ∞ α)
    (hcurl : ∀ p, (atPoint (TauCeti.mextDeriv α) p).wedge (Theta (atPoint (phiN Y) p)) = 0) :
    codiffN2 Y (TauCeti.mextDeriv α) = 0 :=
  codiffN2_eq_zero_of_curl Y (mextDeriv_dwedge_phiN Y hα) hcurl

/-- **Shared (also `CoreVectorV`).** A smooth 1-form with `d*α = 0`, `dα ∧ ψ = 0` and decay
`|α| ≤ C(1+r)^δ`, `δ < 0`, vanishes. -/
theorem curl_div_free_eq_zero {α : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 1}
    (hα : TauCeti.IsSmoothForm 𝓘₇ ∞ α) (hc : codiffN1 Y α = 0)
    (hcurl : ∀ p, (atPoint (TauCeti.mextDeriv α) p).wedge (Theta (atPoint (phiN Y) p)) = 0)
    {C δ : ℝ} (hδ : δ < 0)
    (hdec : ∀ p, formNorm (phiN Y p) (α p) ≤ C * (1 + Y.ah.r p.2) ^ δ) : ∀ p, α p = 0 := by
  have hΔ : laplacianN1 Y α = 0 := by
    unfold laplacianN1
    rw [hc, codiffN2_d_eq_zero_of_curl Y hα hcurl, TauCeti.mextDeriv_zero, add_zero]
  exact harmonic1_eq_zero Y hα hΔ hδ hdec

/-- `CoreKernel.core_pi7_zero` from the lemmas (identical statement). -/
theorem core_pi7_zero' {δ C : ℝ} (hδ : δ < 0) {η : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3}
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) (hker : IsKernelDT0 (phiN Y) η)
    (hdecay : ∀ p, formNorm (phiN Y p) (η p) ≤ C * (1 + Y.ah.r p.2) ^ δ)
    (h1 : ∀ p, transport3 (phiN Y p) pi1 (η p) = 0) :
    ∀ p, transport3 (phiN Y p) pi7 (η p) = 0 := by
  obtain ⟨K, hK0, hK⟩ := alphaN_decay Y
  have hα := alphaN_smooth Y hη
  have h0 := curl_div_free_eq_zero Y hα (alphaN_codiff_zero Y hη hker.1)
    (alphaN_curl_zero Y hη hker h1) (C := K * C) hδ (fun p => by
      refine (hK η p).trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hdecay p) hK0)
  exact fun p => pi7_eq_zero_of_alphaN Y η p (h0 p)

end CorePi7
end Existence
end EinsteinSmallDiameter
