import EinsteinSmallDiameter.Approx.Curvature
import EinsteinSmallDiameter.Approx.CurvatureMonopole
import EinsteinSmallDiameter.Construction.PrequantumAssembly
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The concrete family from L3's theorem

The family: `L_T = 1`, `k = N + N₁`, `L₂ = L₃ = (5k/3)^{1/2}`,
`g_s = 3/(2πk)` (`= 5m̃L_T²/π`, `m̃ = L_T/(2L₂L₃) = 3/(10k)`), `r₁ = L_T/4`, `R = 2R₁g_s`, with the shift
`N₁ = 10 + ⌈16R₁⌉` (so that `4L_T ≤ L₂` and `16R < L_T`, as `Params` requires; `R₁` is the radius of the end
of `Y` in `AHEnd`).

`exists_family`: from the Atiyah–Hitchin package with its topological end `AHEnd` (L3's hypothesis of
`exists_constructionInput`) and preconnected sublevel sets of `r_Y` (a consequence of AH4, L3's field
`core_sublevel`), there is a family `Is` with `FamilyScales Is`, `HasPaperCurvature (Is N)` and
`(Is N).AH = AH` — exactly the hypotheses of `Approx.target_of_inputs`. Proved from L3's
`PrequantumCert.exists_constructionInput` and the lemmas `famParams_*`, `exists_eta24`, `exists_eta35`,
`curvF_chargeForm`.
-/

open scoped ContDiff Manifold
open Real

namespace EinsteinSmallDiameter
namespace Approx

open Construction Nil
open Construction.PrequantumCert (Form2 ChargeForm IsEta24 IsEta35 exists_constructionInput')

/-- The shift `N₁ = 10 + ⌈16R₁⌉`. -/
noncomputable def famShift (R₁ : ℝ) : ℕ := 10 + ⌈16 * R₁⌉₊

/-- `k = N + N₁` as a real number. -/
noncomputable def famK (R₁ : ℝ) (N : ℕ) : ℝ := ((N + famShift R₁ : ℕ) : ℝ)

/-- **Lemma.** `10 ≤ k` and `16R₁ + 10 ≤ k` (`k = N + 10 + ⌈16R₁⌉`, `Nat.le_ceil`). -/
theorem famK_ge (R₁ : ℝ) (N : ℕ) : 10 ≤ famK R₁ N ∧ 16 * R₁ + 10 ≤ famK R₁ N := by
  have h1 : 16 * R₁ ≤ (⌈16 * R₁⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : famK R₁ N = (N : ℝ) + 10 + ⌈16 * R₁⌉₊ := by
    simp [famK, famShift]; ring
  have h3 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have h4 : (0:ℝ) ≤ ⌈16 * R₁⌉₊ := Nat.cast_nonneg _
  constructor <;> linarith

/-- **Lemma.** The inequalities of `Params` for the family: `4 ≤ (5k/3)^{1/2}`, `0 < 3/(2πk)`,
`0 < 2R₁·3/(2πk) < 1/4`, `16·2R₁·3/(2πk) < 1` (for `R₁ > 0`: `48R₁/π < 16R₁ + 10 ≤ k`; use `famK_ge`,
`Real.pi_gt_three`). -/
theorem famParams_ineqs (R₁ : ℝ) (hR₁ : 0 < R₁) (N : ℕ) :
    4 * 1 ≤ Real.sqrt (5 * famK R₁ N / 3) ∧ 0 < 3 / (2 * π * famK R₁ N) ∧
      0 < 2 * R₁ * (3 / (2 * π * famK R₁ N)) ∧ 2 * R₁ * (3 / (2 * π * famK R₁ N)) < 1 / 4 ∧
      16 * (2 * R₁ * (3 / (2 * π * famK R₁ N))) < 1 := by
  have hk := famK_ge R₁ N
  have hpi := Real.pi_gt_three
  have hkpos : 0 < famK R₁ N := by linarith [hk.1]
  have hd : 0 < 2 * π * famK R₁ N := by positivity
  refine ⟨?_, by positivity, by positivity, ?_, ?_⟩
  · apply Real.le_sqrt_of_sq_le; nlinarith [hk.1]
  · have : 2 * R₁ * (3 / (2 * π * famK R₁ N)) = 3 * R₁ / (π * famK R₁ N) := by
      field_simp
    rw [this, div_lt_iff₀ (by positivity)]
    nlinarith [hk.2, mul_pos hR₁ hkpos]
  · have : 16 * (2 * R₁ * (3 / (2 * π * famK R₁ N))) = 48 * R₁ / (π * famK R₁ N) := by
      field_simp; ring
    rw [this, div_lt_one (by positivity)]
    nlinarith [hk.2, mul_pos hR₁ hkpos]

/-- The parameters of member `N` of the family. -/
noncomputable def famParams (R₁ : ℝ) (hR₁ : 0 < R₁) (N : ℕ) : Params where
  L2 := Real.sqrt (5 * famK R₁ N / 3)
  L3 := Real.sqrt (5 * famK R₁ N / 3)
  LT := 1
  gs := 3 / (2 * π * famK R₁ N)
  R := 2 * R₁ * (3 / (2 * π * famK R₁ N))
  r1 := 1 / 4
  LT_pos := one_pos
  L2_ge := (famParams_ineqs R₁ hR₁ N).1
  L3_ge := (famParams_ineqs R₁ hR₁ N).1
  gs_pos := (famParams_ineqs R₁ hR₁ N).2.1
  R_pos := (famParams_ineqs R₁ hR₁ N).2.2.1
  R_lt_r1 := (famParams_ineqs R₁ hR₁ N).2.2.2.1
  r1_le := by norm_num
  R_lt_LT := (famParams_ineqs R₁ hR₁ N).2.2.2.2

/-- **Lemma.** `g_s = 5m̃L_T²/π` for the family (`m̃ = 1/(2L₂²) = 3/(10k)`). -/
theorem famParams_gs (R₁ : ℝ) (hR₁ : 0 < R₁) (N : ℕ) :
    (famParams R₁ hR₁ N).gs = 5 * Scales.mt (famParams R₁ hR₁ N) * (famParams R₁ hR₁ N).LT ^ 2 / π := by
  have hk := famK_ge R₁ N
  have hkpos : 0 < famK R₁ N := by linarith [hk.1]
  have hs : Real.sqrt (5 * famK R₁ N / 3) ^ 2 = 5 * famK R₁ N / 3 := Real.sq_sqrt (by positivity)
  have hmt : Scales.mt (famParams R₁ hR₁ N) = 3 / (10 * famK R₁ N) := by
    simp only [Scales.mt, famParams]
    rw [show 2 * √(5 * famK R₁ N / 3) * √(5 * famK R₁ N / 3) = 2 * (5 * famK R₁ N / 3) by
      rw [mul_assoc, ← sq, hs]]
    field_simp
    norm_num
  rw [hmt]
  simp only [famParams]
  field_simp
  norm_num

/-- **Lemma.** The relations `FamilyScales` hold for any family whose parameters are `famParams`
(`L2_sq` with `N₁ = famShift R₁`, `R_eq` with `2R₁`, the others by `rfl`/`norm_num`, `famParams_gs`). -/
theorem familyScales_of_params {R₁ : ℝ} (hR₁ : 0 < R₁) {Is : ℕ → ConstructionInput}
    (hP : ∀ N, (Is N).P = famParams R₁ hR₁ N) : FamilyScales Is := by
  refine ⟨fun N => ?_, fun N => ?_, ⟨famShift R₁, fun N => ?_⟩, fun N => ?_,
    ⟨2 * R₁, by positivity, fun N => ?_⟩, fun N => ?_⟩
  · rw [hP]; rfl
  · rw [hP]; exact famParams_gs R₁ hR₁ N
  · rw [hP]
    have hk := famK_ge R₁ N
    have hkpos : 0 < famK R₁ N := by linarith [hk.1]
    show Real.sqrt (5 * famK R₁ N / 3) ^ 2 = 5 / 3 * famK R₁ N * 1 ^ 2
    rw [Real.sq_sqrt (by positivity)]
    simp only [famK]; ring
  · rw [hP]; show (1:ℝ) / 4 = 1 / 4; rfl
  · rw [hP]; show 2 * R₁ * (3 / (2 * π * famK R₁ N)) = 2 * R₁ * (3 / (2 * π * famK R₁ N))
    rfl
  · rw [hP]; exact (famParams_ineqs R₁ hR₁ N).2.2.2.2.le

/-- Helper: for `i, k ∈ {2,…,5}` (the coordinate coframes `η^i = dy^i`) the 2-form `dy^i ∧ dy^k` restricted
to `H°` exists as a smooth form with the stated constant-coefficient values. -/
theorem famEasy_exists_eta_ik (i k : Fin 6) (hi : i ≠ 0) (hi' : i ≠ 5) (hk : k ≠ 0) (hk' : k ≠ 5) :
    ∃ om : Form2, ∀ y (v : Fin 2 → E6), om.val y v =
      EuclideanSpace.proj i (v 0) * EuclideanSpace.proj k (v 1) -
        EuclideanSpace.proj k (v 0) * EuclideanSpace.proj i (v 1) := by
  have hsm : TauCeti.IsSmoothForm 𝓘(ℝ, E6) ∞ ((eta i).wedge (eta k)) :=
    TauCeti.IsSmoothForm.wedge (eta_smooth i) (eta_smooth k)
  refine ⟨TauCeti.SmoothForm.mpullback (Subtype.val : HcircOpens → H)
    (contMDiff_subtypeVal) ⟨_, hsm.mem_smoothBundleForms⟩, fun y v => ?_⟩
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  show (TauCeti.mpullback 𝓘(ℝ, E6) 𝓘(ℝ, E6) (Subtype.val : HcircOpens → H) ((eta i).wedge (eta k))) y _ = _
  rw [TauCeti.mpullback_subtype_val_apply]
  refine (TauCeti.RoughForm.wedge_apply_one_one (eta i) (eta k) (y : H) (v 0) (v 1)).trans ?_
  have e : ∀ j : Fin 6, j ≠ 0 → j ≠ 5 → ∀ (w : E6), (eta j) (y : H) ![w] = EuclideanSpace.proj j w := by
    intro j h0 h5 w
    rw [show (eta j (y : H)) = ContinuousAlternatingMap.ofSubsingleton ℝ E6 ℝ (0 : Fin 1) (etaLin (y : H) j) from rfl,
      etaLin_mid_apply j h0 h5]
    rfl
  simp only [e i hi hi', e k hk hk', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Lemma.** A smooth 2-form on `H°` equal to `dy² ∧ dy⁴` (constant coefficients:
smoothness from `isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply` or as `mextDeriv`/wedge of the
smooth coordinate 1-forms `eta 1`, `eta 3` restricted to the open set). -/
theorem exists_eta24 : ∃ om : Form2, IsEta24 om :=
  famEasy_exists_eta_ik 1 3 (by decide) (by decide) (by decide) (by decide)

/-- **Lemma.** As `exists_eta24`, for `dy³ ∧ dy⁵`. -/
theorem exists_eta35 : ∃ om : Form2, IsEta35 om :=
  famEasy_exists_eta_ik 2 4 (by decide) (by decide) (by decide) (by decide)

/-- **The family exists** (from L3's `exists_constructionInput'` and the lemmas above).
The only hypothesis is the Atiyah–Hitchin package `AH` (its field `R₁` is the radius of the end). -/
theorem exists_family (AH : AtiyahHitchinData) :
    ∃ Is : ℕ → ConstructionInput, FamilyScales Is ∧ (∀ N, HasPaperCurvature (Is N)) ∧
      ∀ N, (Is N).AH = AH := by
  have hR₁ : 0 < AH.R₁ := by linarith [AH.two_lt_R₁]
  obtain ⟨ω₂₄, h24⟩ := exists_eta24
  obtain ⟨ω₃₅, h35⟩ := exists_eta35
  have key : ∀ N : ℕ, ∃ I : ConstructionInput, I.P = famParams AH.R₁ hR₁ N ∧ HasPaperCurvature I ∧
      I.AH = AH := by
    intro N
    set P := famParams AH.R₁ hR₁ N with hPdef
    have hk := famK_ge AH.R₁ N
    have hpi := Real.pi_gt_three
    have hkpos : 0 < famK AH.R₁ N := by linarith [hk.1]
    have hgs : 0 < P.gs := P.gs_pos
    -- `g_s AH.R₁ < R = 2 AH.R₁ g_s`
    have hR : P.gs * AH.R₁ < P.R := by
      show 3 / (2 * π * famK AH.R₁ N) * AH.R₁ < 2 * AH.R₁ * (3 / (2 * π * famK AH.R₁ N))
      have hg : 0 < 3 / (2 * π * famK AH.R₁ N) := hgs
      nlinarith [mul_pos hg hR₁]
    have hFc : ChargeForm P.gs (curvF P) :=
      curvF_chargeForm' P rfl (famParams_gs AH.R₁ hR₁ N)
    obtain ⟨a, b, ha, hb, I, hIP, hIAH, hIF, hOdd⟩ :=
      Construction.PrequantumCert.exists_constructionInput'' P AH hR (curvF P) hFc (curvF_productMonopole P rfl)
        ω₂₄ ω₃₅ h24 h35
    refine ⟨I, hIP, ⟨⟨a, b, ω₂₄, ω₃₅, h24, h35, ha, hb, ?_⟩, hOdd⟩, hIAH⟩
    rw [hIF, hIP]
  choose Is hP hF hAH using key
  exact ⟨Is, familyScales_of_params hR₁ hP, hF, hAH⟩

end Approx
end EinsteinSmallDiameter
