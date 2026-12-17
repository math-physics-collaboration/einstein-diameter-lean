import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN3a
import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN3b
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrAlg
import EinsteinSmallDiameter.Approx.ExtGammaDefsU

/-!
# Near-plane coframe, file c: `arrN_Tjets` from the two coframe bounds (assembly; the bounds are the lemmas `N3Src`, `N3End`)

`N3Src` (source coframe `M₁ = s⁻¹ cofrMap Ψup` on `B(v, 13/10 rad)`: `C³`, jets `≤ B rad^{-j}`, lower bound) and `N3End` (end coframe
`M₂ = s'⁻¹ cofrMap Λ` on the unit ball: `C³`, jets `≤ B`, lower bound) are the two geometric inputs; `n3_main` derives from
them, `n3_core` (file a) and the deck identity (file b) the conclusion of `arrN_Tjets` (with `ArrNFrame` unfolded, because
`ArrNear2` cannot be imported here).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear
namespace N3

open Construction Existence Nil Models AHEndModel EndDefs

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- `1/(2R) ≤ rad v ≤ 1` for `v ∈ Adm R`, `R ≥ 1/2` (copy of `ArrNear.rad_bounds`, which this file cannot import). -/
theorem n3_rad_bounds (m : FlatModel) {R : ℝ} (hR : 1 / 2 ≤ R) {v : E7} (hv : v ∈ m.Adm R) :
    1 / (2 * R) ≤ m.rad v ∧ m.rad v ≤ 1 := by
  have hd : 1 / R ≤ infDist v m.L := hv.2
  have hR0 : 0 < R := by linarith
  refine ⟨?_, min_le_left _ _⟩
  show 1 / (2 * R) ≤ min 1 (infDist v m.L / 2)
  refine le_min ?_ ?_
  · rw [div_le_one (by positivity)]; linarith
  · have : 1 / (2 * R) = (1 / R) / 2 := by field_simp
    rw [this]; linarith

/-- **(S) The source coframe**: `M₁(q) = s⁻¹ (θ̃, e)(Ψup q) ∘ DΨup(q)` on `B(v, 13/10 rad v)`. -/
def N3Src (hI : FamilyScales Is) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) : Prop :=
  ∃ (N₁ : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
    ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
    ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm,
      ContDiffOn ℝ 3 (fun q => (hiS hI Sf k p₀)⁻¹ • cofrMap (Is (k + Sf.N₀))
        (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v) q)
        (ball v (13 / 10 * (arrM hI Sf k p₀ fr).rad v)) ∧
      (∀ q ∈ ball v (13 / 10 * (arrM hI Sf k p₀ fr).rad v), ∀ j ≤ 3,
        ‖iteratedFDeriv ℝ j (fun q => (hiS hI Sf k p₀)⁻¹ • cofrMap (Is (k + Sf.N₀))
          (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v) q) q‖ ≤
          B * ((arrM hI Sf k p₀ fr).rad v)⁻¹ ^ j) ∧
      ∀ q ∈ ball v (13 / 10 * (arrM hI Sf k p₀ fr).rad v), ∀ w : E7,
        B⁻¹ * ‖w‖ ≤ ‖((hiS hI Sf k p₀)⁻¹ • cofrMap (Is (k + Sf.N₀))
          (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v) q) w‖

/-- **(E) The end coframe**: `M₂(w) = s'⁻¹ (θ̃, e)(Λ w) ∘ DΛ(w)` on the unit ball (same hypotheses as `arrN_GE`). -/
def N3End (Is : ℕ → ConstructionInput) : Prop :=
  ∃ (B : ℝ) (N₀ : ℕ), 1 ≤ B ∧ ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s' : ℝ)
    (Φ : E7 → CoreCover (Is N).P (Is N).AH) (Λ : E7 → BulkCover (Is N).D),
    ContMDiff 𝓘₇ 𝓘₇ ∞ Φ → GHPt (Is N).P (Is N).AH north x₀ s' (2 * Scales.rc (Is N).P) →
    2 * s' ≤ (Is N).P.gs * ‖x₀‖ →
    (∀ w ∈ ball (0 : E7) 1, (Φ w).1 = endChartU (Is N).P (Is N).AH n₀ north x₀ ψ₀ s' w) →
    ContMDiffOn 𝓘₇ 𝓘₇ ∞ Λ (ball 0 1) →
    (∀ w ∈ ball (0 : E7) 1, (Λ w).1 = (Is N).N.lift Fm (ghChartW (Is N).P n₀ north x₀ ψ₀ s' w)) →
    ContDiffOn ℝ 3 (fun w => s'⁻¹ • cofrMap (Is N) Λ w) (ball 0 1) ∧
    (∀ w ∈ ball (0 : E7) 1, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun w => s'⁻¹ • cofrMap (Is N) Λ w) w‖ ≤ B) ∧
    ∀ w ∈ ball (0 : E7) 1, ∀ v : E7, B⁻¹ * ‖v‖ ≤ ‖(s'⁻¹ • cofrMap (Is N) Λ w) v‖

set_option maxHeartbeats 800000 in
/-- **`arrN_Tjets` from (S) and (E).** The hypothesis `hfrm` is `ArrNFrame …` unfolded. -/
theorem n3_main (hI : FamilyScales Is) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) (Cg : ℝ)
    (hS : N3Src hI C K Kt Cp) (hE : N3End Is) :
    ∃ (N₁ : ℕ) (Cn : ℝ), 1 ≤ Cn ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v),
      ∀ (Fm : Fam) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s' : ℝ)
        (Φ : E7 → CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (Λ : E7 → BulkCover (Is (k + Sf.N₀)).D)
        (h : Pihat) (T : E7 → E7) (U : Set E7),
        (ContMDiff 𝓘₇ 𝓘₇ ∞ Φ ∧ (∀ w ∈ ball (0 : E7) 1, (Φ w).1 = endChartU (Is (k + Sf.N₀)).P
              (Is (k + Sf.N₀)).AH n₀ north x₀ ψ₀ s' w) ∧
            GHPt (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH north x₀ s' (2 * Scales.rc (Is (k + Sf.N₀)).P) ∧
            2 * s' ≤ (Is (k + Sf.N₀)).P.gs * ‖x₀‖ ∧
            ContMDiffOn 𝓘₇ 𝓘₇ ∞ Λ (ball 0 1) ∧
            (∀ w ∈ ball (0 : E7) 1, (Λ w).1 = (Is (k + Sf.N₀)).N.lift Fm
              (ghChartW (Is (k + Sf.N₀)).P n₀ north x₀ ψ₀ s' w)) ∧
            (∀ w ∈ ball (0 : E7) 1, coreMap (Is (k + Sf.N₀)) Fm (Φ w) = bulkMap (Is (k + Sf.N₀)) (Λ w)) ∧
            IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ T U ∧ (∀ q ∈ U, T q ∈ ball (0 : E7) 1) ∧
            ∀ q ∈ U, arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v q = h • Λ (T q)) →
        s' ≤ hiS hI Sf k p₀ → s' ≤ Cg * (hiS hI Sf k p₀ * (arrM hI Sf k p₀ fr).rad v) →
        ∃ U' ⊆ U, IsOpen U' ∧ p ∈ U' ∧
          (∀ q ∈ U', ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j T q‖ ≤ Cn * (hiS hI Sf k p₀ / s') ^ j) ∧
          ∀ q ∈ U', ∀ w : E7, ‖w‖ ≤ Cn * (s' / hiS hI Sf k p₀) * ‖fderiv ℝ T q w‖ := by
  obtain ⟨N₁S, BS, hBS, hSrc⟩ := hS
  obtain ⟨BE, N₀E, hBE, hEnd⟩ := hE
  set B : ℝ := max BS BE with hB
  have hB1 : 1 ≤ B := le_trans hBS (le_max_left _ _)
  have hBSB : BS ≤ B := le_max_left _ _
  have hBEB : BE ≤ B := le_max_right _ _
  have hB0 : 0 < B := by linarith
  have hBS0 : 0 < BS := by linarith
  have hBE0 : 0 < BE := by linarith
  by_cases hCg : 0 < Cg
  · obtain ⟨Cn₀, hCn₀0, hcore⟩ := n3_core B Cg hB1 hCg
    refine ⟨max N₁S N₀E, max 1 (Cn₀ * (1 + Cg) ^ 4 + Cn₀), le_max_left _ _, fun Sf hT k p₀ fr Rm hA v hv p hp
      Fm n₀ north x₀ ψ₀ s' Φ Λ h T U hfrm hs's hs'rad => ?_⟩
    obtain ⟨hΦ, hΦe, hGH, h2s, hΛ, hΛl, hcb, hUo, hpU, hTsm, hTU, hfac⟩ := hfrm
    have hN : max N₁S N₀E ≤ Sf.N₀ := hT.2.2.2
    have hTS : TailHyp C K Kt Cp N₁S Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (le_max_left _ _) hN⟩
    have hNe : N₀E ≤ k + Sf.N₀ := le_trans (le_trans (le_max_right _ _) hN) (Nat.le_add_left _ _)
    obtain ⟨hM1c, hM1j, hM1l⟩ := hSrc Sf hTS k p₀ fr Rm hA v hv
    obtain ⟨hM2c, hM2j, hM2l⟩ := hEnd (k + Sf.N₀) hNe Fm n₀ north x₀ ψ₀ s' Φ Λ hΦ hGH h2s hΦe hΛ hΛl
    set s := hiS hI Sf k p₀ with hsdef
    set r := (arrM hI Sf k p₀ fr).rad v with hrdef
    have hs0 : 0 < s := (hi_scale hI Sf k p₀).pos
    have hs'0 : 0 < s' := hGH.1
    obtain ⟨hr1, hr2⟩ := n3_rad_bounds (arrM hI Sf k p₀ fr) (by linarith [hA.2.1]) hv
    have hr0 : 0 < r := lt_of_lt_of_le (by have := hA.2.1; positivity) hr1
    set c := s / s' with hc
    have hc0 : 0 < c := div_pos hs0 hs'0
    have hcr : 1 ≤ Cg * (c * r) := by
      have : s' ≤ Cg * (s * r) := hs'rad
      rw [hc, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hs'0]
      linarith
    set Ψ := arrUp (Is (k + Sf.N₀)) p₀ fr s (arrM hI Sf k p₀ fr) v with hΨ
    set S : Set E7 := ball v (13 / 10 * r) with hS
    set U' : Set E7 := U ∩ ball v r with hU'
    have hU'o : IsOpen U' := hUo.inter isOpen_ball
    have hpU' : p ∈ U' := ⟨hpU, hp⟩
    have hUS : ∀ q ∈ U', ball q (3 / 10 * r) ⊆ S := by
      intro q hq y hy
      have h1 : dist q v < r := hq.2
      have h2 : dist y q < 3 / 10 * r := hy
      show dist y v < 13 / 10 * r
      calc dist y v ≤ dist y q + dist q v := dist_triangle _ _ _
        _ < 13 / 10 * r := by linarith
    have hid := n3_cofr_identity (Is (k + Sf.N₀)) h Ψ Λ T U hUo hΛ hTsm hTU hfac
    have hid' : ∀ q ∈ U', pullAlt (fderiv ℝ T q) (pullAlt (s'⁻¹ • cofrMap (Is (k + Sf.N₀)) Λ (T q)) stdPhi) =
        c ^ 3 • pullAlt (s⁻¹ • cofrMap (Is (k + Sf.N₀)) Ψ q) stdPhi := by
      intro q hq
      rw [Phi1RR2.pullAlt_smul', Phi1RR2.pullAlt_smul', pullAlt_smul_right, hid q hq.1, smul_smul, hc]
      congr 1
      field_simp
    have hT' : ContDiffOn ℝ ∞ T U' := hTsm.mono inter_subset_left
    have hTU' : ∀ q ∈ U', T q ∈ ball (0 : E7) 1 := fun q hq => hTU q hq.1
    have hM1c' := hM1c.mono (subset_refl S)
    have hres := hcore (fun q => s⁻¹ • cofrMap (Is (k + Sf.N₀)) Ψ q) (fun w => s'⁻¹ • cofrMap (Is (k + Sf.N₀)) Λ w)
      S U' T r c hr0 hc0 hcr isOpen_ball hU'o hUS hM1c
      (fun q hq j hj => (hM1j q hq j hj).trans (by gcongr))
      (fun q hq w => le_trans (mul_le_mul_of_nonneg_right ((inv_le_inv₀ hB0 hBS0).2 hBSB) (norm_nonneg _))
        (hM1l q hq w))
      hM2c (fun w hw j hj => (hM2j w hw j hj).trans hBEB)
      (fun w hw v' => le_trans (mul_le_mul_of_nonneg_right ((inv_le_inv₀ hB0 hBE0).2 hBEB) (norm_nonneg _))
        (hM2l w hw v'))
      hT' hTU' hid'
    refine ⟨U', inter_subset_left, hU'o, hpU', fun q hq j hj1 hj4 => ?_, fun q hq w => ?_⟩
    · obtain ⟨h1, -⟩ := hres q hq
      refine (h1 j hj1 hj4).trans ?_
      have hrc : r⁻¹ ≤ Cg * c := by
        rw [inv_le_iff_one_le_mul₀ hr0]; nlinarith
      have hcc : c + r⁻¹ ≤ (1 + Cg) * c := by nlinarith
      have h1c : 1 ≤ c ^ 0 := by simp
      calc Cn₀ * (c + r⁻¹) ^ j ≤ Cn₀ * ((1 + Cg) * c) ^ j := by gcongr
        _ = Cn₀ * (1 + Cg) ^ j * c ^ j := by rw [mul_pow]; ring
        _ ≤ (max 1 (Cn₀ * (1 + Cg) ^ 4 + Cn₀)) * c ^ j := by
            have hg1 : 1 ≤ 1 + Cg := by linarith
            have : (1 + Cg) ^ j ≤ (1 + Cg) ^ 4 := pow_le_pow_right₀ hg1 hj4
            have : Cn₀ * (1 + Cg) ^ j ≤ Cn₀ * (1 + Cg) ^ 4 := by gcongr
            have : 0 ≤ c ^ j := by positivity
            have hm : Cn₀ * (1 + Cg) ^ 4 + Cn₀ ≤ max 1 (Cn₀ * (1 + Cg) ^ 4 + Cn₀) := le_max_right _ _
            nlinarith
    · obtain ⟨-, h2⟩ := hres q hq
      refine (h2 w).trans ?_
      have : Cn₀ ≤ max 1 (Cn₀ * (1 + Cg) ^ 4 + Cn₀) := by
        have : 0 ≤ Cn₀ * (1 + Cg) ^ 4 := by positivity
        exact le_trans (by linarith) (le_max_right _ _)
      rw [hc, inv_div]
      gcongr
  · refine ⟨0, 1, le_rfl, fun Sf hT k p₀ fr Rm hA v hv p hp Fm n₀ north x₀ ψ₀ s' Φ Λ h T U hfrm hs's hs'rad => ?_⟩
    exfalso
    obtain ⟨-, -, hGH, -⟩ := hfrm
    have hs0 : 0 < hiS hI Sf k p₀ := (hi_scale hI Sf k p₀).pos
    obtain ⟨hr1, -⟩ := n3_rad_bounds (arrM hI Sf k p₀ fr) (by linarith [hA.2.1]) hv
    have hr0 : 0 < (arrM hI Sf k p₀ fr).rad v := lt_of_lt_of_le (by have := hA.2.1; positivity) hr1
    have : Cg * (hiS hI Sf k p₀ * (arrM hI Sf k p₀ fr).rad v) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hCg) (by positivity)
    linarith [hGH.1]

end N3
end ArrNear
end Approx
end EinsteinSmallDiameter
