import EinsteinSmallDiameter.Approx.ExtGammaDefsU

/-!
# Easy generic lemmas of `ExtGammaLeaves.lean`: `endReadU_congr`, `endReadU_add'`, `extDeriv_congr_nhds`,
`endCut_one`, `fam_shell_far`. Names carry the suffix `X1`.
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models
open EndDefs

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem iteratedFDeriv_congr_open_X1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Set E7)
    (hs : IsOpen s) (f g : E7 → F) (h : ∀ v ∈ s, f v = g v) (i : ℕ) (v : E7) (hv : v ∈ s) :
    iteratedFDeriv ℝ i f v = iteratedFDeriv ℝ i g v := by
  have : f =ᶠ[nhds v] g := Filter.eventuallyEq_of_mem (hs.mem_nhds hv) h
  exact (this.iteratedFDeriv ℝ i).eq_of_nhds

theorem holderENormOn_congr_X1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ) (s : Set E7)
    (hs : IsOpen s) (f g : E7 → F) (h : ∀ v ∈ s, f v = g v) :
    holderENormOn j 0 s f = holderENormOn j 0 s g := by
  unfold holderENormOn
  have h1 : s.domRestrict (iteratedFDeriv ℝ j f) = s.domRestrict (iteratedFDeriv ℝ j g) := by
    funext x
    exact iteratedFDeriv_congr_open_X1 s hs f g h j x x.2
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  refine iSup_congr fun x => iSup_congr fun hx => ?_
  rw [iteratedFDeriv_congr_open_X1 s hs f g h i x hx]

theorem endReadU_congr_X1 (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) {k : ℕ} (fo fo' : EndRough k)
    (j : ℕ) (e : ℝ) (h : ∀ v ∈ ball (0 : E7) 1, fo (ghChartW P n₀ north x₀ ψ₀ s v) = fo' (ghChartW P n₀ north x₀ ψ₀ s v))
    (hR : EndReadU P n₀ north x₀ ψ₀ s fo j e) : EndReadU P n₀ north x₀ ψ₀ s fo' j e := by
  have hg : ∀ v ∈ ball (0 : E7) 1, ghReadW P n₀ north x₀ ψ₀ s fo v = ghReadW P n₀ north x₀ ψ₀ s fo' v := by
    intro v hv
    unfold ghReadW
    rw [h v hv]
  refine ⟨hR.1.congr fun v hv => (hg v hv).symm, ?_⟩
  rw [← holderENormOn_congr_X1 j _ isOpen_ball _ _ hg]
  exact hR.2

/-- Additivity of `EndReadU`. The hypotheses `0 ≤ e, 0 ≤ e'` are needed: the statement is false for `e < 0` (take `fo = 0`, `e = -1`,
`fo'` with `EndReadU fo' j 1` but `EndReadU fo' j 0` false). -/
theorem endReadU_add'_X1 (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) {k : ℕ} (fo fo' : EndRough k)
    (j : ℕ) (e e' : ℝ) (he : 0 ≤ e) (he' : 0 ≤ e') (h : EndReadU P n₀ north x₀ ψ₀ s fo j e)
    (h' : EndReadU P n₀ north x₀ ψ₀ s fo' j e') :
    EndReadU P n₀ north x₀ ψ₀ s (fo + fo') j (e + e') := by
  have hg : ghReadW P n₀ north x₀ ψ₀ s (fo + fo') =
      ghReadW P n₀ north x₀ ψ₀ s fo + ghReadW P n₀ north x₀ ψ₀ s fo' := by
    funext v
    have hc : ∀ (a b : EndForm k) (L : E7 →L[ℝ] W), (a + b).compContinuousLinearMap L =
        a.compContinuousLinearMap L + b.compContinuousLinearMap L := by
      intro a b L; ext x; simp
    simp only [ghReadW, Pi.add_apply, hc, smul_add]
  rw [EndReadU, hg]
  refine ⟨h.1.add h'.1, ?_⟩
  rw [ENNReal.ofReal_add he he']
  refine le_trans ?_ (add_le_add h.2 h'.2)
  have key : holderENormOn j 0 (ball (0 : E7) 1) (ghReadW P n₀ north x₀ ψ₀ s fo + ghReadW P n₀ north x₀ ψ₀ s fo') ≤
      holderENormOn j 0 (ball (0 : E7) 1) (ghReadW P n₀ north x₀ ψ₀ s fo) +
      holderENormOn j 0 (ball (0 : E7) 1) (ghReadW P n₀ north x₀ ψ₀ s fo') := by
    unfold holderENormOn
    have hd : ∀ i, i ≤ j → ∀ v ∈ ball (0 : E7) 1, iteratedFDeriv ℝ i (ghReadW P n₀ north x₀ ψ₀ s fo +
        ghReadW P n₀ north x₀ ψ₀ s fo') v = iteratedFDeriv ℝ i (ghReadW P n₀ north x₀ ψ₀ s fo) v +
        iteratedFDeriv ℝ i (ghReadW P n₀ north x₀ ψ₀ s fo') v := by
      intro i hi v hv
      exact iteratedFDeriv_add_apply ((h.1.contDiffAt (isOpen_ball.mem_nhds hv)).of_le (by exact_mod_cast hi))
        ((h'.1.contDiffAt (isOpen_ball.mem_nhds hv)).of_le (by exact_mod_cast hi))
    have hsum : (∑ i ∈ Finset.range (j + 1), ⨆ x ∈ ball (0 : E7) 1, ‖iteratedFDeriv ℝ i (ghReadW P n₀ north x₀ ψ₀ s fo +
        ghReadW P n₀ north x₀ ψ₀ s fo') x‖ₑ) ≤
        (∑ i ∈ Finset.range (j + 1), ⨆ x ∈ ball (0 : E7) 1, ‖iteratedFDeriv ℝ i (ghReadW P n₀ north x₀ ψ₀ s fo) x‖ₑ) +
        ∑ i ∈ Finset.range (j + 1), ⨆ x ∈ ball (0 : E7) 1, ‖iteratedFDeriv ℝ i (ghReadW P n₀ north x₀ ψ₀ s fo') x‖ₑ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      refine iSup₂_le fun x hx => ?_
      rw [hd i (by simpa [Nat.lt_succ_iff] using hi) x hx]
      exact (eNorm_add_le _ _).trans (add_le_add (le_iSup₂ (f := fun x (_ : x ∈ ball (0 : E7) 1) =>
        ‖iteratedFDeriv ℝ i (ghReadW P n₀ north x₀ ψ₀ s fo) x‖ₑ) x hx) (le_iSup₂ (f := fun x (_ : x ∈ ball (0 : E7) 1) =>
        ‖iteratedFDeriv ℝ i (ghReadW P n₀ north x₀ ψ₀ s fo') x‖ₑ) x hx))
    have hH : eHolderNorm 0 ((ball (0 : E7) 1).domRestrict (iteratedFDeriv ℝ j (ghReadW P n₀ north x₀ ψ₀ s fo +
        ghReadW P n₀ north x₀ ψ₀ s fo'))) ≤ eHolderNorm 0 ((ball (0 : E7) 1).domRestrict
          (iteratedFDeriv ℝ j (ghReadW P n₀ north x₀ ψ₀ s fo))) + eHolderNorm 0 ((ball (0 : E7) 1).domRestrict
          (iteratedFDeriv ℝ j (ghReadW P n₀ north x₀ ψ₀ s fo'))) := by
      have : (ball (0 : E7) 1).domRestrict (iteratedFDeriv ℝ j (ghReadW P n₀ north x₀ ψ₀ s fo +
        ghReadW P n₀ north x₀ ψ₀ s fo')) = (ball (0 : E7) 1).domRestrict
          (iteratedFDeriv ℝ j (ghReadW P n₀ north x₀ ψ₀ s fo)) + (ball (0 : E7) 1).domRestrict
          (iteratedFDeriv ℝ j (ghReadW P n₀ north x₀ ψ₀ s fo')) := by
        funext x
        exact hd j le_rfl x x.2
      rw [this]
      exact eHolderNorm_add_le
    calc _ ≤ _ := add_le_add hsum hH
      _ = _ := by ring

  exact key

theorem extDeriv_congr_nhds_X1 {k : ℕ} (fo fo' : EndRough k) (w : W) (h : fo =ᶠ[nhds w] fo') :
    extDeriv fo w = extDeriv fo' w := by
  unfold extDeriv
  rw [h.fderiv_eq]

theorem endCut_one_X1 (P : Params) (z : C2) (h : Scales.rc P / 4 ≤ P.gs * sqNorm z) : endCut P z = 1 := by
  unfold endCut
  apply Real.smoothTransition.one_of_one_le
  have hr : 0 < Scales.rc P := by unfold Scales.rc; linarith [P.LT_pos]
  rw [le_sub_iff_add_le, show (1:ℝ) + 1 = 2 by norm_num, le_div_iff₀ hr]
  nlinarith

theorem fam_shell_far_X1 {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → 64 * (Is N).P.gs * (Is N).AH.R₁ < Scales.rc (Is N).P ∧
      Scales.mt (Is N).P * (2 * Scales.rc (Is N).P) ≤ 1 := by
  obtain ⟨N₁, hN₁⟩ := hI.L2_sq
  set R := (Is 0).AH.R₁ with hR
  have hR2 : 2 < R := (Is 0).AH.two_lt_R₁
  refine ⟨⌈256 * R⌉₊ + 1, fun N hN => ?_⟩
  set P := (Is N).P with hP
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hL3 : P.L3 = P.L2 := (hI.L2_eq_L3 N).symm
  have hn : (⌈256 * R⌉₊ + 1 : ℝ) ≤ ((N + N₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈256 * R⌉₊ + 1 ≤ N + N₁)
  have hRc : 256 * R ≤ ⌈256 * R⌉₊ := Nat.le_ceil (256 * R)
  set n : ℝ := ((N + N₁ : ℕ) : ℝ) with hnn
  have hnpos : 0 < n := by linarith
  have hsq := hN₁ N
  have hmt : Scales.mt P = P.LT / (2 * P.L2 ^ 2) := by
    unfold Scales.mt; rw [hL3]; ring
  have hgs : P.gs = 3 * P.LT / (2 * Real.pi * n) := by
    rw [hI.gs_eq N, hmt]
    have : P.L2 ^ 2 = 5 / 3 * n * P.LT ^ 2 := hsq
    rw [this]
    have := Real.pi_pos
    field_simp
    ring
  have hrc : Scales.rc P = P.LT / 8 := rfl
  constructor
  · rw [(hY N), hrc, hgs]
    have := Real.pi_gt_three
    rw [← hR]
    rw [show 64 * (3 * P.LT / (2 * Real.pi * n)) * R = P.LT * (96 * R / (Real.pi * n)) by field_simp; ring]
    rw [show P.LT / 8 = P.LT * (1 / 8) by ring]
    refine mul_lt_mul_of_pos_left ?_ hLT
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos hnpos (by linarith : (0:ℝ) < R)]
  · rw [hmt, hrc]
    have : P.L2 ^ 2 = 5 / 3 * n * P.LT ^ 2 := hsq
    rw [this]
    rw [show P.LT / (2 * (5 / 3 * n * P.LT ^ 2)) * (2 * (P.LT / 8)) = 3 / (40 * n) by field_simp; ring]
    rw [div_le_one (by positivity)]
    linarith

end Approx
end EinsteinSmallDiameter
