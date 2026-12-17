import EinsteinSmallDiameter.Existence.HolderComp
import EinsteinSmallDiameter.Existence.PackageSplit1AuxE
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Difference estimates `‖G∘a - G∘b‖_{C^{0,α}} ≤ C ‖a - b‖_{C^{0,α}}` for `a, b` only Hölder

Generic tool. `G` is `C²` on an open set `P` of a finite-dimensional space `V`,
`K ⊆ P` compact. The averaged derivative `hdAvg G x y = ∫₀¹ DG(y + t(x-y)) dt` (a single `→L`) satisfies
`G x - G y = hdAvg G x y (x - y)` whenever the segment lies in `P`; for `x ∈ K`, `‖y - x‖ ≤ r₁` the
segment lies in the compact thickening `K' ⊆ P`, where `DG` is bounded and Lipschitz.
Consequently (`hd_diff`) for `a, b` with values in `K`, resp. within `r₁` of `a`:
`‖G∘a - G∘b‖_{C^{0,α}(s)} ≤ (M₀ + L (‖a‖ + ‖b‖)) ‖a - b‖_{C^{0,α}(s)}`.
-/

open Metric Set MeasureTheory
open scoped NNReal ENNReal ContDiff Topology

namespace EinsteinSmallDiameter
namespace Existence
namespace HolderDiff
set_option linter.unusedSectionVars false

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A `C¹` map on an open set is Lipschitz on each compact subset. -/
theorem hd_lip {f : V → W} {P K : Set V} (hP : IsOpen P) (hf : ContDiffOn ℝ 1 f P)
    (hK : IsCompact K) (hKP : K ⊆ P) : ∃ L : ℝ≥0, LipschitzOnWith L f K := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK ?_
  intro x hx
  have hat : ContDiffAt ℝ 1 f x := hf.contDiffAt (hP.mem_nhds (hKP hx))
  obtain ⟨L, t, ht, hL⟩ := hat.exists_lipschitzOnWith
  exact ⟨L, t, nhdsWithin_le_nhds ht, hL⟩

/-- The averaged derivative `∫₀¹ DG(y + t(x - y)) dt`. -/
noncomputable def hdAvg (G : V → W) (x y : V) : V →L[ℝ] W :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ G (y + t • (x - y))

section avg
variable [CompleteSpace W]

theorem hd_cont_seg {G : V → W} {P : Set V} (hP : IsOpen P) (hG : ContDiffOn ℝ 1 G P) {x y : V}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ P) :
    ContinuousOn (fun t : ℝ => fderiv ℝ G (y + t • (x - y))) (Icc 0 1) := by
  have hD : ContinuousOn (fderiv ℝ G) P := hG.continuousOn_fderiv_of_isOpen hP le_rfl
  refine hD.comp (by fun_prop) hseg

theorem hd_mvt {G : V → W} {P : Set V} (hP : IsOpen P) (hG : ContDiffOn ℝ 1 G P) {x y : V}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ P) :
    G x - G y = hdAvg G x y (x - y) := by
  have hint : IntervalIntegrable (fun t : ℝ => fderiv ℝ G (y + t • (x - y))) volume 0 1 :=
    (hd_cont_seg hP hG hseg).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun t : ℝ => fderiv ℝ G (y + t • (x - y)) (x - y)) volume 0 1 :=
    (((hd_cont_seg hP hG hseg).clm_apply continuousOn_const)).intervalIntegrable_of_Icc zero_le_one
  have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => G (y + t • (x - y)))
      (fderiv ℝ G (y + t • (x - y)) (x - y)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hz : y + t • (x - y) ∈ P := hseg t ht
    have hGd : DifferentiableAt ℝ G (y + t • (x - y)) :=
      (hG.differentiableOn one_ne_zero _ hz).differentiableAt (hP.mem_nhds hz)
    have h1 : HasDerivAt (fun t : ℝ => y + t • (x - y)) (x - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    exact hGd.hasFDerivAt.comp_hasDerivAt t h1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint2
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at h
  rw [← h, hdAvg, ContinuousLinearMap.intervalIntegral_apply hint]

end avg

section props
variable [CompleteSpace W] [FiniteDimensional ℝ V]

/-- Properties of `hdAvg` for `x ∈ K`, `‖y - x‖ ≤ r₁`: mean value formula, bound, Lipschitz bound. -/
theorem hd_avg_props {G : V → W} {P K : Set V} (hP : IsOpen P) (hG : ContDiffOn ℝ 2 G P)
    (hK : IsCompact K) (hKP : K ⊆ P) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ M0 L : ℝ, 0 ≤ M0 ∧ 0 ≤ L ∧ ∀ x y x' y' : V, x ∈ K → x' ∈ K →
      ‖y - x‖ ≤ r₁ → ‖y' - x'‖ ≤ r₁ →
      G x - G y = hdAvg G x y (x - y) ∧ ‖hdAvg G x y‖ ≤ M0 ∧
      ‖hdAvg G x y - hdAvg G x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖) := by
  obtain ⟨r₁, hr₁, hKt⟩ := hK.exists_cthickening_subset_open hP hKP
  have hK' : IsCompact (cthickening r₁ K) := hK.cthickening
  have hG1 : ContDiffOn ℝ 1 G P := hG.of_le (by norm_num)
  have hD1 : ContDiffOn ℝ 1 (fderiv ℝ G) P := hG.fderiv_of_isOpen hP (m := 1) (by norm_num)
  have hDc : ContinuousOn (fderiv ℝ G) P := hG1.continuousOn_fderiv_of_isOpen hP le_rfl
  obtain ⟨M0, hM0⟩ := hK'.exists_bound_of_continuousOn (hDc.mono hKt)
  obtain ⟨L, hL⟩ := hd_lip hP hD1 hK' hKt
  have hM0' : ∀ z ∈ cthickening r₁ K, ‖fderiv ℝ G z‖ ≤ max M0 0 := fun z hz => (hM0 z hz).trans (le_max_left _ _)
  have hseg : ∀ x y : V, x ∈ K → ‖y - x‖ ≤ r₁ → ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ cthickening r₁ K := by
    intro x y hx hxy t ht
    refine mem_cthickening_of_dist_le _ x r₁ K hx ?_
    rw [dist_eq_norm]
    have : y + t • (x - y) - x = (1 - t) • (y - x) := by
      rw [sub_smul, one_smul, smul_sub, smul_sub]; abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
    calc (1 - t) * ‖y - x‖ ≤ 1 * r₁ := by
          apply mul_le_mul (by linarith [ht.1]) hxy (norm_nonneg _) zero_le_one
      _ = r₁ := one_mul _
  refine ⟨r₁, hr₁, max M0 0, L, le_max_right _ _, L.2, ?_⟩
  intro x y x' y' hx hx' hxy hxy'
  have hs := hseg x y hx hxy
  have hs' := hseg x' y' hx' hxy'
  refine ⟨hd_mvt hP hG1 (fun t ht => hKt (hs t ht)), ?_, ?_⟩
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun t : ℝ => fderiv ℝ G (y + t • (x - y))) (C := max M0 0) (fun t ht => by
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
        exact hM0' _ (hs t ht'))
    simpa [hdAvg] using this
  · have hi : IntervalIntegrable (fun t : ℝ => fderiv ℝ G (y + t • (x - y))) volume 0 1 :=
      (hd_cont_seg hP hG1 (fun t ht => hKt (hs t ht))).intervalIntegrable_of_Icc zero_le_one
    have hi' : IntervalIntegrable (fun t : ℝ => fderiv ℝ G (y' + t • (x' - y'))) volume 0 1 :=
      (hd_cont_seg hP hG1 (fun t ht => hKt (hs' t ht))).intervalIntegrable_of_Icc zero_le_one
    unfold hdAvg
    rw [← intervalIntegral.integral_sub hi hi']
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun t : ℝ => fderiv ℝ G (y + t • (x - y)) - fderiv ℝ G (y' + t • (x' - y')))
      (C := L * (‖x - x'‖ + ‖y - y'‖)) (fun t ht => by
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
        have h1 := hL.norm_sub_le (hs t ht') (hs' t ht')
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ L.2)
        have e : y + t • (x - y) - (y' + t • (x' - y')) = (1 - t) • (y - y') + t • (x - x') := by
          rw [sub_smul, one_smul, smul_sub, smul_sub, smul_sub]; module
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht'.2]),
          abs_of_nonneg ht'.1]
        nlinarith [norm_nonneg (y - y'), norm_nonneg (x - x'), ht'.1, ht'.2])
    simpa using this

end props

/-- Points near a compact subset of an open set stay in the open set (uniform radius). -/
theorem hd_near {P K : Set V} [FiniteDimensional ℝ V] (hP : IsOpen P) (hK : IsCompact K) (hKP : K ⊆ P) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ y : V, ‖y - x‖ ≤ r → y ∈ P := by
  obtain ⟨r, hr, hKt⟩ := hK.exists_cthickening_subset_open hP hKP
  refine ⟨r, hr, fun x hx y hxy => hKt ?_⟩
  exact mem_cthickening_of_dist_le y x r K hx (by rwa [dist_eq_norm])

section holder
variable [CompleteSpace W] [FiniteDimensional ℝ V]

/-- **The difference estimate.** `G ∈ C²(P)`, `K ⊆ P` compact: there are `r₁ > 0`, `M₀, L ≥ 0` such that
for `a, b : E7 → V`, `a ∈ K` on `s`, `‖b - a‖ ≤ r₁` on `s`:
`‖G∘a - G∘b‖_{C^{0,α}(s)} ≤ (M₀ + L(‖a‖_{C^{0,α}} + ‖b‖_{C^{0,α}})) ‖a - b‖_{C^{0,α}(s)}`.
Only `C^{0,α}` regularity of `a, b` is used. -/
theorem hd_diff {G : V → W} {P K : Set V} (hP : IsOpen P) (hG : ContDiffOn ℝ 2 G P)
    (hK : IsCompact K) (hKP : K ⊆ P) (α : ℝ≥0) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ M0 L : ℝ, 0 ≤ M0 ∧ 0 ≤ L ∧ ∀ (s : Set E7) (a b : E7 → V),
      (∀ x ∈ s, a x ∈ K) → (∀ x ∈ s, ‖b x - a x‖ ≤ r₁) →
      holderENormOn 0 α s (fun x => G (a x) - G (b x)) ≤
        (ENNReal.ofReal M0 + ENNReal.ofReal L * (holderENormOn 0 α s a + holderENormOn 0 α s b)) *
          holderENormOn 0 α s (fun x => a x - b x) := by
  obtain ⟨r₁, hr₁, M0, L, hM0, hL, hprop⟩ := hd_avg_props hP hG hK hKP
  refine ⟨r₁, hr₁, M0, L, hM0, hL, ?_⟩
  intro s a b haK hab
  set Gb : E7 → (V →L[ℝ] W) := fun p => hdAvg G (a p) (b p) with hGb
  have hcongr : holderENormOn 0 α s (fun x => G (a x) - G (b x)) =
      holderENormOn 0 α s (fun x => (Gb x) (a x - b x)) := by
    refine gh_h0_congr α s fun x hx => ?_
    exact (hprop (a x) (b x) (a x) (b x) (haK x hx) (haK x hx) (hab x hx) (hab x hx)).1
  have hbd : holderENormOn 0 α s Gb ≤
      ENNReal.ofReal M0 + ENNReal.ofReal L * (holderENormOn 0 α s a + holderENormOn 0 α s b) := by
    rw [holderENormOn_zero_eq]
    have e1 : (⨆ x ∈ s, ‖Gb x‖ₑ) ≤ ENNReal.ofReal M0 := by
      refine iSup₂_le fun x hx => ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        (hprop (a x) (b x) (a x) (b x) (haK x hx) (haK x hx) (hab x hx) (hab x hx)).2.1
    have e2 : eHolderNorm α (s.domRestrict Gb) ≤
        ENNReal.ofReal L * (holderENormOn 0 α s a + holderENormOn 0 α s b) := by
      refine holder_domRestrict_le fun x hx y hy => ?_
      rw [eDist_eq_eNorm_sub, ← ofReal_norm]
      have h1 := (hprop (a x) (b x) (a y) (b y) (haK x hx) (haK y hy) (hab x hx) (hab y hy)).2.2
      have h2 : ENNReal.ofReal ‖Gb x - Gb y‖ ≤ ENNReal.ofReal L * (ENNReal.ofReal ‖a x - a y‖ +
          ENNReal.ofReal ‖b x - b y‖) := by
        refine (ENNReal.ofReal_le_ofReal h1).trans ?_
        rw [ENNReal.ofReal_mul hL, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      refine h2.trans ?_
      have ha := edist_le_holder_domRestrict (α := α) (s := s) a hx hy
      have hb := edist_le_holder_domRestrict (α := α) (s := s) b hx hy
      rw [eDist_eq_eNorm_sub, ← ofReal_norm] at ha hb
      have hA : eHolderNorm α (s.domRestrict a) ≤ holderENormOn 0 α s a := by
        rw [holderENormOn_zero_eq]; exact le_add_self
      have hB : eHolderNorm α (s.domRestrict b) ≤ holderENormOn 0 α s b := by
        rw [holderENormOn_zero_eq]; exact le_add_self
      calc ENNReal.ofReal L * (ENNReal.ofReal ‖a x - a y‖ + ENNReal.ofReal ‖b x - b y‖)
          ≤ ENNReal.ofReal L * (eHolderNorm α (s.domRestrict a) * edist x y ^ (α : ℝ) +
            eHolderNorm α (s.domRestrict b) * edist x y ^ (α : ℝ)) := by gcongr
        _ ≤ ENNReal.ofReal L * ((holderENormOn 0 α s a + holderENormOn 0 α s b) * edist x y ^ (α : ℝ)) := by
            rw [← add_mul]; gcongr
        _ = _ := by ring
    exact add_le_add e1 e2
  rw [hcongr]
  have hn : ∀ (A : V →L[ℝ] W) (v : V), ‖A v‖ₑ ≤ 1 * ‖A‖ₑ * ‖v‖ₑ := by
    intro A v
    rw [one_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (A.le_opNorm v)
  have hprod := HolderComp.hc_h0_bilF α s (fun (A : V →L[ℝ] W) (v : V) => A v)
    (m := 1) (fun A A' v v' => by simp) hn Gb (fun x => a x - b x)
  refine hprod.trans ?_
  rw [one_mul]
  exact mul_le_mul' hbd le_rfl

end holder

end HolderDiff
end Existence
end EinsteinSmallDiameter
