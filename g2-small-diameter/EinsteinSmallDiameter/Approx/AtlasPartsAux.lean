import EinsteinSmallDiameter.Existence.HolderBall
import EinsteinSmallDiameter.Existence.SpacesWeighted

open Metric Set
open scoped NNReal ENNReal ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Existence
namespace AtlasPartsAux

variable {F F₁ F₂ F₃ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

/-- `C²` (Hölder exponent `0`) controls `C^{1,α}` on a ball of radius `≤ 1`. -/
theorem apa_c2_c1 {α : ℝ≥0} (hα : α ≤ 1) {c : E7} {r : ℝ} (hr : r ≤ 1) {f : E7 → F}
    (hf : ContDiffOn ℝ 2 f (ball c r)) :
    holderENormOn 1 α (ball c r) f ≤ 2 * holderENormOn 2 0 (ball c r) f := by
  have hdf : DifferentiableOn ℝ (fderiv ℝ f) (ball c r) := by
    have := hf.fderivWithin (m := 1) (isOpen_ball.uniqueDiffOn) (by norm_num)
    exact (this.congr fun x hx => (fderivWithin_of_isOpen isOpen_ball hx).symm).differentiableOn
      one_ne_zero
  have hH := eHolderNorm_le_two_mul_sup_fderiv hα hr hdf
  rw [holderENormOn_one_eq]
  have hS1 : (⨆ x ∈ ball c r, ‖fderiv ℝ f x‖ₑ) ≤ ⨆ x ∈ ball c r, ‖iteratedFDeriv ℝ 1 f x‖ₑ := by
    refine iSup₂_mono fun x hx => ?_
    rw [iteratedFDeriv_one_eq', ← ofReal_norm, ← ofReal_norm, LinearIsometryEquiv.norm_map]
  have hS2 : (⨆ x ∈ ball c r, ‖fderiv ℝ (fderiv ℝ f) x‖ₑ) ≤
      ⨆ x ∈ ball c r, ‖iteratedFDeriv ℝ 2 f x‖ₑ := by
    refine iSup₂_mono fun x hx => ?_
    have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (x := x) (n := 1)
    rw [iteratedFDeriv_one_eq', LinearIsometryEquiv.norm_map] at h
    rw [← ofReal_norm, ← ofReal_norm, h]
  have hS0 : (⨆ x ∈ ball c r, ‖f x‖ₑ) ≤ ⨆ x ∈ ball c r, ‖iteratedFDeriv ℝ 0 f x‖ₑ := by
    refine iSup₂_mono fun x hx => ?_
    rw [enorm_iteratedFDeriv_zero']
  have h2 : holderENormOn 2 0 (ball c r) f ≥
      (⨆ x ∈ ball c r, ‖iteratedFDeriv ℝ 0 f x‖ₑ) + (⨆ x ∈ ball c r, ‖iteratedFDeriv ℝ 1 f x‖ₑ) +
        ⨆ x ∈ ball c r, ‖iteratedFDeriv ℝ 2 f x‖ₑ := by
    unfold holderENormOn
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact le_self_add
  generalize (⨆ x ∈ ball c r, ‖iteratedFDeriv ℝ 0 f x‖ₑ) = a0 at *
  generalize (⨆ x ∈ ball c r, ‖iteratedFDeriv ℝ 1 f x‖ₑ) = a1 at *
  generalize (⨆ x ∈ ball c r, ‖iteratedFDeriv ℝ 2 f x‖ₑ) = a2 at *
  generalize holderENormOn 2 0 (ball c r) f = H at *
  generalize (⨆ x ∈ ball c r, ‖f x‖ₑ) = b0 at *
  generalize (⨆ x ∈ ball c r, ‖fderiv ℝ f x‖ₑ) = b1 at *
  generalize (⨆ x ∈ ball c r, ‖fderiv ℝ (fderiv ℝ f) x‖ₑ) = b2 at *
  generalize eHolderNorm α ((ball c r).domRestrict (fderiv ℝ f)) = h at *
  calc b0 + b1 + h ≤ a0 + a1 + 2 * a2 := by
        gcongr
        exact hH.trans (by gcongr)
    _ ≤ 2 * (a0 + a1 + a2) := by
        rw [mul_add, mul_add]
        have e : (2 : ℝ≥0∞) * a0 + 2 * a1 ≥ a0 + a1 := by
          calc a0 + a1 ≤ (a0 + a0) + (a1 + a1) := by gcongr <;> exact le_add_self
            _ = 2 * a0 + 2 * a1 := by rw [two_mul, two_mul]
        calc a0 + a1 + 2 * a2 ≤ 2 * a0 + 2 * a1 + 2 * a2 := by gcongr
          _ = _ := by ring
    _ ≤ 2 * H := by gcongr

/-- Product bound in `C^{1,α}` from `C²` bounds of the factors. -/
theorem apa_bil {α : ℝ≥0} (hα : α ≤ 1) {c : E7} {r : ℝ} (hr : r ≤ 1)
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f : E7 → F₁} {g : E7 → F₂}
    (hf : ContDiffOn ℝ 2 f (ball c r)) (hg : ContDiffOn ℝ 2 g (ball c r)) {a b : ℝ}
    (hfa : holderENormOn 2 0 (ball c r) f ≤ ENNReal.ofReal a)
    (hgb : holderENormOn 2 0 (ball c r) g ≤ ENNReal.ofReal b) :
    holderENormOn 1 α (ball c r) (fun x => B (f x) (g x)) ≤
      4 * ‖B‖ₑ * (2 * ENNReal.ofReal a) * (2 * ENNReal.ofReal b) := by
  have h1 := holderENormOn_one_bilinear hα hr B (hf.of_le (by norm_num)) (hg.of_le (by norm_num))
  have h2 := apa_c2_c1 hα hr hf
  have h3 := apa_c2_c1 hα hr hg
  calc _ ≤ _ := h1
    _ ≤ 4 * ‖B‖ₑ * (2 * ENNReal.ofReal a) * (2 * ENNReal.ofReal b) := by
      gcongr
      · exact h2.trans (by gcongr)
      · exact h3.trans (by gcongr)


/-- `wedge` as a continuous bilinear map. -/
noncomputable def apaWedge (k l : ℕ) : Alt k →L[ℝ] Alt l →L[ℝ] Alt (k + l) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun a b => (ContinuousAlternatingMap.wedge a b : Alt (k + l)))
      (fun a a' b => ContinuousAlternatingMap.wedge_add_left a a' b)
      (fun c a b => ContinuousAlternatingMap.wedge_smul_left c a b)
      (fun a b b' => ContinuousAlternatingMap.wedge_add_right a b b')
      (fun c a b => ContinuousAlternatingMap.wedge_smul_right c a b))
    ((k + l).choose k : ℝ) (fun a b => ContinuousAlternatingMap.norm_wedge_le a b)

/-- `α ∧ β` of two `1`-forms. -/
noncomputable def apaW11 : Alt 1 →L[ℝ] Alt 1 →L[ℝ] Alt 2 := apaWedge 1 1
/-- `α ∧ β` of a `1`-form and a `2`-form. -/
noncomputable def apaW12 : Alt 1 →L[ℝ] Alt 2 →L[ℝ] Alt 3 := apaWedge 1 2

theorem apaWedge_apply {k l : ℕ} (a : Alt k) (b : Alt l) :
    apaWedge k l a b = (ContinuousAlternatingMap.wedge a b : Alt (k + l)) := rfl

/-- Product bound in `C^{1,α}` from `C^{1,α}` bounds of the factors. -/
theorem apa_bil1 {α : ℝ≥0} (hα : α ≤ 1) {c : E7} {r : ℝ} (hr : r ≤ 1)
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f : E7 → F₁} {g : E7 → F₂}
    (hf : ContDiffOn ℝ 1 f (ball c r)) (hg : ContDiffOn ℝ 1 g (ball c r)) {P Q : ℝ≥0∞}
    (hP : holderENormOn 1 α (ball c r) f ≤ P) (hQ : holderENormOn 1 α (ball c r) g ≤ Q) :
    holderENormOn 1 α (ball c r) (fun x => B (f x) (g x)) ≤ 4 * ‖B‖ₑ * P * Q := by
  refine (holderENormOn_one_bilinear hα hr B hf hg).trans ?_
  gcongr

theorem apa_contDiffOn_bil (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {s : Set E7} {f : E7 → F₁} {g : E7 → F₂}
    (hf : ContDiffOn ℝ 1 f s) (hg : ContDiffOn ℝ 1 g s) :
    ContDiffOn ℝ 1 (fun x => B (f x) (g x)) s :=
  (contDiffOn_const.clm_apply hf).clm_apply hg


theorem apa_one_sub {α : ℝ≥0} {c : E7} {r : ℝ} {s : E7 → ℝ} (hs : ContDiffOn ℝ 1 s (ball c r)) :
    holderENormOn 1 α (ball c r) (fun p => 1 - s p) ≤ 1 + holderENormOn 1 α (ball c r) s := by
  have hd : ∀ x ∈ ball c r, DifferentiableAt ℝ s x := fun x hx =>
    (hs.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  rw [holderENormOn_one_eq, holderENormOn_one_eq]
  have hder : ∀ x ∈ ball c r, fderiv ℝ (fun p => 1 - s p) x = -fderiv ℝ s x := fun x hx => by
    rw [fderiv_const_sub]
  have h1 : (⨆ x ∈ ball c r, ‖1 - s x‖ₑ) ≤ 1 + ⨆ x ∈ ball c r, ‖s x‖ₑ := by
    refine iSup₂_le fun x hx => ?_
    calc ‖1 - s x‖ₑ ≤ ‖(1 : ℝ)‖ₑ + ‖s x‖ₑ := by
          rw [sub_eq_add_neg]; exact (eNorm_add_le _ _).trans (by rw [enorm_neg])
      _ ≤ 1 + ⨆ x ∈ ball c r, ‖s x‖ₑ := by
          gcongr
          · simp
          · exact le_iSup₂ (f := fun x (_ : x ∈ ball c r) => ‖s x‖ₑ) x hx
  have h2 : (⨆ x ∈ ball c r, ‖fderiv ℝ (fun p => 1 - s p) x‖ₑ) =
      ⨆ x ∈ ball c r, ‖fderiv ℝ s x‖ₑ := by
    refine iSup_congr fun x => iSup_congr fun hx => ?_
    rw [hder x hx, enorm_neg]
  have h3 : eHolderNorm α ((ball c r).domRestrict (fderiv ℝ fun p => 1 - s p)) =
      eHolderNorm α ((ball c r).domRestrict (fderiv ℝ s)) := by
    refine eHolderNorm_congr_edist α fun x y => ?_
    simp only [Set.domRestrict]
    rw [hder x.1 x.2, hder y.1 y.2, edist_neg_neg]
  rw [h2, h3]
  generalize (⨆ x ∈ ball c r, ‖fderiv ℝ s x‖ₑ) = a
  generalize eHolderNorm α ((ball c r).domRestrict (fderiv ℝ s)) = b
  generalize (⨆ x ∈ ball c r, ‖s x‖ₑ) = d at *
  generalize (⨆ x ∈ ball c r, ‖1 - s x‖ₑ) = e at *
  calc e + a + b ≤ 1 + d + a + b := by gcongr
    _ = 1 + (d + a + b) := by ring

/-- The chain of products behind `kernel_norm2`: `(1 - s)·(f₀ ∧ (f₁ ∧ f₂))` in `C^{1,α}`, with a constant
depending only on `A` and the three bilinear maps. -/
theorem apa_kchain {α : ℝ≥0} (hα : α ≤ 1) (B3 : F₁ →L[ℝ] F₁ →L[ℝ] F₂) (B2 : F₁ →L[ℝ] F₂ →L[ℝ] F₃) :
    ∃ K : ℝ → ℝ, ∀ {c : E7} {r : ℝ}, r ≤ 1 → ∀ {f0 f1 f2 : E7 → F₁} {s : E7 → ℝ} {A : ℝ}, 0 ≤ A →
    ContDiffOn ℝ 2 f0 (ball c r) → ContDiffOn ℝ 2 f1 (ball c r) →
    ContDiffOn ℝ 2 f2 (ball c r) → ContDiffOn ℝ 2 s (ball c r) →
    holderENormOn 2 0 (ball c r) f0 ≤ ENNReal.ofReal A →
    holderENormOn 2 0 (ball c r) f1 ≤ ENNReal.ofReal A →
    holderENormOn 2 0 (ball c r) f2 ≤ ENNReal.ofReal A →
    holderENormOn 2 0 (ball c r) s ≤ ENNReal.ofReal A →
    holderENormOn 1 α (ball c r) (fun p => (1 - s p) • B2 (f0 p) (B3 (f1 p) (f2 p))) ≤
      ENNReal.ofReal (K A) := by
  refine ⟨fun A => 4 * ‖ContinuousLinearMap.lsmul ℝ ℝ (E := F₃)‖ * (1 + 2 * A) *
        (4 * ‖B2‖ * (2 * A) * (4 * ‖B3‖ * (2 * A) * (2 * A))), ?_⟩
  intro c r hr f0 f1 f2 s A hA h0 h1 h2 hs b0 b1 b2 bs
  have c0 := (apa_c2_c1 hα hr h0).trans (by gcongr : 2 * holderENormOn 2 0 (ball c r) f0 ≤ 2 * ENNReal.ofReal A)
  have c1 := (apa_c2_c1 hα hr h1).trans (by gcongr : 2 * holderENormOn 2 0 (ball c r) f1 ≤ 2 * ENNReal.ofReal A)
  have c2 := (apa_c2_c1 hα hr h2).trans (by gcongr : 2 * holderENormOn 2 0 (ball c r) f2 ≤ 2 * ENNReal.ofReal A)
  have h11 : ContDiffOn ℝ 1 (fun p => B3 (f1 p) (f2 p)) (ball c r) :=
    apa_contDiffOn_bil _ (h1.of_le (by norm_num)) (h2.of_le (by norm_num))
  have hW1 := apa_bil1 hα hr B3 (h1.of_le (by norm_num)) (h2.of_le (by norm_num)) c1 c2
  have hW2 := apa_bil1 hα hr B2 (h0.of_le (by norm_num)) h11 c0 hW1
  have h12 : ContDiffOn ℝ 1 (fun p => B2 (f0 p) (B3 (f1 p) (f2 p))) (ball c r) :=
    apa_contDiffOn_bil _ (h0.of_le (by norm_num)) h11
  have hS : ContDiffOn ℝ 1 (fun p => 1 - s p) (ball c r) :=
    contDiffOn_const.sub (hs.of_le (by norm_num))
  have hS1 := (apa_one_sub (α := α) (hs.of_le (by norm_num))).trans
    ((add_le_add le_rfl ((apa_c2_c1 hα hr hs).trans (by gcongr : 2 * holderENormOn 2 0 (ball c r) s ≤
      2 * ENNReal.ofReal A))))
  have := apa_bil1 hα hr (ContinuousLinearMap.lsmul ℝ ℝ (E := F₃)) hS h12 hS1 hW2
  refine this.trans (le_of_eq ?_)
  symm
  simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add, ofReal_norm_eq_enorm,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
  have e2 : ENNReal.ofReal ‖B2‖ = ‖B2‖ₑ := (ofReal_norm_eq_enorm B2)
  have e3 : ENNReal.ofReal ‖B3‖ = ‖B3‖ₑ := (ofReal_norm_eq_enorm B3)
  rw [e2, e3]

end AtlasPartsAux
end Existence
end EinsteinSmallDiameter
