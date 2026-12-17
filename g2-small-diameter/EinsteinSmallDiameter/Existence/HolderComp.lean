import EinsteinSmallDiameter.Existence.HolderBall
import EinsteinSmallDiameter.Approx.AtlasPartsAux4

/-!
# Hölder bounds for compositions `G ∘ a` with `G` smooth on an open set and `a` valued in a compact set

Generic tool: the positive 3-forms contain no ball around `0`, so
`holderENormOn_one_comp` does not apply to `Θ`, `DΘ`, ...; here `G` only needs to be `C³` on an open
set `P ⊇ K`, `K` compact, and `a` is a `C²` map on a ball of radius `≤ 1` with values in `K`
and `‖Da‖, ‖D²a‖ ≤ B`. Built on `AtlasPartsAux4.apa4_holder_comp` (copy-free reuse; that file only
imports `HolderBall`).

* `hc_h0_of_bounds`, `hc_h1_of_bounds`: `C^{0,α}` resp. `C^{1,α}` norm from sup bounds of the jets.
* `hc_comp_h1`: `‖G∘a‖_{C^{1,α}(B)} ≤ M` (constant depends on `G, K, B` only).
-/

open Metric Set
open scoped NNReal ENNReal ContDiff

namespace EinsteinSmallDiameter
namespace Existence
namespace HolderComp

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

theorem hc_h0_of_bounds {α : ℝ≥0} (hα : α ≤ 1) {c : E7} {r : ℝ} (hr : r ≤ 1) {f : E7 → W}
    (hf : DifferentiableOn ℝ f (ball c r)) {m0 m1 : ℝ} (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1)
    (h0 : ∀ x ∈ ball c r, ‖f x‖ ≤ m0) (h1 : ∀ x ∈ ball c r, ‖fderiv ℝ f x‖ ≤ m1) :
    holderENormOn 0 α (ball c r) f ≤ ENNReal.ofReal (m0 + 2 * m1) := by
  rw [holderENormOn_zero_eq]
  have e1 : (⨆ x ∈ ball c r, ‖f x‖ₑ) ≤ ENNReal.ofReal m0 := by
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h0 x hx)
  have e2 := eHolderNorm_le_two_mul_sup_fderiv hα hr hf
  have e3 : (⨆ x ∈ ball c r, ‖fderiv ℝ f x‖ₑ) ≤ ENNReal.ofReal m1 := by
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h1 x hx)
  calc _ ≤ ENNReal.ofReal m0 + 2 * ENNReal.ofReal m1 := add_le_add e1 (e2.trans (by gcongr))
    _ = ENNReal.ofReal (m0 + 2 * m1) := by
        rw [ENNReal.ofReal_add hm0 (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        simp

theorem hc_h1_of_bounds {α : ℝ≥0} (hα : α ≤ 1) {c : E7} {r : ℝ} (hr : r ≤ 1) {f : E7 → W}
    (hf : ContDiffOn ℝ 2 f (ball c r)) {m : ℝ} (hm : 0 ≤ m)
    (h0 : ∀ x ∈ ball c r, ‖f x‖ ≤ m) (h1 : ∀ x ∈ ball c r, ‖fderiv ℝ f x‖ ≤ m)
    (h2 : ∀ x ∈ ball c r, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ m) :
    holderENormOn 1 α (ball c r) f ≤ ENNReal.ofReal (4 * m) := by
  rw [holderENormOn_one_eq]
  have e1 : (⨆ x ∈ ball c r, ‖f x‖ₑ) ≤ ENNReal.ofReal m := by
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h0 x hx)
  have e2 : (⨆ x ∈ ball c r, ‖fderiv ℝ f x‖ₑ) ≤ ENNReal.ofReal m := by
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h1 x hx)
  have hd : DifferentiableOn ℝ (fderiv ℝ f) (ball c r) :=
    (hf.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).differentiableOn one_ne_zero
  have e3 := eHolderNorm_le_two_mul_sup_fderiv hα hr hd
  have e4 : (⨆ x ∈ ball c r, ‖fderiv ℝ (fderiv ℝ f) x‖ₑ) ≤ ENNReal.ofReal m := by
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h2 x hx)
  calc _ ≤ ENNReal.ofReal m + ENNReal.ofReal m + 2 * ENNReal.ofReal m :=
        add_le_add (add_le_add e1 e2) (e3.trans (by gcongr))
    _ = ENNReal.ofReal (4 * m) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        have : ENNReal.ofReal 4 = 4 := by simp
        rw [this]; ring

theorem hc_comp_h1 {G : V → W} {P K : Set V} (hP : IsOpen P) (hG : ContDiffOn ℝ 3 G P)
    (hK : IsCompact K) (hKP : K ⊆ P) {B : ℝ} (hB : 0 ≤ B) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {c : E7} {r : ℝ}, 0 < r → r ≤ 1 → ∀ {a : E7 → V},
      ContDiffOn ℝ 2 a (ball c r) → (∀ y ∈ ball c r, a y ∈ K) →
      (∀ y ∈ ball c r, ‖fderiv ℝ a y‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ a) y‖ ≤ B) →
      holderENormOn 1 α (ball c r) (G ∘ a) ≤ ENNReal.ofReal M := by
  obtain ⟨C, hC, hcomp⟩ := AtlasPartsAux4.apa4_holder_comp hP hG hK hKP B
  obtain ⟨M0, hM0, hm0⟩ := AtlasPartsAux4.apa4_bdd (f := G) (hG.continuousOn.mono hKP) hK
  obtain ⟨MK, hMK, hmk⟩ := AtlasPartsAux4.apa4_bdd (f := fun v : V => v) continuousOn_id hK
  set m : ℝ := max (2 * MK) B with hm
  have hm0' : 0 ≤ m := le_max_of_le_right hB
  set n : ℝ := C * (5 * m) with hn
  have hn0 : 0 ≤ n := by positivity
  refine ⟨4 * (M0 + n), by positivity, ?_⟩
  intro c r hr0 hr1 a ha haK hBa
  have hcm : c ∈ ball c r := mem_ball_self hr0
  set s := ball c r with hs
  have hso : IsOpen s := isOpen_ball
  set b0 : V := a c with hb0
  have hb0K : b0 ∈ K := haK c hcm
  have hb : ContDiffOn ℝ 2 (fun _ : E7 => b0) s := contDiffOn_const
  have hbK : ∀ y ∈ s, (fun _ : E7 => b0) y ∈ K := fun _ _ => hb0K
  have hBb : ∀ y ∈ s, ‖fderiv ℝ (fun _ : E7 => b0) y‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (fun _ : E7 => b0)) y‖ ≤ B := by
    intro y _
    have : fderiv ℝ (fun _ : E7 => b0) = fun _ => 0 := by funext z; simp
    rw [this]
    refine ⟨by simpa using hB, ?_⟩
    have h2 : fderiv ℝ (fun _ : E7 => (0 : E7 →L[ℝ] V)) y = 0 := by simp
    rw [h2]; exact (norm_zero (E := E7 →L[ℝ] E7 →L[ℝ] V)).trans_le hB
  have h := hcomp hso ha hb haK hbK hBa hBb
  have hjet := fun x (hx : x ∈ s) => AtlasPartsAux4.apa4_diff_jets hso ha hb hx
  have hfb : fderiv ℝ (fun _ : E7 => b0) = fun _ => 0 := by funext z; simp
  have hsec : holderENormOn 2 0 s (fun x => a x - (fun _ : E7 => b0) x) ≤ ENNReal.ofReal (5 * m) := by
    refine AtlasPartsAux4.apa4_holder_le _ hm0' ?_ ?_ ?_
    · intro x hx
      calc ‖a x - b0‖ ≤ ‖a x‖ + ‖b0‖ := norm_sub_le _ _
        _ ≤ MK + MK := add_le_add (hmk _ (haK x hx)) (hmk _ hb0K)
        _ ≤ m := by rw [hm]; exact (by linarith : MK + MK ≤ 2 * MK).trans (le_max_left _ _)
    · intro x hx
      rw [(hjet x hx).1, hfb]
      show ‖fderiv ℝ a x - 0‖ ≤ m
      rw [sub_zero]; exact (hBa x hx).1.trans (le_max_right _ _)
    · intro x hx
      rw [(hjet x hx).2, hfb]
      have hz : fderiv ℝ (fun _ : E7 => (0 : E7 →L[ℝ] V)) x = 0 := by simp
      show ‖fderiv ℝ (fderiv ℝ a) x - fderiv ℝ (fun _ : E7 => (0 : E7 →L[ℝ] V)) x‖ ≤ m
      rw [hz, sub_zero]; exact (hBa x hx).2.trans (le_max_right _ _)
  have hF : holderENormOn 2 0 s (fun x => G (a x) - G b0) ≤ ENNReal.ofReal n := by
    refine h.trans ?_
    rw [hn, ENNReal.ofReal_mul hC.le]
    exact mul_le_mul' le_rfl hsec
  have hp : ∀ j, j ≤ 2 → ∀ x ∈ s, ‖iteratedFDeriv ℝ j (fun x => G (a x) - G b0) x‖ ≤ n := by
    intro j hj x hx
    have := (AtlasPartsAux4.apa4_it_le 2 0 (fun x => G (a x) - G b0) hj hx).trans hF
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hn0] at this
  have hGa : ContDiffOn ℝ 2 (G ∘ a) s :=
    (hG.of_le (by norm_num)).comp ha (fun y hy => hKP (haK y hy))
  have hd1 : ∀ x, fderiv ℝ (fun x => G (a x) - G b0) x = fderiv ℝ (G ∘ a) x := fun x => fderiv_sub_const _
  have hd2 : fderiv ℝ (fderiv ℝ (fun x => G (a x) - G b0)) = fderiv ℝ (fderiv ℝ (G ∘ a)) := by
    congr 1; funext x; exact hd1 x
  refine (hc_h1_of_bounds hα hr1 hGa (m := M0 + n) (by positivity) ?_ ?_ ?_).trans ?_
  · intro x hx
    exact (hm0 _ (haK x hx)).trans (by linarith)
  · intro x hx
    have := hp 1 (by norm_num) x hx
    rw [AtlasPartsAux4.apa4_it1, hd1] at this
    linarith
  · intro x hx
    have := hp 2 (by norm_num) x hx
    rw [AtlasPartsAux4.apa4_it2, hd2] at this
    linarith
  · exact le_rfl

section BilG
variable {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

/-- `C^{0,α}` product estimate for a bilinear map given only as a `LinearMap` with a bound
`‖B a b‖ ≤ m‖a‖‖b‖` (avoids the operator norm of `B`, whose type can be a four-fold `→L` that
instance search cannot handle). -/
theorem hc_h0_bilG (α : ℝ≥0) (s : Set E7) (B : F₁ →ₗ[ℝ] F₂ →ₗ[ℝ] F₃) {m : ℝ≥0∞}
    (hn : ∀ a b, ‖B a b‖ₑ ≤ m * ‖a‖ₑ * ‖b‖ₑ) (f : E7 → F₁) (g : E7 → F₂) :
    holderENormOn 0 α s (fun x => B (f x) (g x)) ≤
      m * holderENormOn 0 α s f * holderENormOn 0 α s g := by
  have hsub : ∀ a a' b b', ‖B a b - B a' b'‖ₑ ≤ m * (‖a - a'‖ₑ * ‖b‖ₑ + ‖a'‖ₑ * ‖b - b'‖ₑ) := by
    intro a a' b b'
    have : B a b - B a' b' = B (a - a') b + B a' (b - b') := by simp
    rw [this]
    refine (eNorm_add_le _ _).trans ?_
    calc _ ≤ m * ‖a - a'‖ₑ * ‖b‖ₑ + m * ‖a'‖ₑ * ‖b - b'‖ₑ := add_le_add (hn _ _) (hn _ _)
      _ = _ := by ring
  have hsup : (⨆ x ∈ s, ‖B (f x) (g x)‖ₑ) ≤ m * (⨆ x ∈ s, ‖f x‖ₑ) * (⨆ x ∈ s, ‖g x‖ₑ) := by
    refine iSup₂_le fun x hx => ?_
    refine (hn _ _).trans ?_
    gcongr
    · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖f x‖ₑ) x hx
    · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖g x‖ₑ) x hx
  have hH : eHolderNorm α (s.domRestrict fun x => B (f x) (g x)) ≤
      m * (eHolderNorm α (s.domRestrict f) * (⨆ x ∈ s, ‖g x‖ₑ) +
        (⨆ x ∈ s, ‖f x‖ₑ) * eHolderNorm α (s.domRestrict g)) := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    rw [eDist_eq_eNorm_sub]
    refine (hsub _ _ _ _).trans ?_
    have hu := edist_le_holder_domRestrict (α := α) (s := s) f hx hy
    have hv := edist_le_holder_domRestrict (α := α) (s := s) g hx hy
    rw [eDist_eq_eNorm_sub] at hu hv
    have hvx : ‖g x‖ₑ ≤ ⨆ x ∈ s, ‖g x‖ₑ := le_iSup₂ (f := fun x (_ : x ∈ s) => ‖g x‖ₑ) x hx
    have huy : ‖f y‖ₑ ≤ ⨆ x ∈ s, ‖f x‖ₑ := le_iSup₂ (f := fun x (_ : x ∈ s) => ‖f x‖ₑ) y hy
    calc _ ≤ m * ((eHolderNorm α (s.domRestrict f) * edist x y ^ (α : ℝ)) * (⨆ x ∈ s, ‖g x‖ₑ) +
          (⨆ x ∈ s, ‖f x‖ₑ) * (eHolderNorm α (s.domRestrict g) * edist x y ^ (α : ℝ))) := by
          gcongr
      _ = _ := by ring
  rw [holderENormOn_zero_eq, holderENormOn_zero_eq, holderENormOn_zero_eq]
  generalize (⨆ x ∈ s, ‖f x‖ₑ) = A at *
  generalize (⨆ x ∈ s, ‖g x‖ₑ) = Bg at *
  generalize eHolderNorm α (s.domRestrict f) = Hf at *
  generalize eHolderNorm α (s.domRestrict g) = Hg at *
  calc _ ≤ m * (A * Bg) + m * (Hf * Bg + A * Hg) := add_le_add (by rw [← mul_assoc]; exact hsup) hH
    _ ≤ m * ((A + Hf) * (Bg + Hg)) := by
        rw [← mul_add]; gcongr
        calc A * Bg + (Hf * Bg + A * Hg) ≤ A * Bg + (Hf * Bg + A * Hg) + Hf * Hg := le_self_add
          _ = _ := by ring
    _ = _ := by ring

end BilG

section TriG
variable {F₁ F₂ F₃ F₄ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedAddCommGroup F₄]
  [NormedSpace ℝ F₄]

/-- `C^{0,α}` estimate for a trilinear map given as a `LinearMap` with a bound. -/
theorem hc_h0_trilG (α : ℝ≥0) (s : Set E7) (B : F₁ →ₗ[ℝ] F₂ →ₗ[ℝ] F₃ →ₗ[ℝ] F₄) {m : ℝ≥0∞}
    (hn : ∀ a b c, ‖B a b c‖ₑ ≤ m * ‖a‖ₑ * ‖b‖ₑ * ‖c‖ₑ) (f : E7 → F₁) (g : E7 → F₂) (h : E7 → F₃) :
    holderENormOn 0 α s (fun x => B (f x) (g x) (h x)) ≤
      m * holderENormOn 0 α s f * holderENormOn 0 α s g * holderENormOn 0 α s h := by
  have hsub : ∀ a a' b b' c c', ‖B a b c - B a' b' c'‖ₑ ≤
      m * (‖a - a'‖ₑ * ‖b‖ₑ * ‖c‖ₑ + ‖a'‖ₑ * ‖b - b'‖ₑ * ‖c‖ₑ + ‖a'‖ₑ * ‖b'‖ₑ * ‖c - c'‖ₑ) := by
    intro a a' b b' c c'
    have : B a b c - B a' b' c' = B (a - a') b c + B a' (b - b') c + B a' b' (c - c') := by simp
    rw [this]
    refine (eNorm_add_le _ _).trans ?_
    refine (add_le_add (eNorm_add_le _ _) le_rfl).trans ?_
    calc _ ≤ m * ‖a - a'‖ₑ * ‖b‖ₑ * ‖c‖ₑ + m * ‖a'‖ₑ * ‖b - b'‖ₑ * ‖c‖ₑ + m * ‖a'‖ₑ * ‖b'‖ₑ * ‖c - c'‖ₑ :=
          add_le_add (add_le_add (hn _ _ _) (hn _ _ _)) (hn _ _ _)
      _ = _ := by ring
  have hsup : (⨆ x ∈ s, ‖B (f x) (g x) (h x)‖ₑ) ≤
      m * (⨆ x ∈ s, ‖f x‖ₑ) * (⨆ x ∈ s, ‖g x‖ₑ) * (⨆ x ∈ s, ‖h x‖ₑ) := by
    refine iSup₂_le fun x hx => ?_
    refine (hn _ _ _).trans ?_
    gcongr
    · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖f x‖ₑ) x hx
    · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖g x‖ₑ) x hx
    · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖h x‖ₑ) x hx
  have hH : eHolderNorm α (s.domRestrict fun x => B (f x) (g x) (h x)) ≤
      m * (eHolderNorm α (s.domRestrict f) * (⨆ x ∈ s, ‖g x‖ₑ) * (⨆ x ∈ s, ‖h x‖ₑ) +
        (⨆ x ∈ s, ‖f x‖ₑ) * eHolderNorm α (s.domRestrict g) * (⨆ x ∈ s, ‖h x‖ₑ) +
        (⨆ x ∈ s, ‖f x‖ₑ) * (⨆ x ∈ s, ‖g x‖ₑ) * eHolderNorm α (s.domRestrict h)) := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    rw [eDist_eq_eNorm_sub]
    refine (hsub _ _ _ _ _ _).trans ?_
    have hu := edist_le_holder_domRestrict (α := α) (s := s) f hx hy
    have hv := edist_le_holder_domRestrict (α := α) (s := s) g hx hy
    have hw := edist_le_holder_domRestrict (α := α) (s := s) h hx hy
    rw [eDist_eq_eNorm_sub] at hu hv hw
    have hgx : ‖g x‖ₑ ≤ ⨆ x ∈ s, ‖g x‖ₑ := le_iSup₂ (f := fun x (_ : x ∈ s) => ‖g x‖ₑ) x hx
    have hhx : ‖h x‖ₑ ≤ ⨆ x ∈ s, ‖h x‖ₑ := le_iSup₂ (f := fun x (_ : x ∈ s) => ‖h x‖ₑ) x hx
    have hfy : ‖f y‖ₑ ≤ ⨆ x ∈ s, ‖f x‖ₑ := le_iSup₂ (f := fun x (_ : x ∈ s) => ‖f x‖ₑ) y hy
    have hgy : ‖g y‖ₑ ≤ ⨆ x ∈ s, ‖g x‖ₑ := le_iSup₂ (f := fun x (_ : x ∈ s) => ‖g x‖ₑ) y hy
    calc _ ≤ m * ((eHolderNorm α (s.domRestrict f) * edist x y ^ (α : ℝ)) * (⨆ x ∈ s, ‖g x‖ₑ) *
            (⨆ x ∈ s, ‖h x‖ₑ) +
          (⨆ x ∈ s, ‖f x‖ₑ) * (eHolderNorm α (s.domRestrict g) * edist x y ^ (α : ℝ)) *
            (⨆ x ∈ s, ‖h x‖ₑ) +
          (⨆ x ∈ s, ‖f x‖ₑ) * (⨆ x ∈ s, ‖g x‖ₑ) *
            (eHolderNorm α (s.domRestrict h) * edist x y ^ (α : ℝ))) := by
          gcongr
      _ = _ := by ring
  rw [holderENormOn_zero_eq, holderENormOn_zero_eq, holderENormOn_zero_eq, holderENormOn_zero_eq]
  generalize (⨆ x ∈ s, ‖f x‖ₑ) = A at *
  generalize (⨆ x ∈ s, ‖g x‖ₑ) = Bg at *
  generalize (⨆ x ∈ s, ‖h x‖ₑ) = Ch at *
  generalize eHolderNorm α (s.domRestrict f) = Hf at *
  generalize eHolderNorm α (s.domRestrict g) = Hg at *
  generalize eHolderNorm α (s.domRestrict h) = Hh at *
  calc _ ≤ m * (A * Bg * Ch) + m * (Hf * Bg * Ch + A * Hg * Ch + A * Bg * Hh) :=
        add_le_add (by rw [← mul_assoc, ← mul_assoc]; exact hsup) hH
    _ ≤ m * ((A + Hf) * (Bg + Hg) * (Ch + Hh)) := by
        rw [← mul_add]; gcongr
        calc A * Bg * Ch + (Hf * Bg * Ch + A * Hg * Ch + A * Bg * Hh) ≤
            A * Bg * Ch + (Hf * Bg * Ch + A * Hg * Ch + A * Bg * Hh) +
              (Hf * Hg * Ch + Hf * Bg * Hh + A * Hg * Hh + Hf * Hg * Hh) := le_self_add
          _ = _ := by ring
    _ = _ := by ring

end TriG
section BilF
variable {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

/-- `C^{0,α}` product estimate for a bilinear map given only as a `LinearMap` with a bound
`‖B a b‖ ≤ m‖a‖‖b‖` (avoids the operator norm of `B`, whose type can be a four-fold `→L` that
instance search cannot handle). -/
theorem hc_h0_bilF (α : ℝ≥0) (s : Set E7) (B : F₁ → F₂ → F₃) {m : ℝ≥0∞}
    (hdec : ∀ a a' b b', B a b - B a' b' = B (a - a') b + B a' (b - b'))
    (hn : ∀ a b, ‖B a b‖ₑ ≤ m * ‖a‖ₑ * ‖b‖ₑ) (f : E7 → F₁) (g : E7 → F₂) :
    holderENormOn 0 α s (fun x => B (f x) (g x)) ≤
      m * holderENormOn 0 α s f * holderENormOn 0 α s g := by
  have hsub : ∀ a a' b b', ‖B a b - B a' b'‖ₑ ≤ m * (‖a - a'‖ₑ * ‖b‖ₑ + ‖a'‖ₑ * ‖b - b'‖ₑ) := by
    intro a a' b b'
    rw [hdec]
    refine (eNorm_add_le _ _).trans ?_
    calc _ ≤ m * ‖a - a'‖ₑ * ‖b‖ₑ + m * ‖a'‖ₑ * ‖b - b'‖ₑ := add_le_add (hn _ _) (hn _ _)
      _ = _ := by ring
  have hsup : (⨆ x ∈ s, ‖B (f x) (g x)‖ₑ) ≤ m * (⨆ x ∈ s, ‖f x‖ₑ) * (⨆ x ∈ s, ‖g x‖ₑ) := by
    refine iSup₂_le fun x hx => ?_
    refine (hn _ _).trans ?_
    gcongr
    · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖f x‖ₑ) x hx
    · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖g x‖ₑ) x hx
  have hH : eHolderNorm α (s.domRestrict fun x => B (f x) (g x)) ≤
      m * (eHolderNorm α (s.domRestrict f) * (⨆ x ∈ s, ‖g x‖ₑ) +
        (⨆ x ∈ s, ‖f x‖ₑ) * eHolderNorm α (s.domRestrict g)) := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    rw [eDist_eq_eNorm_sub]
    refine (hsub _ _ _ _).trans ?_
    have hu := edist_le_holder_domRestrict (α := α) (s := s) f hx hy
    have hv := edist_le_holder_domRestrict (α := α) (s := s) g hx hy
    rw [eDist_eq_eNorm_sub] at hu hv
    have hvx : ‖g x‖ₑ ≤ ⨆ x ∈ s, ‖g x‖ₑ := le_iSup₂ (f := fun x (_ : x ∈ s) => ‖g x‖ₑ) x hx
    have huy : ‖f y‖ₑ ≤ ⨆ x ∈ s, ‖f x‖ₑ := le_iSup₂ (f := fun x (_ : x ∈ s) => ‖f x‖ₑ) y hy
    calc _ ≤ m * ((eHolderNorm α (s.domRestrict f) * edist x y ^ (α : ℝ)) * (⨆ x ∈ s, ‖g x‖ₑ) +
          (⨆ x ∈ s, ‖f x‖ₑ) * (eHolderNorm α (s.domRestrict g) * edist x y ^ (α : ℝ))) := by
          gcongr
      _ = _ := by ring
  rw [holderENormOn_zero_eq, holderENormOn_zero_eq, holderENormOn_zero_eq]
  generalize (⨆ x ∈ s, ‖f x‖ₑ) = A at *
  generalize (⨆ x ∈ s, ‖g x‖ₑ) = Bg at *
  generalize eHolderNorm α (s.domRestrict f) = Hf at *
  generalize eHolderNorm α (s.domRestrict g) = Hg at *
  calc _ ≤ m * (A * Bg) + m * (Hf * Bg + A * Hg) := add_le_add (by rw [← mul_assoc]; exact hsup) hH
    _ ≤ m * ((A + Hf) * (Bg + Hg)) := by
        rw [← mul_add]; gcongr
        calc A * Bg + (Hf * Bg + A * Hg) ≤ A * Bg + (Hf * Bg + A * Hg) + Hf * Hg := le_self_add
          _ = _ := by ring
    _ = _ := by ring

end BilF
section TriF
variable {F₁ F₂ F₃ F₄ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedAddCommGroup F₄]
  [NormedSpace ℝ F₄]

/-- `C^{0,α}` estimate for a trilinear map given as a `LinearMap` with a bound. -/
theorem hc_h0_trilF (α : ℝ≥0) (s : Set E7) (B : F₁ → F₂ → F₃ → F₄) {m : ℝ≥0∞}
    (hdec : ∀ a a' b b' c c', B a b c - B a' b' c' =
      B (a - a') b c + B a' (b - b') c + B a' b' (c - c'))
    (hn : ∀ a b c, ‖B a b c‖ₑ ≤ m * ‖a‖ₑ * ‖b‖ₑ * ‖c‖ₑ) (f : E7 → F₁) (g : E7 → F₂) (h : E7 → F₃) :
    holderENormOn 0 α s (fun x => B (f x) (g x) (h x)) ≤
      m * holderENormOn 0 α s f * holderENormOn 0 α s g * holderENormOn 0 α s h := by
  have hsub : ∀ a a' b b' c c', ‖B a b c - B a' b' c'‖ₑ ≤
      m * (‖a - a'‖ₑ * ‖b‖ₑ * ‖c‖ₑ + ‖a'‖ₑ * ‖b - b'‖ₑ * ‖c‖ₑ + ‖a'‖ₑ * ‖b'‖ₑ * ‖c - c'‖ₑ) := by
    intro a a' b b' c c'
    rw [hdec]
    refine (eNorm_add_le _ _).trans ?_
    refine (add_le_add (eNorm_add_le _ _) le_rfl).trans ?_
    calc _ ≤ m * ‖a - a'‖ₑ * ‖b‖ₑ * ‖c‖ₑ + m * ‖a'‖ₑ * ‖b - b'‖ₑ * ‖c‖ₑ + m * ‖a'‖ₑ * ‖b'‖ₑ * ‖c - c'‖ₑ :=
          add_le_add (add_le_add (hn _ _ _) (hn _ _ _)) (hn _ _ _)
      _ = _ := by ring
  have hsup : (⨆ x ∈ s, ‖B (f x) (g x) (h x)‖ₑ) ≤
      m * (⨆ x ∈ s, ‖f x‖ₑ) * (⨆ x ∈ s, ‖g x‖ₑ) * (⨆ x ∈ s, ‖h x‖ₑ) := by
    refine iSup₂_le fun x hx => ?_
    refine (hn _ _ _).trans ?_
    gcongr
    · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖f x‖ₑ) x hx
    · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖g x‖ₑ) x hx
    · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖h x‖ₑ) x hx
  have hH : eHolderNorm α (s.domRestrict fun x => B (f x) (g x) (h x)) ≤
      m * (eHolderNorm α (s.domRestrict f) * (⨆ x ∈ s, ‖g x‖ₑ) * (⨆ x ∈ s, ‖h x‖ₑ) +
        (⨆ x ∈ s, ‖f x‖ₑ) * eHolderNorm α (s.domRestrict g) * (⨆ x ∈ s, ‖h x‖ₑ) +
        (⨆ x ∈ s, ‖f x‖ₑ) * (⨆ x ∈ s, ‖g x‖ₑ) * eHolderNorm α (s.domRestrict h)) := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    rw [eDist_eq_eNorm_sub]
    refine (hsub _ _ _ _ _ _).trans ?_
    have hu := edist_le_holder_domRestrict (α := α) (s := s) f hx hy
    have hv := edist_le_holder_domRestrict (α := α) (s := s) g hx hy
    have hw := edist_le_holder_domRestrict (α := α) (s := s) h hx hy
    rw [eDist_eq_eNorm_sub] at hu hv hw
    have hgx : ‖g x‖ₑ ≤ ⨆ x ∈ s, ‖g x‖ₑ := le_iSup₂ (f := fun x (_ : x ∈ s) => ‖g x‖ₑ) x hx
    have hhx : ‖h x‖ₑ ≤ ⨆ x ∈ s, ‖h x‖ₑ := le_iSup₂ (f := fun x (_ : x ∈ s) => ‖h x‖ₑ) x hx
    have hfy : ‖f y‖ₑ ≤ ⨆ x ∈ s, ‖f x‖ₑ := le_iSup₂ (f := fun x (_ : x ∈ s) => ‖f x‖ₑ) y hy
    have hgy : ‖g y‖ₑ ≤ ⨆ x ∈ s, ‖g x‖ₑ := le_iSup₂ (f := fun x (_ : x ∈ s) => ‖g x‖ₑ) y hy
    calc _ ≤ m * ((eHolderNorm α (s.domRestrict f) * edist x y ^ (α : ℝ)) * (⨆ x ∈ s, ‖g x‖ₑ) *
            (⨆ x ∈ s, ‖h x‖ₑ) +
          (⨆ x ∈ s, ‖f x‖ₑ) * (eHolderNorm α (s.domRestrict g) * edist x y ^ (α : ℝ)) *
            (⨆ x ∈ s, ‖h x‖ₑ) +
          (⨆ x ∈ s, ‖f x‖ₑ) * (⨆ x ∈ s, ‖g x‖ₑ) *
            (eHolderNorm α (s.domRestrict h) * edist x y ^ (α : ℝ))) := by
          gcongr
      _ = _ := by ring
  rw [holderENormOn_zero_eq, holderENormOn_zero_eq, holderENormOn_zero_eq, holderENormOn_zero_eq]
  generalize (⨆ x ∈ s, ‖f x‖ₑ) = A at *
  generalize (⨆ x ∈ s, ‖g x‖ₑ) = Bg at *
  generalize (⨆ x ∈ s, ‖h x‖ₑ) = Ch at *
  generalize eHolderNorm α (s.domRestrict f) = Hf at *
  generalize eHolderNorm α (s.domRestrict g) = Hg at *
  generalize eHolderNorm α (s.domRestrict h) = Hh at *
  calc _ ≤ m * (A * Bg * Ch) + m * (Hf * Bg * Ch + A * Hg * Ch + A * Bg * Hh) :=
        add_le_add (by rw [← mul_assoc, ← mul_assoc]; exact hsup) hH
    _ ≤ m * ((A + Hf) * (Bg + Hg) * (Ch + Hh)) := by
        rw [← mul_add]; gcongr
        calc A * Bg * Ch + (Hf * Bg * Ch + A * Hg * Ch + A * Bg * Hh) ≤
            A * Bg * Ch + (Hf * Bg * Ch + A * Hg * Ch + A * Bg * Hh) +
              (Hf * Hg * Ch + Hf * Bg * Hh + A * Hg * Hh + Hf * Hg * Hh) := le_self_add
          _ = _ := by ring
    _ = _ := by ring

end TriF

end HolderComp
end Existence
end EinsteinSmallDiameter
