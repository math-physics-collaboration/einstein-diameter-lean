import EinsteinSmallDiameter.Existence.BlowupReadingsAuxC2

/-!
# Helpers of `UniformEstimates.lean` (C, 6): half-ball / full-ball comparison

Tools for `half_full_comparison`: scalar multiples (`brc_smul0`), `holderENormOn_congr_open`,
patching of local `C^{0,α}` / `C^{1,α}` bounds on balls of a fixed radius to a bound on the union
(`brc_holder_patch`, `brc_N0_patch`, `brc_N1_patch`), the level-`0` composition estimate
`brc_comp0` (and `brc_T_bound` for `q ↦ brcG k (Dτ q)`), and the chain rule for scaled atlas readings
`brc_atlas_read`.
-/

open Metric Set Filter
open scoped NNReal ENNReal Manifold ContDiff Topology

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `‖c f‖_{C^{0,α}} ≤ c ‖f‖_{C^{0,α}}` for `c ≥ 0`. -/
theorem brc_smul0 (α : ℝ≥0) (s : Set E7) (f : E7 → F) {c : ℝ} (hc : 0 ≤ c) :
    holderENormOn 0 α s (c • f) ≤ ENNReal.ofReal c * holderENormOn 0 α s f := by
  rw [holderENormOn_zero_eq, holderENormOn_zero_eq]
  have hc' : ‖c‖ₑ = ENNReal.ofReal c := Real.eNorm_of_nonneg hc
  have h0 : (⨆ x ∈ s, ‖(c • f) x‖ₑ) ≤ ENNReal.ofReal c * ⨆ x ∈ s, ‖f x‖ₑ := by
    refine iSup₂_le fun x hx => ?_
    simp only [Pi.smul_apply, eNorm_smul, hc']
    exact mul_le_mul' le_rfl (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖f x‖ₑ) x hx)
  have h2 : eHolderNorm α (s.domRestrict (c • f)) ≤
      ENNReal.ofReal c * eHolderNorm α (s.domRestrict f) := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    simp only [Pi.smul_apply]
    rw [eDist_eq_eNorm_sub, ← smul_sub, eNorm_smul, hc', ← eDist_eq_eNorm_sub, mul_assoc]
    exact mul_le_mul' le_rfl (edist_le_holder_domRestrict (α := α) (s := s) f hx hy)
  calc _ ≤ ENNReal.ofReal c * (⨆ x ∈ s, ‖f x‖ₑ) + ENNReal.ofReal c * eHolderNorm α (s.domRestrict f) :=
        add_le_add h0 h2
    _ = _ := by ring

/-- The `C^{k,α}` norm on an open set only depends on the values of the function there. -/
theorem holderENormOn_congr_open (k : ℕ) (α : ℝ≥0) {s : Set E7} (hs : IsOpen s) {f g : E7 → F}
    (h : ∀ q ∈ s, f q = g q) : holderENormOn k α s f = holderENormOn k α s g := by
  have hfg : Set.EqOn f g s := h
  have hit : ∀ j, Set.EqOn (iteratedFDeriv ℝ j f) (iteratedFDeriv ℝ j g) s := fun j x hx => by
    rw [← iteratedFDerivWithin_of_isOpen j hs hx, ← iteratedFDerivWithin_of_isOpen j hs hx]
    exact (hfg.iteratedFDerivWithin j) hx
  unfold holderENormOn
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact iSup_congr fun x => iSup_congr fun hx => by rw [hit j hx]
  · congr 1
    funext x
    exact hit k x.2


/-- Local Hölder estimates on balls of radius `ρ` around the points of `s` plus a sup bound give one on `s`. -/
theorem brc_holder_patch {α : ℝ≥0} {h : E7 → F} {s : Set E7} {ρ Y : ℝ} (hρ : 0 < ρ) (hY : 0 ≤ Y)
    (hb : ∀ q ∈ s, ‖h q‖ ≤ Y) (hloc : ∀ q ∈ s, HolderOnWith Y.toNNReal α h (ball q ρ)) :
    HolderOnWith (Y + 2 * Y * (ρ ^ (-(α : ℝ)))).toNNReal α h s := by
  refine brc_holderOnWith_of_dist_le fun a ha b hb' => ?_
  have hpos : 0 ≤ Y + 2 * Y * (ρ ^ (-(α : ℝ))) := by positivity
  rw [Real.coe_toNNReal _ hpos]
  by_cases hab : dist a b < ρ
  · have := brc_holderOnWith_dist_le (hloc a ha) (mem_ball_self hρ)
      (mem_ball.2 (by rwa [dist_comm]) : b ∈ ball a ρ)
    refine this.trans ?_
    rw [Real.coe_toNNReal _ hY]
    have : 0 ≤ 2 * Y * (ρ ^ (-(α : ℝ))) := by positivity
    have h0 : 0 ≤ dist a b ^ (α : ℝ) := by positivity
    nlinarith
  · push Not at hab
    have hb1 := hb a ha
    have hb2 := hb b hb'
    have hd : dist (h a) (h b) ≤ 2 * Y := by
      rw [dist_eq_norm]; linarith [norm_sub_le (h a) (h b)]
    have hq : 1 ≤ (dist a b / ρ) ^ (α : ℝ) :=
      Real.one_le_rpow ((one_le_div hρ).2 hab) (by positivity)
    have : (dist a b / ρ) ^ (α : ℝ) = dist a b ^ (α : ℝ) * ρ ^ (-(α : ℝ)) := by
      rw [Real.div_rpow dist_nonneg hρ.le, Real.rpow_neg hρ.le, div_eq_mul_inv]
    have h3 : 2 * Y ≤ 2 * Y * (dist a b ^ (α : ℝ) * ρ ^ (-(α : ℝ))) := by
      rw [← this]; nlinarith
    have h4 : 0 ≤ Y * dist a b ^ (α : ℝ) := by positivity
    nlinarith

/-- `C^{0,α}` data from a norm bound. -/
theorem brc_N0_data {α : ℝ≥0} {f : E7 → F} {t : Set E7} {Y : ℝ} (hY : 0 ≤ Y)
    (h : holderENormOn 0 α t f ≤ ENNReal.ofReal Y) :
    (∀ q ∈ t, ‖f q‖ ≤ Y) ∧ HolderOnWith Y.toNNReal α f t := by
  rw [holderENormOn_zero_eq] at h
  have h0 : (⨆ x ∈ t, ‖f x‖ₑ) ≤ ENNReal.ofReal Y := le_trans le_self_add h
  have h2 : eHolderNorm α (t.domRestrict f) ≤ ENNReal.ofReal Y := le_trans le_add_self h
  refine ⟨fun q hq => ?_, fun a ha b hb => ?_⟩
  · have := (le_iSup₂ (f := fun x (_ : x ∈ t) => ‖f x‖ₑ) q hq).trans h0
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hY] at this
  · refine (edist_le_holder_domRestrict (α := α) (s := t) f ha hb).trans ?_
    exact mul_le_mul' h2 le_rfl

/-- `C^{0,α}` norm from sup bound and Hölder estimate. -/
theorem brc_N0_of_data {α : ℝ≥0} {f : E7 → F} {s : Set E7} {Y1 Y2 : ℝ} (hY1 : 0 ≤ Y1)
    (hb : ∀ q ∈ s, ‖f q‖ ≤ Y1) (hH : HolderOnWith Y2.toNNReal α f s) :
    holderENormOn 0 α s f ≤ ENNReal.ofReal Y1 + ENNReal.ofReal Y2 := by
  rw [holderENormOn_zero_eq]
  refine add_le_add (iSup₂_le fun x hx => ?_) (holder_domRestrict_le fun a ha b hb' => hH a ha b hb')
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb x hx)

/-- Patching of `C^{0,α}` norms on balls `ball q ρ`, `q ∈ s`, to `s`. -/
theorem brc_N0_patch {α : ℝ≥0} {f : E7 → F} {s : Set E7} {ρ Y : ℝ} (hρ : 0 < ρ) (hY : 0 ≤ Y)
    (h : ∀ q ∈ s, holderENormOn 0 α (ball q ρ) f ≤ ENNReal.ofReal Y) :
    holderENormOn 0 α s f ≤ ENNReal.ofReal Y + ENNReal.ofReal (Y + 2 * Y * (ρ ^ (-(α : ℝ)))) := by
  have hd := fun q hq => brc_N0_data hY (h q hq)
  have hb : ∀ q ∈ s, ‖f q‖ ≤ Y := fun q hq => (hd q hq).1 q (mem_ball_self hρ)
  exact brc_N0_of_data hY hb (brc_holder_patch hρ hY hb fun q hq => (hd q hq).2)

/-- `C^{1,α}` norm from pointwise data. -/
theorem brc_N1_of_data {α : ℝ≥0} {f : E7 → F} {s : Set E7} {Y : ℝ}
    (hb : ∀ q ∈ s, ‖f q‖ ≤ Y ∧ ‖fderiv ℝ f q‖ ≤ Y) (hY : 0 ≤ Y)
    (hH : HolderOnWith Y.toNNReal α (fderiv ℝ f) s) :
    holderENormOn 1 α s f ≤ ENNReal.ofReal Y + ENNReal.ofReal Y + ENNReal.ofReal Y := by
  rw [holderENormOn_one_eq]
  refine add_le_add (add_le_add (iSup₂_le fun x hx => ?_) (iSup₂_le fun x hx => ?_))
    (holder_domRestrict_le fun a ha b hb' => hH a ha b hb')
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb x hx).1
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb x hx).2

/-- Patching of `C^{1,α}` norms on balls `ball q ρ`, `q ∈ s`, to `s`. -/
theorem brc_N1_patch {α : ℝ≥0} {f : E7 → F} {s : Set E7} {ρ Y : ℝ} (hρ : 0 < ρ) (hY : 0 ≤ Y)
    (h : ∀ q ∈ s, holderENormOn 1 α (ball q ρ) f ≤ ENNReal.ofReal Y) :
    holderENormOn 1 α s f ≤ ENNReal.ofReal (Y + 2 * Y * (ρ ^ (-(α : ℝ)))) +
      ENNReal.ofReal (Y + 2 * Y * (ρ ^ (-(α : ℝ)))) + ENNReal.ofReal (Y + 2 * Y * (ρ ^ (-(α : ℝ)))) := by
  have hp := brcData_patch (α := α) (f := f) (s := s) hρ hY fun q hq => brcData_of_N1 hY (h q hq)
  have hpos : 0 ≤ Y + 2 * Y * (ρ ^ (-(α : ℝ))) := by positivity
  rw [Real.coe_toNNReal _ hpos] at hp
  exact brc_N1_of_data hp.1 hpos hp.2

/-- `C^{1,α}` bound of the operator field `q ↦ brcG k (Dτ q)`. -/
theorem brc_T_bound (k : ℕ) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : E7) (ρ CT : ℝ) (τ : E7 → E7), ρ ≤ 1 → 0 ≤ CT →
      ContDiffOn ℝ 2 τ (ball c ρ) → holderENormOn 2 α (ball c ρ) τ ≤ ENNReal.ofReal CT →
      holderENormOn 1 α (ball c ρ) (fun q => brcG k (fderiv ℝ τ q)) ≤
        ENNReal.ofReal (K * (1 + CT) ^ k) := by
  obtain ⟨CG, hCG⟩ := holderENormOn_one_comp (F₁ := E7 →L[ℝ] E7) (F₂ := Alt k →L[ℝ] Alt k) hα
    (G := brcG k) (R := 1) (U := Set.univ) isOpen_univ (Set.subset_univ _)
    ((brcG_contDiff k).contDiffOn.of_le (by norm_num))
  refine ⟨CG * 4, by positivity, ?_⟩
  intro c ρ CT τ hρ hCT hτ hτN
  set s := ball c ρ with hs
  have hso : IsOpen s := isOpen_ball
  set cc : ℝ := 1 + CT with hcc
  have hcc0 : 0 < cc := by positivity
  have hDτ := (brc_deriv_norm_le α s τ).trans hτN
  have hDτ1 : ContDiffOn ℝ 1 (fderiv ℝ τ) s := hτ.fderiv_of_isOpen hso (by norm_num)
  have hDτb : ∀ x ∈ s, ‖fderiv ℝ τ x‖ ≤ CT := fun x hx => by
    have h1 : ‖fderiv ℝ τ x‖ₑ ≤ ENNReal.ofReal CT := by
      refine le_trans ?_ hDτ
      rw [holderENormOn_one_eq]
      exact (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖fderiv ℝ τ x‖ₑ) x hx).trans
        (le_trans le_self_add le_self_add)
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hCT] at h1
    exact h1
  set ft : E7 → (E7 →L[ℝ] E7) := cc⁻¹ • fderiv ℝ τ with hft
  have hft1 : ContDiffOn ℝ 1 ft s :=
    show ContDiffOn ℝ 1 (fun y => cc⁻¹ • fderiv ℝ τ y) s from hDτ1.const_smul _
  have hftb : ∀ x ∈ s, ‖ft x‖ ≤ 1 := fun x hx => by
    simp only [hft, Pi.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hcc0.le]
    rw [inv_mul_le_iff₀ hcc0]
    linarith [hDτb x hx]
  have hftN : holderENormOn 1 α s ft ≤ 1 := by
    refine (brc_smul α s _ (inv_nonneg.2 hcc0.le)).trans ?_
    calc ENNReal.ofReal cc⁻¹ * holderENormOn 1 α s (fderiv ℝ τ)
        ≤ ENNReal.ofReal cc⁻¹ * ENNReal.ofReal CT := by gcongr
      _ = ENNReal.ofReal (cc⁻¹ * CT) := (ENNReal.ofReal_mul (inv_nonneg.2 hcc0.le)).symm
      _ ≤ 1 := by
        rw [ENNReal.ofReal_le_one, inv_mul_le_iff₀ hcc0]; linarith
  have hGf := hCG c ρ ft hρ hft1 hftb
  have hGf' : holderENormOn 1 α s (brcG k ∘ ft) ≤ CG * 4 := by
    refine hGf.trans ?_
    gcongr
    calc (1 + holderENormOn 1 α s ft) ^ 2 ≤ (1 + 1) ^ 2 := by gcongr
      _ = 4 := by norm_num
  have hTeq : (fun q => brcG k (fderiv ℝ τ q)) = (cc ^ k) • (brcG k ∘ ft) := by
    funext q
    have : fderiv ℝ τ q = cc • ft q := by
      simp only [hft, Pi.smul_apply, smul_smul, mul_inv_cancel₀ hcc0.ne', one_smul]
    rw [this, brcG_smul]
    simp [hft, smul_smul, mul_inv_cancel₀ hcc0.ne']
  rw [hTeq]
  refine (brc_smul α s _ (by positivity)).trans ?_
  calc ENNReal.ofReal (cc ^ k) * holderENormOn 1 α s (brcG k ∘ ft)
      ≤ ENNReal.ofReal (cc ^ k) * (CG * 4) := by gcongr
    _ = ENNReal.ofReal (CG * 4 * cc ^ k) := by
      have : (CG : ℝ≥0∞) = ENNReal.ofReal CG := (ENNReal.ofReal_coe_nnreal).symm
      rw [this, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        mul_comm]
      simp [ENNReal.ofReal_mul]


/-- `C^{0,α}` bound of `x ↦ T x (g x)`. -/
theorem brc_apply_bil0 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0}
    (s : Set E7) (T : E7 → F →L[ℝ] F) (g : E7 → F) :
    holderENormOn 0 α s (fun x => T x (g x)) ≤
      holderENormOn 0 α s T * holderENormOn 0 α s g := by
  have := holderENormOn_zero_bilinear α s (ContinuousLinearMap.id ℝ (F →L[ℝ] F)) T g
  refine this.trans ?_
  have h1 := brc_id_enorm (F := F)
  calc _ ≤ 1 * holderENormOn 0 α s T * holderENormOn 0 α s g := by gcongr
    _ = _ := by ring

/-- `‖g ∘ τ‖_{C^{0,α}} ≤ 2 Cg (1 + CT)` for `g` of class `C^{0,α}` on `B'`. -/
theorem brc_comp_g0 {α : ℝ≥0} (hα : α ≤ 1) {c : E7} {ρ CT Cg : ℝ} (hCT : 0 ≤ CT)
    (hCg : 0 ≤ Cg) {B' : Set E7} {τ : E7 → E7} {g : E7 → F}
    (hτ : ContDiffOn ℝ 2 τ (ball c ρ)) (hτN : holderENormOn 2 α (ball c ρ) τ ≤ ENNReal.ofReal CT)
    (hmap : ∀ q ∈ ball c ρ, τ q ∈ B') (hgN : holderENormOn 0 α B' g ≤ ENNReal.ofReal Cg) :
    holderENormOn 0 α (ball c ρ) (g ∘ τ) ≤ ENNReal.ofReal (2 * Cg * (1 + CT)) := by
  set s := ball c ρ with hs
  have hso : IsOpen s := isOpen_ball
  have hDτ := (brc_deriv_norm_le α s τ).trans hτN
  have hτ1 : ContDiffOn ℝ 1 τ s := hτ.of_le (by norm_num)
  have hτd : ∀ x ∈ s, DifferentiableAt ℝ τ x := fun x hx =>
    (hτ1.differentiableOn one_ne_zero x hx).differentiableAt (hso.mem_nhds hx)
  have hDτx : ∀ x ∈ s, ‖fderiv ℝ τ x‖ ≤ CT := fun x hx => by
    have h1 : ‖fderiv ℝ τ x‖ₑ ≤ ENNReal.ofReal CT := by
      refine le_trans ?_ hDτ
      rw [holderENormOn_one_eq]
      exact (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖fderiv ℝ τ x‖ₑ) x hx).trans
        (le_trans le_self_add le_self_add)
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hCT] at h1
    exact h1
  have hLip : LipschitzOnWith CT.toNNReal τ s := (convex_ball c ρ).lipschitzOnWith_of_nnNorm_fderiv_le
    hτd (fun x hx => by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hDτx x hx).trans (Real.le_coe_toNNReal CT))
  rw [holderENormOn_zero_eq]
  have hg0 := brc_N0_data hCg hgN
  have hS : (⨆ x ∈ s, ‖(g ∘ τ) x‖ₑ) ≤ ENNReal.ofReal Cg := by
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hg0.1 _ (hmap x hx))
  have hH : eHolderNorm α (s.domRestrict (g ∘ τ)) ≤ ENNReal.ofReal (Cg * (1 + CT)) := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    have h1 := hg0.2 (τ x) (hmap x hx) (τ y) (hmap y hy)
    refine h1.trans ?_
    have h2 : edist (τ x) (τ y) ^ (α : ℝ) ≤ ENNReal.ofReal (1 + CT) * edist x y ^ (α : ℝ) := by
      calc edist (τ x) (τ y) ^ (α : ℝ) ≤ (ENNReal.ofReal CT * edist x y) ^ (α : ℝ) := by
            gcongr
            exact hLip hx hy
        _ = ENNReal.ofReal CT ^ (α : ℝ) * edist x y ^ (α : ℝ) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ ≤ _ := by gcongr; exact brc_rpow_le hα hCT
    calc (↑(Cg.toNNReal) : ℝ≥0∞) * edist (τ x) (τ y) ^ (α : ℝ)
        ≤ ENNReal.ofReal Cg * (ENNReal.ofReal (1 + CT) * edist x y ^ (α : ℝ)) := by
          gcongr; exact le_of_eq (by simp [ENNReal.ofReal])
      _ = ENNReal.ofReal (Cg * (1 + CT)) * edist x y ^ (α : ℝ) := by
          rw [← mul_assoc, ENNReal.ofReal_mul hCg]
  calc _ ≤ ENNReal.ofReal Cg + ENNReal.ofReal (Cg * (1 + CT)) := add_le_add hS hH
    _ = ENNReal.ofReal (Cg + Cg * (1 + CT)) :=
        (ENNReal.ofReal_add hCg (by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_nonneg hCg hCT]

/-- `N0 ≤ 2 N1` on a ball of radius `≤ 1`. -/
theorem brc_N0_le_two_N1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} (hα : α ≤ 1)
    {c : E7} {ρ : ℝ} (hρ : ρ ≤ 1) {T : E7 → F} (hT : ContDiffOn ℝ 1 T (ball c ρ)) :
    holderENormOn 0 α (ball c ρ) T ≤ 2 * holderENormOn 1 α (ball c ρ) T := by
  rw [holderENormOn_zero_eq, holderENormOn_one_eq]
  have hH := eHolderNorm_le_two_mul_sup_fderiv hα hρ (c := c) (hT.differentiableOn one_ne_zero)
  generalize (⨆ x ∈ ball c ρ, ‖T x‖ₑ) = a at *
  generalize (⨆ x ∈ ball c ρ, ‖fderiv ℝ T x‖ₑ) = b at *
  generalize eHolderNorm α ((ball c ρ).domRestrict (fderiv ℝ T)) = d at *
  calc a + eHolderNorm α ((ball c ρ).domRestrict T) ≤ a + 2 * b := by gcongr
    _ ≤ a + (a + 2 * b + 2 * d) := add_le_add le_rfl (le_trans le_add_self le_self_add)
    _ = 2 * (a + b + d) := by ring

/-- **Hölder estimate (level `0`) for `q ↦ pullAlt (Dτ q) (g (τ q))`.** -/
theorem brc_comp0 (k : ℕ) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : E7) (ρ CT Cg : ℝ) (B' : Set E7) (τ : E7 → E7) (g : E7 → Alt k),
      ρ ≤ 1 → 0 ≤ CT → 0 ≤ Cg → ContDiffOn ℝ 2 τ (ball c ρ) →
      holderENormOn 2 α (ball c ρ) τ ≤ ENNReal.ofReal CT → (∀ q ∈ ball c ρ, τ q ∈ B') →
      holderENormOn 0 α B' g ≤ ENNReal.ofReal Cg →
      holderENormOn 0 α (ball c ρ) (fun q => pullAlt (fderiv ℝ τ q) (g (τ q))) ≤
        ENNReal.ofReal (K * (1 + CT) ^ (k + 1) * Cg) := by
  obtain ⟨KT, hKT0, hKT⟩ := brc_T_bound k hα
  refine ⟨4 * KT, by positivity, ?_⟩
  intro c ρ CT Cg B' τ g hρ hCT hCg hτ hτN hmap hgN
  set s := ball c ρ with hs
  have hso : IsOpen s := isOpen_ball
  have hDτ1 : ContDiffOn ℝ 1 (fderiv ℝ τ) s := hτ.fderiv_of_isOpen hso (by norm_num)
  have hT1 : ContDiffOn ℝ 1 (fun q => brcG k (fderiv ℝ τ q)) s :=
    ((brcG_contDiff k).of_le (by norm_num)).comp_contDiffOn hDτ1
  have hTN := hKT c ρ CT τ hρ hCT hτ hτN
  have hT0 : holderENormOn 0 α s (fun q => brcG k (fderiv ℝ τ q)) ≤
      2 * ENNReal.ofReal (KT * (1 + CT) ^ k) :=
    (brc_N0_le_two_N1 hα hρ hT1).trans (by gcongr)
  have hgτ := brc_comp_g0 hα hCT hCg hτ hτN hmap hgN
  have hbil := brc_apply_bil0 (α := α) s (fun q => brcG k (fderiv ℝ τ q)) (g ∘ τ)
  refine hbil.trans ?_
  calc _ ≤ 2 * ENNReal.ofReal (KT * (1 + CT) ^ k) * ENNReal.ofReal (2 * Cg * (1 + CT)) :=
        mul_le_mul' hT0 hgτ
    _ = ENNReal.ofReal (4 * KT * (1 + CT) ^ (k + 1) * Cg) := by
        have e : (4 * KT * (1 + CT) ^ (k + 1) * Cg) = (2 * (KT * (1 + CT) ^ k)) * (2 * Cg * (1 + CT)) := by
          ring
        rw [e]
        simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow, ENNReal.ofReal_ofNat]


/-- `Φ_x = Φ_z ∘ τ` on a ball gives `Φ_x^* u = τ^* Φ_z^* u` there. -/
theorem brc_chartReading_local {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] {k : ℕ} {Φx Φz : E7 → M} (hΦz : ContMDiff 𝓘₇ 𝓘₇ ∞ Φz)
    (u : TauCeti.RoughForm 𝓘₇ M ℝ k) {b : E7} {ρ : ℝ} {τ : E7 → E7}
    (hτ : ContDiffOn ℝ 2 τ (ball b ρ)) (hΨ : ∀ q ∈ ball b ρ, Φz (τ q) = Φx q) {q : E7}
    (hq : q ∈ ball b ρ) :
    chartReading Φx u q = pullAlt (fderiv ℝ τ q) (chartReading Φz u (τ q)) := by
  have hτd : DifferentiableAt ℝ τ q :=
    ((hτ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn one_ne_zero q hq).differentiableAt
      (isOpen_ball.mem_nhds hq)
  have hev : Φx =ᶠ[nhds q] Φz ∘ τ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hq) fun y hy => (hΨ y hy).symm
  have hcr : chartReading Φx u q = chartReading (Φz ∘ τ) u q := by
    unfold chartReading
    rw [hev.mfderiv_eq, hev.eq_of_nhds]
    rfl
  rw [hcr]
  exact brc_chartReading_comp _ hΦz τ u q hτd

/-- The scaled reading in the atlas chart `Φ_x` is a multiple of the pull-back by `τ` of the scaled
reading in the chart `Φ_z`. -/
theorem brc_atlas_read {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] {k : ℕ} {Φx Φz : E7 → M} (hΦz : ContMDiff 𝓘₇ 𝓘₇ ∞ Φz)
    (u : TauCeti.RoughForm 𝓘₇ M ℝ k) {ρx ρz : ℝ} (hρx : 0 < ρx) (hρz : 0 < ρz) {b : E7} {ρ : ℝ}
    {τ : E7 → E7} (hτ : ContDiffOn ℝ 2 τ (ball b ρ)) (hΨ : ∀ q ∈ ball b ρ, Φz (τ q) = Φx q)
    {q : E7} (hq : q ∈ ball b ρ) :
    ρx⁻¹ ^ k • chartReading Φx u q =
      (ρz / ρx) ^ k • pullAlt (fderiv ℝ τ q) (ρz⁻¹ ^ k • chartReading Φz u (τ q)) := by
  rw [brc_chartReading_local hΦz u hτ hΨ hq]
  have hps : ∀ (c : ℝ) (w : Alt k), pullAlt (fderiv ℝ τ q) (c • w) = c • pullAlt (fderiv ℝ τ q) w :=
    fun c w => by ext v; rfl
  rw [hps, smul_smul]
  congr 1
  rw [div_pow, inv_pow, inv_pow]
  have : ρz ^ k * (ρz ^ k)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hρz.ne')
  calc (ρx ^ k)⁻¹ = (ρx ^ k)⁻¹ * (ρz ^ k * (ρz ^ k)⁻¹) := by rw [this, mul_one]
    _ = _ := by ring

end Existence
end EinsteinSmallDiameter
