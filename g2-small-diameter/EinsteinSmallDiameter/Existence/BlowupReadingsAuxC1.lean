import EinsteinSmallDiameter.Existence.HolderBall
import EinsteinSmallDiameter.Existence.G2Frame
import Mathlib.Analysis.Analytic.CPolynomial

/-!
# Helpers of `BlowupReadings.lean` (C): Hölder estimate of `q ↦ pullAlt (Dτ q) (g (τ q))`

`pullAlt_comp_holder_bound'` carries the hypothesis `0 ≤ CT`. (Without it the statement is false: `CT = -1`, `τ ≡ 0`, `k = 0`, `g ≡ 1` has
`holderENormOn 2 α _ τ = 0 ≤ ofReal CT` and `‖g ∘ τ‖ = 1 > 0 = ofReal (K * 0 * 1)`.)
Helpers: `brc_smul` (scalar multiples), `brc_deriv_norm_le` (`‖Dτ‖_{C^{1,α}} ≤ ‖τ‖_{C^{2,α}}`),
`brc_comp_g` (composition `g ∘ τ` with `g` only `C^{1,α}`), `brcG` (pull-back as a smooth, homogeneous
map into `Λᵏ →L Λᵏ`), `brc_apply_bil`.
-/

open Metric Set
open scoped NNReal ENNReal ContDiff

namespace EinsteinSmallDiameter
namespace Existence

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `‖c f‖_{C^{1,α}} ≤ c ‖f‖_{C^{1,α}}` for `c ≥ 0`. -/
theorem brc_smul (α : ℝ≥0) (s : Set E7) (f : E7 → F) {c : ℝ} (hc : 0 ≤ c) :
    holderENormOn 1 α s (c • f) ≤ ENNReal.ofReal c * holderENormOn 1 α s f := by
  rw [holderENormOn_one_eq, holderENormOn_one_eq]
  have hc' : ‖c‖ₑ = ENNReal.ofReal c := Real.eNorm_of_nonneg hc
  have h0 : (⨆ x ∈ s, ‖(c • f) x‖ₑ) ≤ ENNReal.ofReal c * ⨆ x ∈ s, ‖f x‖ₑ := by
    refine iSup₂_le fun x hx => ?_
    simp only [Pi.smul_apply, eNorm_smul, hc']
    exact mul_le_mul' le_rfl (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖f x‖ₑ) x hx)
  have h1 : (⨆ x ∈ s, ‖fderiv ℝ (c • f) x‖ₑ) ≤ ENNReal.ofReal c * ⨆ x ∈ s, ‖fderiv ℝ f x‖ₑ := by
    refine iSup₂_le fun x hx => ?_
    rw [fderiv_const_smul_field]
    simp only [Pi.smul_apply, eNorm_smul, hc']
    exact mul_le_mul' le_rfl (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖fderiv ℝ f x‖ₑ) x hx)
  have h2 : eHolderNorm α (s.domRestrict (fderiv ℝ (c • f))) ≤
      ENNReal.ofReal c * eHolderNorm α (s.domRestrict (fderiv ℝ f)) := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    rw [fderiv_const_smul_field, eDist_eq_eNorm_sub]
    simp only [Pi.smul_apply]
    rw [← smul_sub, eNorm_smul, hc', ← eDist_eq_eNorm_sub, mul_assoc]
    exact mul_le_mul' le_rfl (edist_le_holder_domRestrict (α := α) (s := s) (fderiv ℝ f) hx hy)
  calc _ ≤ ENNReal.ofReal c * (⨆ x ∈ s, ‖f x‖ₑ) + ENNReal.ofReal c * (⨆ x ∈ s, ‖fderiv ℝ f x‖ₑ) +
        ENNReal.ofReal c * eHolderNorm α (s.domRestrict (fderiv ℝ f)) :=
        add_le_add (add_le_add h0 h1) h2
    _ = _ := by ring


/-- `‖D²τ‖` as `iteratedFDeriv 2` equals `‖D(Dτ)‖` (currying isometries). -/
theorem brc_iter2 (τ : E7 → F) (x : E7) :
    ‖iteratedFDeriv ℝ 2 τ x‖ₑ = ‖fderiv ℝ (fderiv ℝ τ) x‖ₑ := by
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, iteratedFDeriv_one_eq',
    ← ofReal_norm, ← ofReal_norm, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

/-- The Hölder seminorm of `iteratedFDeriv 2 τ` equals that of `D(Dτ)`. -/
theorem brc_iter2_edist (α : ℝ≥0) (s : Set E7) (τ : E7 → F) :
    eHolderNorm α (s.domRestrict (iteratedFDeriv ℝ 2 τ)) =
      eHolderNorm α (s.domRestrict (fderiv ℝ (fderiv ℝ τ))) := by
  refine eHolderNorm_congr_edist α fun x y => ?_
  show edist (iteratedFDeriv ℝ 2 τ x) (iteratedFDeriv ℝ 2 τ y) = _
  rw [iteratedFDeriv_succ_eq_comp_right (x := (x : E7)), iteratedFDeriv_succ_eq_comp_right (x := (y : E7)),
    Function.comp_apply, Function.comp_apply, iteratedFDeriv_one_eq', iteratedFDeriv_one_eq',
    LinearIsometryEquiv.edist_map, LinearIsometryEquiv.edist_map]
  rfl

/-- `‖Dτ‖_{C^{1,α}(s)} ≤ ‖τ‖_{C^{2,α}(s)}`. -/
theorem brc_deriv_norm_le (α : ℝ≥0) (s : Set E7) (τ : E7 → F) :
    holderENormOn 1 α s (fderiv ℝ τ) ≤ holderENormOn 2 α s τ := by
  rw [holderENormOn_one_eq]
  unfold holderENormOn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, enorm_iteratedFDeriv_zero',
    brc_iter2, brc_iter2_edist]
  have h1 : (⨆ x ∈ s, ‖iteratedFDeriv ℝ 1 τ x‖ₑ) = ⨆ x ∈ s, ‖fderiv ℝ τ x‖ₑ := by
    refine iSup_congr fun x => iSup_congr fun hx => ?_
    rw [iteratedFDeriv_one_eq', ← ofReal_norm, ← ofReal_norm, LinearIsometryEquiv.norm_map]
  rw [h1]
  generalize (⨆ x ∈ s, ‖τ x‖ₑ) = a
  generalize (⨆ x ∈ s, ‖fderiv ℝ τ x‖ₑ) = b
  generalize (⨆ x ∈ s, ‖fderiv ℝ (fderiv ℝ τ) x‖ₑ) = c
  generalize eHolderNorm α (s.domRestrict (fderiv ℝ (fderiv ℝ τ))) = d
  calc b + c + d ≤ a + (b + c + d) := le_add_self
    _ = _ := by ring


/-- `CT^α ≤ 1 + CT` in `ℝ≥0∞` for `α ≤ 1`. -/
theorem brc_rpow_le {α : ℝ≥0} (hα : α ≤ 1) {CT : ℝ} (hCT : 0 ≤ CT) :
    ENNReal.ofReal CT ^ (α : ℝ) ≤ ENNReal.ofReal (1 + CT) := by
  rw [ENNReal.ofReal_rpow_of_nonneg hCT (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hα' : (α : ℝ) ≤ 1 := by exact_mod_cast hα
  rcases le_total CT 1 with h | h
  · have := Real.rpow_le_one hCT h (by positivity : (0:ℝ) ≤ α)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h hα'
    simp at this
    linarith

/-- `‖g ∘ τ‖_{C^{1,α}(B)} ≤ 5 (1+CT)² Cg` for `g` of class `C^{1,α}` on `B'`, `τ` of class `C^{2,α}`, `ρ ≤ 1`. -/
theorem brc_comp_g {α : ℝ≥0} (hα : α ≤ 1) {c : E7} {ρ CT Cg : ℝ} (hρ : ρ ≤ 1) (hCT : 0 ≤ CT)
    (hCg : 0 ≤ Cg) {B' : Set E7} (hB' : IsOpen B') {τ : E7 → E7} {g : E7 → F}
    (hτ : ContDiffOn ℝ 2 τ (ball c ρ)) (hτN : holderENormOn 2 α (ball c ρ) τ ≤ ENNReal.ofReal CT)
    (hmap : ∀ q ∈ ball c ρ, τ q ∈ B') (hg : ContDiffOn ℝ 1 g B')
    (hgN : holderENormOn 1 α B' g ≤ ENNReal.ofReal Cg) :
    holderENormOn 1 α (ball c ρ) (g ∘ τ) ≤ ENNReal.ofReal (5 * (1 + CT) ^ 2 * Cg) := by
  set s := ball c ρ with hs
  have hso : IsOpen s := isOpen_ball
  have hDτ := (brc_deriv_norm_le α s τ).trans hτN
  rw [holderENormOn_one_eq] at hDτ hgN
  have hτ1 : ContDiffOn ℝ 1 τ s := hτ.of_le (by norm_num)
  have hτd : ∀ x ∈ s, DifferentiableAt ℝ τ x := fun x hx =>
    (hτ1.differentiableOn one_ne_zero x hx).differentiableAt (hso.mem_nhds hx)
  have hDτ1 : ContDiffOn ℝ 1 (fderiv ℝ τ) s := hτ.fderiv_of_isOpen hso (by norm_num)
  have hDτd : DifferentiableOn ℝ (fderiv ℝ τ) s := hDτ1.differentiableOn one_ne_zero
  have hgd : ∀ y ∈ B', DifferentiableAt ℝ g y := fun y hy =>
    (hg.differentiableOn one_ne_zero y hy).differentiableAt (hB'.mem_nhds hy)
  -- consequences of the hypotheses
  have hSτ1 : (⨆ x ∈ s, ‖fderiv ℝ τ x‖ₑ) ≤ ENNReal.ofReal CT :=
    le_trans (le_trans le_self_add le_self_add) hDτ
  have hSτ2 : (⨆ x ∈ s, ‖fderiv ℝ (fderiv ℝ τ) x‖ₑ) ≤ ENNReal.ofReal CT :=
    le_trans (le_trans le_add_self le_self_add) hDτ
  have hSg0 : (⨆ x ∈ B', ‖g x‖ₑ) ≤ ENNReal.ofReal Cg :=
    le_trans (le_trans le_self_add le_self_add) hgN
  have hSg1 : (⨆ x ∈ B', ‖fderiv ℝ g x‖ₑ) ≤ ENNReal.ofReal Cg :=
    le_trans (le_trans le_add_self le_self_add) hgN
  have hHg : eHolderNorm α (B'.domRestrict (fderiv ℝ g)) ≤ ENNReal.ofReal Cg :=
    le_trans le_add_self hgN
  have hDτx : ∀ x ∈ s, ‖fderiv ℝ τ x‖ₑ ≤ ENNReal.ofReal CT := fun x hx =>
    (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖fderiv ℝ τ x‖ₑ) x hx).trans hSτ1
  have hDτx' : ∀ x ∈ s, ‖fderiv ℝ τ x‖₊ ≤ CT.toNNReal := fun x hx => by
    have := hDτx x hx
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hCT] at this
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact this.trans (Real.le_coe_toNNReal CT)
  have hLip : LipschitzOnWith CT.toNNReal τ s :=
    (convex_ball c ρ).lipschitzOnWith_of_nnNorm_fderiv_le hτd hDτx'
  have hDg2 := eHolderNorm_le_two_mul_sup_fderiv hα hρ (c := c) hDτd
  have hcomp : ∀ x ∈ s, fderiv ℝ (g ∘ τ) x = (fderiv ℝ g (τ x)).comp (fderiv ℝ τ x) :=
    fun x hx => fderiv_comp x (hgd _ (hmap x hx)) (hτd x hx)
  rw [holderENormOn_one_eq]
  have hS0 : (⨆ x ∈ s, ‖(g ∘ τ) x‖ₑ) ≤ ENNReal.ofReal Cg :=
    iSup₂_le fun x hx => (le_iSup₂ (f := fun x (_ : x ∈ B') => ‖g x‖ₑ) (τ x) (hmap x hx)).trans hSg0
  have hS1 : (⨆ x ∈ s, ‖fderiv ℝ (g ∘ τ) x‖ₑ) ≤ ENNReal.ofReal Cg * ENNReal.ofReal CT := by
    refine iSup₂_le fun x hx => ?_
    rw [hcomp x hx]
    refine (ContinuousLinearMap.opENorm_comp_le _ _).trans (mul_le_mul' ?_ (hDτx x hx))
    exact (le_iSup₂ (f := fun x (_ : x ∈ B') => ‖fderiv ℝ g x‖ₑ) (τ x) (hmap x hx)).trans hSg1
  have hH : eHolderNorm α (s.domRestrict (fderiv ℝ (g ∘ τ))) ≤
      ENNReal.ofReal (3 * (1 + CT) ^ 2 * Cg) := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    rw [hcomp x hx, hcomp y hy, eDist_eq_eNorm_sub]
    have hdecomp : (fderiv ℝ g (τ x)).comp (fderiv ℝ τ x) - (fderiv ℝ g (τ y)).comp (fderiv ℝ τ y)
        = (fderiv ℝ g (τ x) - fderiv ℝ g (τ y)).comp (fderiv ℝ τ x) +
          (fderiv ℝ g (τ y)).comp (fderiv ℝ τ x - fderiv ℝ τ y) := by
      ext v; simp
    rw [hdecomp]
    have e1 : ‖fderiv ℝ g (τ x) - fderiv ℝ g (τ y)‖ₑ ≤
        ENNReal.ofReal Cg * (ENNReal.ofReal (1 + CT) * edist x y ^ (α : ℝ)) := by
      rw [← eDist_eq_eNorm_sub]
      refine (edist_le_holder_domRestrict (α := α) (s := B') (fderiv ℝ g) (hmap x hx)
        (hmap y hy)).trans ?_
      refine mul_le_mul' hHg ?_
      calc edist (τ x) (τ y) ^ (α : ℝ) ≤ (ENNReal.ofReal CT * edist x y) ^ (α : ℝ) := by
            gcongr
            exact hLip hx hy
        _ = ENNReal.ofReal CT ^ (α : ℝ) * edist x y ^ (α : ℝ) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ ≤ _ := by gcongr; exact brc_rpow_le hα hCT
    have e2 : ‖fderiv ℝ τ x - fderiv ℝ τ y‖ₑ ≤
        2 * ENNReal.ofReal CT * edist x y ^ (α : ℝ) := by
      rw [← eDist_eq_eNorm_sub]
      refine (edist_le_holder_domRestrict (α := α) (s := s) (fderiv ℝ τ) hx hy).trans ?_
      gcongr
      exact hDg2.trans (by gcongr)
    have e4 : ‖fderiv ℝ g (τ y)‖ₑ ≤ ENNReal.ofReal Cg :=
      (le_iSup₂ (f := fun x (_ : x ∈ B') => ‖fderiv ℝ g x‖ₑ) (τ y) (hmap y hy)).trans hSg1
    calc _ ≤ ‖(fderiv ℝ g (τ x) - fderiv ℝ g (τ y)).comp (fderiv ℝ τ x)‖ₑ +
          ‖(fderiv ℝ g (τ y)).comp (fderiv ℝ τ x - fderiv ℝ τ y)‖ₑ := eNorm_add_le _ _
      _ ≤ ‖fderiv ℝ g (τ x) - fderiv ℝ g (τ y)‖ₑ * ‖fderiv ℝ τ x‖ₑ +
          ‖fderiv ℝ g (τ y)‖ₑ * ‖fderiv ℝ τ x - fderiv ℝ τ y‖ₑ :=
        add_le_add (ContinuousLinearMap.opENorm_comp_le _ _)
          (ContinuousLinearMap.opENorm_comp_le _ _)
      _ ≤ ENNReal.ofReal Cg * (ENNReal.ofReal (1 + CT) * edist x y ^ (α : ℝ)) *
            ENNReal.ofReal CT +
          ENNReal.ofReal Cg * (2 * ENNReal.ofReal CT * edist x y ^ (α : ℝ)) :=
        add_le_add (mul_le_mul' e1 (hDτx x hx)) (mul_le_mul' e4 e2)
      _ = (ENNReal.ofReal Cg * (ENNReal.ofReal (1 + CT) * ENNReal.ofReal CT +
            2 * ENNReal.ofReal CT)) * edist x y ^ (α : ℝ) := by ring
      _ = ENNReal.ofReal (Cg * ((1 + CT) * CT + 2 * CT)) * edist x y ^ (α : ℝ) := by
        congr 1
        symm
        rw [ENNReal.ofReal_mul hCg, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        simp
      _ ≤ _ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        nlinarith [mul_nonneg hCg hCT, mul_nonneg hCg (sq_nonneg CT)]
  calc _ ≤ ENNReal.ofReal Cg + ENNReal.ofReal Cg * ENNReal.ofReal CT +
        ENNReal.ofReal (3 * (1 + CT) ^ 2 * Cg) := add_le_add (add_le_add hS0 hS1) hH
    _ = ENNReal.ofReal (Cg + Cg * CT + 3 * (1 + CT) ^ 2 * Cg) := by
        rw [← ENNReal.ofReal_mul hCg, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [sq_nonneg CT, mul_nonneg hCg hCT, mul_nonneg hCg (sq_nonneg CT)]


/-- Pull-back by a linear map as a continuous linear map on `Λᵏ`. -/
noncomputable abbrev brcG (k : ℕ) : (E7 →L[ℝ] E7) → (Alt k →L[ℝ] Alt k) :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM

/-- `brcG k A w = pullAlt A w`. -/
theorem brcG_apply {k : ℕ} (A : E7 →L[ℝ] E7) (w : Alt k) : brcG k A w = pullAlt A w := rfl

/-- `brcG k` is smooth (it is polynomial). -/
theorem brcG_contDiff (k : ℕ) : ContDiff ℝ ∞ (brcG k) := by
  rw [contDiff_iff_contDiffAt]
  intro A
  exact (ContinuousAlternatingMap.cpolynomialAt_compContinuousLinearMapCLM (ι := Fin k) (G := ℝ) (F := E7) A).analyticAt.contDiffAt

/-- `brcG k` is homogeneous of degree `k`. -/
theorem brcG_smul (k : ℕ) (t : ℝ) (A : E7 →L[ℝ] E7) : brcG k (t • A) = t ^ k • brcG k A := by
  ext w v
  simp only [brcG_apply, pullAlt_apply, smul_apply]
  rw [show (fun i => t • A (v i)) = fun i => t • A (v i) from rfl, ContinuousAlternatingMap.map_smul_univ]
  simp


/-- The evaluation bilinear map has norm `≤ 1` (stated for generic `F` to get the instances). -/
theorem brc_id_enorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ‖(ContinuousLinearMap.id ℝ (F →L[ℝ] F) : (F →L[ℝ] F) →L[ℝ] F →L[ℝ] F)‖ₑ ≤ 1 := by
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 ContinuousLinearMap.norm_id_le

/-- `C^{1,α}` bound of `x ↦ T x (g x)`, `T` operator valued. -/
theorem brc_apply_bil {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} (hα : α ≤ 1)
    {c : E7} {ρ : ℝ} (hρ : ρ ≤ 1) {T : E7 → F →L[ℝ] F} {g : E7 → F}
    (hT : ContDiffOn ℝ 1 T (ball c ρ)) (hg : ContDiffOn ℝ 1 g (ball c ρ)) :
    holderENormOn 1 α (ball c ρ) (fun x => T x (g x)) ≤
      4 * holderENormOn 1 α (ball c ρ) T * holderENormOn 1 α (ball c ρ) g := by
  have := holderENormOn_one_bilinear hα hρ (ContinuousLinearMap.id ℝ (F →L[ℝ] F)) hT hg
  refine this.trans ?_
  exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl brc_id_enorm) le_rfl) le_rfl |>.trans
    (by simp)

theorem pullAlt_comp_holder_bound' (k : ℕ) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ K : ℝ, ∀ (c : E7) (ρ CT Cg : ℝ) (B' : Set E7) (τ : E7 → E7) (g : E7 → Alt k),
      ρ ≤ 1 → 0 ≤ CT → IsOpen B' → ContDiffOn ℝ 2 τ (ball c ρ) →
      holderENormOn 2 α (ball c ρ) τ ≤ ENNReal.ofReal CT → (∀ q ∈ ball c ρ, τ q ∈ B') →
      ContDiffOn ℝ 1 g B' → holderENormOn 1 α B' g ≤ ENNReal.ofReal Cg →
      holderENormOn 1 α (ball c ρ) (fun q => pullAlt (fderiv ℝ τ q) (g (τ q))) ≤
        ENNReal.ofReal (K * (1 + CT) ^ (k + 2) * Cg) := by
  obtain ⟨CG, hCG⟩ := holderENormOn_one_comp (F₁ := E7 →L[ℝ] E7) (F₂ := Alt k →L[ℝ] Alt k) hα
    (G := brcG k) (R := 1) (U := Set.univ) isOpen_univ (Set.subset_univ _)
    ((brcG_contDiff k).contDiffOn.of_le (by norm_num))
  refine ⟨80 * CG, ?_⟩
  intro c ρ CT Cg B' τ g hρ hCT hB' hτ hτN hmap hg hgN
  set s := ball c ρ with hs
  have hso : IsOpen s := isOpen_ball
  set cc : ℝ := 1 + CT with hcc
  have hcc0 : 0 < cc := by positivity
  have hCg' : ENNReal.ofReal Cg = ENNReal.ofReal (max Cg 0) := by
    rw [ENNReal.ofReal_max]; simp
  have hcg := brc_comp_g hα hρ hCT (le_max_right Cg 0) hB' hτ hτN hmap hg (hCg' ▸ hgN)
  have hDτ := (brc_deriv_norm_le α s τ).trans hτN
  have hDτ1 : ContDiffOn ℝ 1 (fderiv ℝ τ) s := hτ.fderiv_of_isOpen hso (by norm_num)
  have hτ1 : ContDiffOn ℝ 1 τ s := hτ.of_le (by norm_num)
  have hDτb : ∀ x ∈ s, ‖fderiv ℝ τ x‖ ≤ CT := fun x hx => by
    have h1 : ‖fderiv ℝ τ x‖ₑ ≤ ENNReal.ofReal CT := by
      refine le_trans ?_ hDτ
      rw [holderENormOn_one_eq]
      exact (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖fderiv ℝ τ x‖ₑ) x hx).trans
        (le_trans le_self_add le_self_add)
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hCT] at h1
    exact h1
  -- the scaled derivative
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
  have hT1 : ContDiffOn ℝ 1 (fun q => brcG k (fderiv ℝ τ q)) s :=
    ((brcG_contDiff k).of_le (by norm_num)).comp_contDiffOn hDτ1
  have hgτ1 : ContDiffOn ℝ 1 (g ∘ τ) s := hg.comp hτ1 hmap
  have hTN : holderENormOn 1 α s (fun q => brcG k (fderiv ℝ τ q)) ≤
      ENNReal.ofReal (cc ^ k) * (CG * 4) := by
    rw [hTeq]
    exact (brc_smul α s _ (by positivity)).trans (by gcongr)
  have hbil := brc_apply_bil (F := Alt k) hα hρ hT1 hgτ1
  have hfun : (fun q => pullAlt (fderiv ℝ τ q) (g (τ q))) =
      fun x => (brcG k (fderiv ℝ τ x)) ((g ∘ τ) x) := rfl
  rw [hfun]
  refine hbil.trans ?_
  have hcg' : holderENormOn 1 α s (g ∘ τ) ≤ ENNReal.ofReal (5 * cc ^ 2 * max Cg 0) := hcg
  have hfin : 4 * holderENormOn 1 α s (fun q => brcG k (fderiv ℝ τ q)) *
      holderENormOn 1 α s (g ∘ τ) ≤
      4 * (ENNReal.ofReal (cc ^ k) * (CG * 4)) * ENNReal.ofReal (5 * cc ^ 2 * max Cg 0) :=
    mul_le_mul' (mul_le_mul' le_rfl hTN) hcg'
  calc _ ≤ _ := hfin
    _ = ENNReal.ofReal (80 * CG * cc ^ (k + 2) * max Cg 0) := by
        have e : (80 * (CG:ℝ) * cc ^ (k + 2) * max Cg 0) =
            (4 * (cc ^ k * (CG * 4))) * (5 * cc ^ 2 * max Cg 0) := by ring
        rw [e]
        simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow, ENNReal.ofReal_one,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
    _ ≤ _ := by
        rcases le_total 0 Cg with h | h
        · rw [max_eq_left h]
        · rw [max_eq_right h]; simp

end Existence
end EinsteinSmallDiameter
