import EinsteinSmallDiameter.Existence.PairChartDefs
import EinsteinSmallDiameter.Existence.LocalScaledAux

/-!
# Pair chart layer, part D: helpers for `lem_localscaled_pair`

* `pd_sup_bound`: weighted pointwise bound of a chart reading by the weighted sup norm (any degree);
* `pd_half`: `C^{1,α}` norm bound of `T ∘ u` on a ball from bounds of `u`, `Du`, Hölder seminorm of `Du`.
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "V8" => EuclideanSpace ℝ (Fin 8)

/-- Pointwise bound of the weighted chart reading by the weighted sup norm: for `δ ∈ [-1,0]`,
`w(x)⁻¹ ‖ρ(x)^{-k} Φ_x^*η (p)‖ ≤ 2 C₀^{k/2} ‖η‖_{C⁰_δ}` on the chart ball. -/
theorem pd_sup_bound {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : 0 < c₀) (A : ScaleAtlas D c₀ C₀ α)
    {δ : ℝ} (hδ : δ ∈ Icc (-1 : ℝ) 0) {k : ℕ} (η : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hS' : ScaleAtlas.weightedSupNorm D δ η ≠ ⊤) (x : D.M) (p : E7) (hp : p ∈ ball (0 : E7) c₀) :
    (D.w δ x)⁻¹ * ‖(D.ρ x)⁻¹ ^ k • chartReading (A.chart x) η p‖ ≤
      2 * C₀ ^ ((k : ℝ) / 2) * (ScaleAtlas.weightedSupNorm D δ η).toReal := by
  set W : ℝ := (D.w δ x)⁻¹ with hW
  set q : ℝ := C₀ ^ ((k : ℝ) / 2) with hq
  set tS : ℝ := (ScaleAtlas.weightedSupNorm D δ η).toReal with htS
  have hC0 := A.C₀_pos hc₀ x
  have hq0 : 0 ≤ q := Real.rpow_nonneg hC0.le _
  have h1 := A.norm_reading_le_formNorm hc₀ η x p hp
  have hcomp := A.rho_compare x p hp
  have hWy : W ≤ 2 * (D.w δ (A.chart x p))⁻¹ :=
    w_inv_le_two_mul D hδ (by linarith [hcomp.1])
  have hfn0 : 0 ≤ formNorm (D.φ (A.chart x p)) (atPoint η (A.chart x p)) := norm_nonneg _
  have hy : ENNReal.ofReal ((D.w δ (A.chart x p))⁻¹ *
      formNorm (D.φ (A.chart x p)) (η (A.chart x p))) ≤ ScaleAtlas.weightedSupNorm D δ η :=
    le_iSup (fun y => ENNReal.ofReal ((D.w δ y)⁻¹ * formNorm (D.φ y) (η y))) (A.chart x p)
  have hy' : (D.w δ (A.chart x p))⁻¹ * formNorm (D.φ (A.chart x p)) (atPoint η (A.chart x p)) ≤ tS :=
    (ENNReal.ofReal_le_iff_le_toReal hS').1 hy
  have hW0 : 0 ≤ W := by
    rw [hW, ScaleAtlas.w_inv_eq (D := D)]
    exact Real.rpow_nonneg (div_nonneg (D.ρ_pos x).le
      (D.gs_pos.trans (D.gs_lt.trans D.LT_lt)).le) _
  calc W * ‖(D.ρ x)⁻¹ ^ k • chartReading (A.chart x) η p‖
      ≤ W * (q * formNorm (D.φ (A.chart x p)) (atPoint η (A.chart x p))) :=
        mul_le_mul_of_nonneg_left h1 hW0
    _ = q * (W * formNorm (D.φ (A.chart x p)) (atPoint η (A.chart x p))) := by ring
    _ ≤ q * (2 * ((D.w δ (A.chart x p))⁻¹ *
          formNorm (D.φ (A.chart x p)) (atPoint η (A.chart x p)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hq0
        calc W * formNorm (D.φ (A.chart x p)) (atPoint η (A.chart x p))
            ≤ (2 * (D.w δ (A.chart x p))⁻¹) * formNorm (D.φ (A.chart x p)) (atPoint η (A.chart x p)) :=
              mul_le_mul_of_nonneg_right hWy hfn0
          _ = _ := by ring
    _ ≤ q * (2 * tS) := mul_le_mul_of_nonneg_left (by linarith) hq0
    _ = 2 * q * tS := by ring

/-- `C^{1,α}` norm of `T ∘ u` on a ball, from `‖u‖ ≤ m`, `‖Du‖ ≤ Z` and the Hölder constant `Z` of `Du`;
`T` any continuous linear map with `‖T‖ ≤ t`, `u` differentiable on the ball. -/
theorem pd_half {α : ℝ≥0} {c : ℝ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : V8 →L[ℝ] G) {t : ℝ} (ht : ‖T‖ ≤ t) (u : E7 → V8)
    (hdiff : ∀ p ∈ ball (0 : E7) c, DifferentiableAt ℝ u p) {m Z : ℝ}
    (hm : ∀ p ∈ ball (0 : E7) c, ‖u p‖ ≤ m) (hZ : ∀ p ∈ ball (0 : E7) c, ‖fderiv ℝ u p‖ ≤ Z)
    (hH : HolderOnWith Z.toNNReal α (fderiv ℝ u) (ball (0 : E7) c)) (hm0 : 0 ≤ m) (hZ0 : 0 ≤ Z) :
    holderENormOn 1 α (ball (0 : E7) c) (fun p => T (u p)) ≤
      ENNReal.ofReal (t * m) + ENNReal.ofReal (t * Z) + ENNReal.ofReal (t * Z) := by
  have ht0 : 0 ≤ t := (norm_nonneg _).trans ht
  have hd : ∀ p ∈ ball (0 : E7) c, fderiv ℝ (fun p => T (u p)) p = T.comp (fderiv ℝ u p) := by
    intro p hp
    exact (T.hasFDerivAt.comp p (hdiff p hp).hasFDerivAt).fderiv
  refine holderENormOn_one_le_of_bounds (a := t * m) (b := t * Z) (L := t * Z) ?_ ?_ ?_
  · intro p hp
    exact (T.le_opNorm _).trans
      (mul_le_mul ht (hm p hp) (norm_nonneg _) ht0)
  · intro p hp
    rw [hd p hp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ht (hZ p hp) (norm_nonneg _) ht0)
  · refine holderOnWith_of_dist_le' fun p hp q hq => ?_
    rw [Real.coe_toNNReal _ (by positivity), hd p hp, hd q hq]
    have h := dist_le_of_holderOnWith' hH hp hq
    rw [Real.coe_toNNReal _ hZ0] at h
    refine le_trans (dist_comp_le T _ _) ?_
    calc _ ≤ t * (Z * dist p q ^ (α : ℝ)) :=
          mul_le_mul (ht) h dist_nonneg ht0
      _ = _ := by ring

theorem pd_enorm_pair {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] (u : X × Y) :
    ‖u‖ₑ ≤ ‖u.1‖ₑ + ‖u.2‖ₑ := by
  have h1 : ‖u‖ₑ = max ‖u.1‖ₑ ‖u.2‖ₑ := by
    show ((‖u‖₊ : ℝ≥0) : ℝ≥0∞) = _
    rw [Prod.nnnorm_def]; exact ENNReal.coe_max _ _
  rw [h1, max_le_iff]
  exact ⟨le_self_add, le_add_self⟩

/-- Pair version of `holderENormOn_zero_clm_triple`: `‖L ∘ (a, b)‖ ≤ ‖L‖ (‖a‖ + ‖b‖)` in `C^{0,α}`. -/
theorem pd_holder_clm_pair {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : (X × Y) →L[ℝ] W) (α : ℝ≥0) (s : Set E7) (a : E7 → X) (b : E7 → Y) :
    holderENormOn 0 α s (fun p => L (a p, b p)) ≤
      ‖L‖ₑ * (holderENormOn 0 α s a + holderENormOn 0 α s b) := by
  have hL : ∀ u : X × Y, ‖L u‖ₑ ≤ ‖L‖ₑ * ‖u‖ₑ := fun u => by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (L.le_opNorm u)
  rw [holderENormOn_zero_eq, holderENormOn_zero_eq, holderENormOn_zero_eq]
  generalize hA : (⨆ x ∈ s, ‖a x‖ₑ) = A
  generalize hB' : (⨆ x ∈ s, ‖b x‖ₑ) = B
  generalize hHa : eHolderNorm α (s.domRestrict a) = Ha
  generalize hHb : eHolderNorm α (s.domRestrict b) = Hb
  have h1 : (⨆ x ∈ s, ‖L (a x, b x)‖ₑ) ≤ ‖L‖ₑ * (A + B) := by
    refine iSup₂_le fun x hx => ?_
    calc _ ≤ ‖L‖ₑ * ‖(a x, b x)‖ₑ := hL _
      _ ≤ ‖L‖ₑ * (‖a x‖ₑ + ‖b x‖ₑ) := mul_le_mul' le_rfl (pd_enorm_pair _)
      _ ≤ _ := by
        refine mul_le_mul' le_rfl ?_
        rw [← hA, ← hB']
        gcongr
        · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖a x‖ₑ) x hx
        · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖b x‖ₑ) x hx
  have h2 : eHolderNorm α (s.domRestrict (fun p => L (a p, b p))) ≤ ‖L‖ₑ * (Ha + Hb) := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    have e1 : edist (L (a x, b x)) (L (a y, b y)) ≤ ‖L‖ₑ * edist (a x, b x) (a y, b y) := by
      rw [edist_eq_enorm_sub, edist_eq_enorm_sub, ← map_sub]
      exact hL _
    have e2 : edist (a x, b x) (a y, b y) ≤ edist (a x) (a y) + edist (b x) (b y) := by
      simp only [Prod.edist_eq, max_le_iff]
      exact ⟨le_self_add, le_add_self⟩
    have ea := edist_le_holder_domRestrict (α := α) a hx hy
    have eb := edist_le_holder_domRestrict (α := α) b hx hy
    rw [hHa] at ea; rw [hHb] at eb
    calc _ ≤ _ := e1
      _ ≤ ‖L‖ₑ * (Ha * edist x y ^ (α : ℝ) + Hb * edist x y ^ (α : ℝ)) :=
          mul_le_mul' le_rfl (e2.trans (add_le_add ea eb))
      _ = _ := by rw [← add_mul, mul_assoc]
  calc _ ≤ ‖L‖ₑ * (A + B) + ‖L‖ₑ * (Ha + Hb) := add_le_add h1 h2
    _ = _ := by rw [← mul_add]; congr 1; ring

end Existence
end EinsteinSmallDiameter
