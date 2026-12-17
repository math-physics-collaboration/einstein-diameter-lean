import EinsteinSmallDiameter.Existence.Data
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Hölder calculus on Euclidean balls ((N1)-(N4))

Estimates for `holderENormOn k α s f = ∑_{j ≤ k} sup_s ‖Dʲf‖ + [Dᵏf]_{α;s}` (`Data.lean`), for
`k ≤ 1`, which is all that is used on the analytic side (the weights only multiply these
norms by constants). Balls have radius `≤ 1`, so `diam ≤ 2` and `[g]_α ≤ 2 sup ‖Dg‖`.

Lemmas: `holderENormOn_mono`, `eHolderNorm_le_two_mul_sup_fderiv`, `holderENormOn_zero_bilinear`,
`holderENormOn_one_bilinear`, `holderENormOn_one_comp`, `holderENormOn_comp_smul`.
-/

open Metric Set
open scoped NNReal ENNReal

namespace EinsteinSmallDiameter
namespace Existence

variable {F F₁ F₂ F₃ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

/-- Pointwise bound by the Hölder norm: `|u x - u y| ≤ [u]_α |x - y|^α`. -/
theorem edist_le_eHolderNorm_mul {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    (α : ℝ≥0) (u : X → Y) (x y : X) :
    edist (u x) (u y) ≤ eHolderNorm α u * edist x y ^ (α : ℝ) := by
  by_cases hx : x = y
  · simp [hx]
  have h₁ : edist x y ^ (α : ℝ) ≠ 0 :=
    (Ne.symm <| ne_of_lt <| ENNReal.rpow_pos (edist_pos.2 hx) (edist_lt_top x y).ne)
  have h₂ : edist x y ^ (α : ℝ) ≠ ∞ := by simp [(edist_lt_top x y).ne]
  rw [← ENNReal.div_le_iff h₁ h₂]
  refine le_iInf₂ fun C hC => ?_
  rw [ENNReal.div_le_iff h₁ h₂]
  exact hC x y

/-- Converse: a pointwise bound gives a bound on the Hölder norm. -/
theorem eHolderNorm_le_of_edist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {α : ℝ≥0} {u : X → Y} {C : ℝ≥0∞}
    (h : ∀ x y, edist (u x) (u y) ≤ C * edist x y ^ (α : ℝ)) : eHolderNorm α u ≤ C := by
  by_cases hC : C = ⊤
  · simp [hC]
  lift C to ℝ≥0 using hC
  exact HolderWith.eHolderNorm_le (fun x y => h x y)

omit [NormedSpace ℝ F] in
/-- Pointwise Hölder bound on a set. -/
theorem edist_le_holder_domRestrict {α : ℝ≥0} {s : Set E7} (u : E7 → F) {x y : E7}
    (hx : x ∈ s) (hy : y ∈ s) :
    edist (u x) (u y) ≤ eHolderNorm α (s.domRestrict u) * edist x y ^ (α : ℝ) := by
  simpa [Set.domRestrict, Subtype.edist_eq] using
    edist_le_eHolderNorm_mul α (s.domRestrict u) ⟨x, hx⟩ ⟨y, hy⟩

omit [NormedSpace ℝ F] in
/-- Hölder norm on a set from a pointwise bound. -/
theorem holder_domRestrict_le {α : ℝ≥0} {s : Set E7} {u : E7 → F} {C : ℝ≥0∞}
    (h : ∀ x ∈ s, ∀ y ∈ s, edist (u x) (u y) ≤ C * edist x y ^ (α : ℝ)) :
    eHolderNorm α (s.domRestrict u) ≤ C := by
  refine eHolderNorm_le_of_edist_le fun x y => ?_
  simpa [Set.domRestrict, Subtype.edist_eq] using h x x.2 y y.2

/-- `d ≤ 2 d^α` for `0 ≤ d ≤ 2`, `α ≤ 1`. -/
theorem real_le_two_mul_rpow {α : ℝ≥0} (hα : α ≤ 1) {d : ℝ} (h0 : 0 ≤ d) (h2 : d ≤ 2) :
    d ≤ 2 * d ^ (α : ℝ) := by
  rcases h0.eq_or_lt with rfl | hd
  · simpa using Real.rpow_nonneg le_rfl _
  have hα' : (α : ℝ) ≤ 1 := by exact_mod_cast hα
  have h1 : d ^ (1 - (α : ℝ)) ≤ 2 := by
    calc d ^ (1 - (α : ℝ)) ≤ 2 ^ (1 - (α : ℝ)) :=
          Real.rpow_le_rpow h0 h2 (by linarith)
      _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simp)
      _ = 2 := by simp
  have : d = d ^ (α : ℝ) * d ^ (1 - (α : ℝ)) := by
    rw [← Real.rpow_add hd]; simp
  calc d = d ^ (α : ℝ) * d ^ (1 - (α : ℝ)) := this
    _ ≤ d ^ (α : ℝ) * 2 := by gcongr
    _ = 2 * d ^ (α : ℝ) := by ring

/-- **Lemma.** The norm is monotone in the set. Proof: `iSup` over a smaller set
(`biSup_mono`), `eHolderNorm` of a restriction to a subset (`HolderOnWith.mono` through
`eHolderNorm` characterisations, e.g. `eHolderNorm_le_iff`-type lemmas or by unfolding the
infimum). -/
theorem holderENormOn_mono (k : ℕ) (α : ℝ≥0) {s t : Set E7} (hst : s ⊆ t) (f : E7 → F) :
    holderENormOn k α s f ≤ holderENormOn k α t f := by
  unfold holderENormOn
  exact add_le_add (Finset.sum_le_sum fun j _ => biSup_mono hst)
    (holder_domRestrict_le fun x hx y hy => edist_le_holder_domRestrict _ (hst hx) (hst hy))

/-- **Lemma (Lipschitz ⇒ Hölder on a unit ball).** For `f` differentiable on a ball of radius
`r ≤ 1` and `α ≤ 1`: `[f]_{α} ≤ 2 sup ‖Df‖`. Proof: mean value inequality on the convex ball
(`Convex.norm_image_sub_le_of_norm_fderiv_le`), and `|x - y| = |x - y|^α |x - y|^{1-α}` with
`|x - y| ≤ 2` so `|x - y|^{1-α} ≤ 2`. Use
`HolderOnWith` and `eHolderNorm` lemmas such as `HolderOnWith.eHolderNorm_le`. -/
theorem eHolderNorm_le_two_mul_sup_fderiv {α : ℝ≥0} (hα : α ≤ 1) {c : E7} {r : ℝ} (hr : r ≤ 1)
    {f : E7 → F} (hf : DifferentiableOn ℝ f (ball c r)) :
    eHolderNorm α ((ball c r).domRestrict f) ≤ 2 * ⨆ x ∈ ball c r, ‖fderiv ℝ f x‖ₑ := by
  by_cases hM : (⨆ x ∈ ball c r, ‖fderiv ℝ f x‖ₑ) = ⊤
  · rw [hM, ENNReal.mul_top (by norm_num)]; exact le_top
  lift (⨆ x ∈ ball c r, ‖fderiv ℝ f x‖ₑ) to ℝ≥0 using hM with m hm
  have hb : ∀ x ∈ ball c r, ‖fderiv ℝ f x‖ ≤ m := by
    intro x hx
    have : ‖fderiv ℝ f x‖ₑ ≤ (m : ℝ≥0∞) := hm ▸ le_iSup₂ (f := fun x (_ : x ∈ ball c r) => ‖fderiv ℝ f x‖ₑ) x hx
    exact_mod_cast this
  have hdiff : ∀ x ∈ ball c r, DifferentiableAt ℝ f x := fun x hx =>
    (hf x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  refine holder_domRestrict_le fun x hx y hy => ?_
  have hmv := (convex_ball c r).norm_image_sub_le_of_norm_fderiv_le hdiff hb hy hx
  have hd0 : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hd2 : ‖x - y‖ ≤ 2 := by
    have := dist_triangle_right x y c
    rw [dist_eq_norm] at this
    have h1 := mem_ball.1 hx; have h2 := mem_ball.1 hy
    linarith
  have key : ‖f x - f y‖ ≤ 2 * m * ‖x - y‖ ^ (α : ℝ) := by
    calc ‖f x - f y‖ ≤ m * ‖x - y‖ := hmv
      _ ≤ m * (2 * ‖x - y‖ ^ (α : ℝ)) := by gcongr; exact real_le_two_mul_rpow hα hd0 hd2
      _ = _ := by ring
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  rw [ENNReal.ofReal_rpow_of_nonneg hd0 (by positivity)]
  have : (2 * (m : ℝ≥0∞)) = ENNReal.ofReal (2 * m) := by
    rw [ENNReal.ofReal_mul (by norm_num)]; simp
  rw [this, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal key

/-- Pointwise product rule for a bilinear map, in `ℝ≥0∞`. -/
theorem enorm_bil_sub_le (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {m : ℝ≥0∞} (hm : ‖B‖ₑ ≤ m) (a a' : F₁)
    (b b' : F₂) :
    ‖B a b - B a' b'‖ₑ ≤ m * (‖a - a'‖ₑ * ‖b‖ₑ + ‖a'‖ₑ * ‖b - b'‖ₑ) := by
  have : B a b - B a' b' = B (a - a') b + B a' (b - b') := by simp
  rw [this]
  refine (eNorm_add_le _ _).trans ?_
  have h1 := B.le_opENorm₂ (a - a') b
  have h2 := B.le_opENorm₂ a' (b - b')
  calc _ ≤ ‖B‖ₑ * ‖a - a'‖ₑ * ‖b‖ₑ + ‖B‖ₑ * ‖a'‖ₑ * ‖b - b'‖ₑ := add_le_add h1 h2
    _ ≤ m * ‖a - a'‖ₑ * ‖b‖ₑ + m * ‖a'‖ₑ * ‖b - b'‖ₑ := by gcongr
    _ = _ := by ring

/-- Sup bound of a bilinear expression. -/
theorem sup_enorm_bil_le (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {m : ℝ≥0∞} (hm : ‖B‖ₑ ≤ m) (s : Set E7)
    (u : E7 → F₁) (v : E7 → F₂) :
    (⨆ x ∈ s, ‖B (u x) (v x)‖ₑ) ≤ m * (⨆ x ∈ s, ‖u x‖ₑ) * (⨆ x ∈ s, ‖v x‖ₑ) := by
  refine iSup₂_le fun x hx => ?_
  refine (B.le_opENorm₂ _ _).trans ?_
  gcongr
  · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖u x‖ₑ) x hx
  · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖v x‖ₑ) x hx

/-- Hölder seminorm of a bilinear expression on a set. -/
theorem holder_bil_le (α : ℝ≥0) (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {m : ℝ≥0∞} (hm : ‖B‖ₑ ≤ m)
    (s : Set E7) (u : E7 → F₁) (v : E7 → F₂) :
    eHolderNorm α (s.domRestrict fun x => B (u x) (v x)) ≤
      m * (eHolderNorm α (s.domRestrict u) * (⨆ x ∈ s, ‖v x‖ₑ) +
        (⨆ x ∈ s, ‖u x‖ₑ) * eHolderNorm α (s.domRestrict v)) := by
  refine holder_domRestrict_le fun x hx y hy => ?_
  rw [eDist_eq_eNorm_sub]
  refine (enorm_bil_sub_le B hm _ _ _ _).trans ?_
  have hu := edist_le_holder_domRestrict (α := α) (s := s) u hx hy
  have hv := edist_le_holder_domRestrict (α := α) (s := s) v hx hy
  rw [eDist_eq_eNorm_sub] at hu hv
  have hvx : ‖v x‖ₑ ≤ ⨆ x ∈ s, ‖v x‖ₑ := le_iSup₂ (f := fun x (_ : x ∈ s) => ‖v x‖ₑ) x hx
  have huy : ‖u y‖ₑ ≤ ⨆ x ∈ s, ‖u x‖ₑ := le_iSup₂ (f := fun x (_ : x ∈ s) => ‖u x‖ₑ) y hy
  calc _ ≤ m * ((eHolderNorm α (s.domRestrict u) * edist x y ^ (α : ℝ)) * (⨆ x ∈ s, ‖v x‖ₑ) +
        (⨆ x ∈ s, ‖u x‖ₑ) * (eHolderNorm α (s.domRestrict v) * edist x y ^ (α : ℝ))) := by
        gcongr
    _ = _ := by ring

/-- `‖D⁰f‖ₑ = ‖f‖ₑ`. -/
theorem enorm_iteratedFDeriv_zero' (f : E7 → F) (x : E7) :
    ‖iteratedFDeriv ℝ 0 f x‖ₑ = ‖f x‖ₑ := by
  rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← ofReal_norm, ← ofReal_norm,
    LinearIsometryEquiv.norm_map]

/-- `D¹f` is `Df` up to the currying isometry. -/
theorem iteratedFDeriv_one_eq' (f : E7 → F) (x : E7) :
    iteratedFDeriv ℝ 1 f x = (continuousMultilinearCurryFin1 ℝ E7 F).symm (fderiv ℝ f x) := by
  ext m; simp

/-- The Hölder norm only depends on the distances between values. -/
theorem eHolderNorm_congr_edist {X Y Y' : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Y'] (α : ℝ≥0) {u : X → Y} {v : X → Y'}
    (h : ∀ x y, edist (u x) (u y) = edist (v x) (v y)) : eHolderNorm α u = eHolderNorm α v := by
  apply le_antisymm
  · refine eHolderNorm_le_of_edist_le fun x y => ?_
    rw [h]; exact edist_le_eHolderNorm_mul α v x y
  · refine eHolderNorm_le_of_edist_le fun x y => ?_
    rw [← h]; exact edist_le_eHolderNorm_mul α u x y

/-- `holderENormOn 0` in terms of `f` itself. -/
theorem holderENormOn_zero_eq (α : ℝ≥0) (s : Set E7) (f : E7 → F) :
    holderENormOn 0 α s f = (⨆ x ∈ s, ‖f x‖ₑ) + eHolderNorm α (s.domRestrict f) := by
  unfold holderENormOn
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, enorm_iteratedFDeriv_zero']
  congr 1
  refine eHolderNorm_congr_edist α fun x y => ?_
  rw [iteratedFDeriv_zero_eq_comp]
  exact (continuousMultilinearCurryFin0 ℝ E7 F).symm.isometry.edist_eq _ _

/-- `holderENormOn 1` in terms of `f` and `fderiv ℝ f`. -/
theorem holderENormOn_one_eq (α : ℝ≥0) (s : Set E7) (f : E7 → F) :
    holderENormOn 1 α s f = (⨆ x ∈ s, ‖f x‖ₑ) + (⨆ x ∈ s, ‖fderiv ℝ f x‖ₑ) +
      eHolderNorm α (s.domRestrict (fderiv ℝ f)) := by
  unfold holderENormOn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, enorm_iteratedFDeriv_zero']
  have h1 : (⨆ x ∈ s, ‖iteratedFDeriv ℝ 1 f x‖ₑ) = ⨆ x ∈ s, ‖fderiv ℝ f x‖ₑ := by
    refine iSup_congr fun x => iSup_congr fun hx => ?_
    rw [iteratedFDeriv_one_eq', ← ofReal_norm, ← ofReal_norm, LinearIsometryEquiv.norm_map]
  have h2 : eHolderNorm α (s.domRestrict (iteratedFDeriv ℝ 1 f)) =
      eHolderNorm α (s.domRestrict (fderiv ℝ f)) := by
    refine eHolderNorm_congr_edist α fun x y => ?_
    simp only [Set.domRestrict, iteratedFDeriv_one_eq']
    exact (continuousMultilinearCurryFin1 ℝ E7 F).symm.isometry.edist_eq _ _
  rw [h1, h2]

/-- **Lemma (product, `k = 0`; (N2)).** For a continuous bilinear `B`, on any set,
`‖B(f,g)‖_{C^{0,α}} ≤ ‖B‖ ‖f‖_{C^{0,α}} ‖g‖_{C^{0,α}}`.
Proof: `sup ‖B(f,g)‖ ≤ ‖B‖ sup‖f‖ sup‖g‖` (`ContinuousLinearMap.le_opNorm₂`) and
`B(f,g)(x) - B(f,g)(y) = B(f x - f y, g x) + B(f y, g x - g y)`, so
`[B(f,g)]_α ≤ ‖B‖([f]_α sup‖g‖ + sup‖f‖ [g]_α)`; the product `(sup f + [f])(sup g + [g])`
dominates the sum. -/
theorem holderENormOn_zero_bilinear (α : ℝ≥0) (s : Set E7) (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (f : E7 → F₁) (g : E7 → F₂) :
    holderENormOn 0 α s (fun x => B (f x) (g x)) ≤
      ‖B‖ₑ * holderENormOn 0 α s f * holderENormOn 0 α s g := by
  rw [holderENormOn_zero_eq, holderENormOn_zero_eq, holderENormOn_zero_eq]
  generalize hA : (⨆ x ∈ s, ‖f x‖ₑ) = A
  generalize hB' : (⨆ x ∈ s, ‖g x‖ₑ) = Bg
  generalize hH : eHolderNorm α (s.domRestrict f) = Hf
  generalize hH' : eHolderNorm α (s.domRestrict g) = Hg
  have h1 := sup_enorm_bil_le B le_rfl s f g
  have h2 := holder_bil_le α B le_rfl s f g
  rw [hA, hB'] at h1
  rw [hA, hB', hH, hH'] at h2
  calc _ ≤ ‖B‖ₑ * (A * Bg) + ‖B‖ₑ * (Hf * Bg + A * Hg) := add_le_add (by rw [← mul_assoc]; exact h1) h2
    _ ≤ ‖B‖ₑ * ((A + Hf) * (Bg + Hg)) := by
        rw [← mul_add]; gcongr
        calc A * Bg + (Hf * Bg + A * Hg) ≤ A * Bg + (Hf * Bg + A * Hg) + Hf * Hg := le_self_add
          _ = _ := by ring
    _ = _ := by ring

/-- Coefficient bookkeeping for the `C^{1,α}` product estimate. -/
theorem four_alg (a0 a1 a2 b0 b1 b2 : ℝ≥0∞) :
    a0 * b0 + (a0 * b1 + a1 * b0) + ((2 * a1) * b1 + a0 * b2 + (a2 * b0 + a1 * (2 * b1))) ≤
      4 * (a0 + a1 + a2) * (b0 + b1 + b2) := by
  calc _ ≤ a0 * b0 + (a0 * b1 + a1 * b0) + ((2 * a1) * b1 + a0 * b2 + (a2 * b0 + a1 * (2 * b1)))
        + (3 * a0 * b0 + 3 * a0 * b1 + 3 * a0 * b2 + 3 * a1 * b0 + 4 * a1 * b2 + 3 * a2 * b0
          + 4 * a2 * b1 + 4 * a2 * b2) := le_self_add
    _ = _ := by ring

/-- **Lemma (product, `k = 1`, on a ball of radius `≤ 1`).**
`‖B(f,g)‖_{C^{1,α}} ≤ 4 ‖B‖ ‖f‖_{C^{1,α}} ‖g‖_{C^{1,α}}` for `C¹` maps on the ball, `α ≤ 1`.
Proof: `D(B(f,g)) = B(Df, g) + B(f, Dg)` (`ContinuousLinearMap.fderiv_of_bilinear`-type lemma,
`IsBoundedBilinearMap.fderiv`); estimate the Hölder seminorm as in the `k = 0` case, using
`eHolderNorm_le_two_mul_sup_fderiv` for `[f]_α, [g]_α`; the coefficients of the monomials in
`(sup f, sup Df, [Df]) × (sup g, sup Dg, [Dg])` are all `≤ 4`. The norms of `iteratedFDeriv ℝ 1`
and of `fderiv` agree (`norm_iteratedFDeriv_one`, and `continuousMultilinearCurryFin1` is an
isometry, which also transports the Hölder seminorm). -/
theorem holderENormOn_one_bilinear {α : ℝ≥0} (hα : α ≤ 1) {c : E7} {r : ℝ} (hr : r ≤ 1)
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f : E7 → F₁} {g : E7 → F₂}
    (hf : ContDiffOn ℝ 1 f (ball c r)) (hg : ContDiffOn ℝ 1 g (ball c r)) :
    holderENormOn 1 α (ball c r) (fun x => B (f x) (g x)) ≤
      4 * ‖B‖ₑ * holderENormOn 1 α (ball c r) f * holderENormOn 1 α (ball c r) g := by
  have hfd : ∀ x ∈ ball c r, DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have hgd : ∀ x ∈ ball c r, DifferentiableAt ℝ g x := fun x hx =>
    (hg.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have hfH := eHolderNorm_le_two_mul_sup_fderiv hα hr
    (hf.differentiableOn one_ne_zero)
  have hgH := eHolderNorm_le_two_mul_sup_fderiv hα hr
    (hg.differentiableOn one_ne_zero)
  have heq : ∀ x ∈ ball c r, fderiv ℝ (fun x => B (f x) (g x)) x =
      B.precompR E7 (f x) (fderiv ℝ g x) + B.precompL E7 (fderiv ℝ f x) (g x) :=
    fun x hx => B.fderiv_of_bilinear (hfd x hx) (hgd x hx)
  set s := ball c r with hs
  rw [holderENormOn_one_eq, holderENormOn_one_eq, holderENormOn_one_eq]
  have hS0 := sup_enorm_bil_le B le_rfl s f g
  have hQsup := sup_enorm_bil_le (B.precompR E7) (m := ‖B‖ₑ)
    (by rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.norm_precompR_le _ B)) s f (fderiv ℝ g)
  have hPsup := sup_enorm_bil_le (B.precompL E7) (m := ‖B‖ₑ)
    (by rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.norm_precompL_le _ B)) s (fderiv ℝ f) g
  have hQH := holder_bil_le α (B.precompR E7) (m := ‖B‖ₑ)
    (by rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.norm_precompR_le _ B)) s f (fderiv ℝ g)
  have hPH := holder_bil_le α (B.precompL E7) (m := ‖B‖ₑ)
    (by rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.norm_precompL_le _ B)) s (fderiv ℝ f) g
  have hS1 : (⨆ x ∈ s, ‖fderiv ℝ (fun x => B (f x) (g x)) x‖ₑ) ≤
      (⨆ x ∈ s, ‖B.precompR E7 (f x) (fderiv ℝ g x)‖ₑ) +
        ⨆ x ∈ s, ‖B.precompL E7 (fderiv ℝ f x) (g x)‖ₑ := by
    refine iSup₂_le fun x hx => ?_
    rw [heq x hx]
    calc _ ≤ ‖B.precompR E7 (f x) (fderiv ℝ g x)‖ₑ + ‖B.precompL E7 (fderiv ℝ f x) (g x)‖ₑ :=
          eNorm_add_le _ _
      _ ≤ _ := add_le_add ?_ ?_
    · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖B.precompR E7 (f x) (fderiv ℝ g x)‖ₑ) x hx
    · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖B.precompL E7 (fderiv ℝ f x) (g x)‖ₑ) x hx
  have hH : eHolderNorm α (s.domRestrict (fderiv ℝ fun x => B (f x) (g x))) ≤
      eHolderNorm α (s.domRestrict fun x => B.precompR E7 (f x) (fderiv ℝ g x)) +
        eHolderNorm α (s.domRestrict fun x => B.precompL E7 (fderiv ℝ f x) (g x)) := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    rw [heq x hx, heq y hy]
    refine (edist_add_add_le _ _ _ _).trans ?_
    rw [add_mul]
    exact add_le_add
      (edist_le_holder_domRestrict (α := α) (s := s)
        (fun x => B.precompR E7 (f x) (fderiv ℝ g x)) hx hy)
      (edist_le_holder_domRestrict (α := α) (s := s)
        (fun x => B.precompL E7 (fderiv ℝ f x) (g x)) hx hy)
  generalize (⨆ x ∈ s, ‖f x‖ₑ) = A0 at *
  generalize (⨆ x ∈ s, ‖fderiv ℝ f x‖ₑ) = A1 at *
  generalize eHolderNorm α (s.domRestrict (fderiv ℝ f)) = A2 at *
  generalize (⨆ x ∈ s, ‖g x‖ₑ) = B0 at *
  generalize (⨆ x ∈ s, ‖fderiv ℝ g x‖ₑ) = B1 at *
  generalize eHolderNorm α (s.domRestrict (fderiv ℝ g)) = B2 at *
  generalize eHolderNorm α (s.domRestrict f) = Hf at *
  generalize eHolderNorm α (s.domRestrict g) = Hg at *
  generalize ‖B‖ₑ = b at *
  calc _ ≤ b * A0 * B0 + (b * A0 * B1 + b * A1 * B0) +
        (b * (Hf * B1 + A0 * B2) + b * (A2 * B0 + A1 * Hg)) := by
        refine add_le_add (add_le_add hS0 (hS1.trans (add_le_add hQsup hPsup))) (hH.trans
          (add_le_add hQH hPH))
    _ = b * (A0 * B0 + (A0 * B1 + A1 * B0) + (Hf * B1 + A0 * B2 + (A2 * B0 + A1 * Hg))) := by ring
    _ ≤ b * (A0 * B0 + (A0 * B1 + A1 * B0) + ((2 * A1) * B1 + A0 * B2 + (A2 * B0 + A1 * (2 * B1)))) := by
        gcongr
    _ ≤ b * (4 * (A0 + A1 + A2) * (B0 + B1 + B2)) := by
        gcongr; exact four_alg _ _ _ _ _ _
    _ = _ := by ring

omit [NormedSpace ℝ F] in
/-- `‖v‖ ≤ C` gives `‖v‖ₑ ≤ C.toNNReal`. -/
theorem enorm_le_toNNReal {v : F} {C : ℝ} (h : ‖v‖ ≤ C) : ‖v‖ₑ ≤ (C.toNNReal : ℝ≥0∞) := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

/-- **Lemma (composition / Nemytskii, `k = 1`).** Let `G : F₁ → F₂` be `C²` on an
open set containing `closedBall 0 R` (`F₁` finite-dimensional). There is `C` such that for every
ball of radius `≤ 1` and every `C¹` map `f` on it with values in `closedBall 0 R`:
`‖G ∘ f‖_{C^{1,α}} ≤ C (1 + ‖f‖_{C^{1,α}})²` (`α ≤ 1`).
Proof: `D(G∘f) = DG(f) ∘ Df`; `sup ‖G‖`, `sup ‖DG‖`, `Lip(DG)` on the compact convex
`closedBall 0 R` are finite (`IsCompact.exists_bound_of_continuousOn`,
`ContDiffOn.exists_lipschitzOnWith`); `[DG(f)]_α ≤ Lip(DG) [f]_α ≤ 2 Lip(DG) sup‖Df‖`
(`eHolderNorm_le_two_mul_sup_fderiv`); combine with the `k = 0` product estimate. -/
theorem holderENormOn_one_comp [FiniteDimensional ℝ F₁] {α : ℝ≥0} (hα : α ≤ 1) {G : F₁ → F₂}
    {R : ℝ} {U : Set F₁} (hU : IsOpen U) (hRU : closedBall 0 R ⊆ U) (hG : ContDiffOn ℝ 2 G U) :
    ∃ C : ℝ≥0, ∀ (c : E7) (r : ℝ) (f : E7 → F₁), r ≤ 1 → ContDiffOn ℝ 1 f (ball c r) →
      (∀ x ∈ ball c r, ‖f x‖ ≤ R) →
      holderENormOn 1 α (ball c r) (G ∘ f) ≤ C * (1 + holderENormOn 1 α (ball c r) f) ^ 2 := by
  have : ProperSpace F₁ := FiniteDimensional.proper_real F₁
  have hK : IsCompact (closedBall (0 : F₁) R) := isCompact_closedBall 0 R
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn (hG.continuousOn.mono hRU)
  have hDG : ContDiffOn ℝ 1 (fderiv ℝ G) U := hG.fderiv_of_isOpen hU (by norm_num)
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn (hDG.continuousOn.mono hRU)
  obtain ⟨L, hL⟩ := (hDG.mono hRU).exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 R) hK
  refine ⟨M0.toNNReal + 2 * M1.toNNReal + 2 * L, ?_⟩
  intro c r f hr hf hbd
  have hfd : ∀ x ∈ ball c r, DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have hfH := eHolderNorm_le_two_mul_sup_fderiv hα hr (hf.differentiableOn one_ne_zero)
  have hmemK : ∀ x ∈ ball c r, f x ∈ closedBall (0 : F₁) R := fun x hx => by
    simpa using hbd x hx
  have hGd : ∀ x ∈ ball c r, DifferentiableAt ℝ G (f x) := fun x hx =>
    (hG.differentiableOn (by norm_num) _ (hRU (hmemK x hx))).differentiableAt
      (hU.mem_nhds (hRU (hmemK x hx)))
  have hcomp : ∀ x ∈ ball c r, fderiv ℝ (G ∘ f) x = (fderiv ℝ G (f x)).comp (fderiv ℝ f x) :=
    fun x hx => fderiv_comp x (hGd x hx) (hfd x hx)
  set s := ball c r with hs
  rw [holderENormOn_one_eq, holderENormOn_one_eq]
  have hS0 : (⨆ x ∈ s, ‖(G ∘ f) x‖ₑ) ≤ (M0.toNNReal : ℝ≥0∞) :=
    iSup₂_le fun x hx => enorm_le_toNNReal (hM0 _ (hmemK x hx))
  have hS1 : (⨆ x ∈ s, ‖fderiv ℝ (G ∘ f) x‖ₑ) ≤
      (M1.toNNReal : ℝ≥0∞) * ⨆ x ∈ s, ‖fderiv ℝ f x‖ₑ := by
    refine iSup₂_le fun x hx => ?_
    rw [hcomp x hx]
    refine (ContinuousLinearMap.opENorm_comp_le _ _).trans (mul_le_mul' ?_ ?_)
    · exact enorm_le_toNNReal (hM1 _ (hmemK x hx))
    · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖fderiv ℝ f x‖ₑ) x hx
  have hH : eHolderNorm α (s.domRestrict (fderiv ℝ (G ∘ f))) ≤
      (L : ℝ≥0∞) * (2 * ⨆ x ∈ s, ‖fderiv ℝ f x‖ₑ) * (⨆ x ∈ s, ‖fderiv ℝ f x‖ₑ) +
        (M1.toNNReal : ℝ≥0∞) * eHolderNorm α (s.domRestrict (fderiv ℝ f)) := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    rw [hcomp x hx, hcomp y hy, eDist_eq_eNorm_sub]
    have hdecomp : (fderiv ℝ G (f x)).comp (fderiv ℝ f x) - (fderiv ℝ G (f y)).comp (fderiv ℝ f y)
        = (fderiv ℝ G (f x) - fderiv ℝ G (f y)).comp (fderiv ℝ f x) +
          (fderiv ℝ G (f y)).comp (fderiv ℝ f x - fderiv ℝ f y) := by
      ext v; simp
    rw [hdecomp]
    have e1 : ‖fderiv ℝ G (f x) - fderiv ℝ G (f y)‖ₑ ≤
        (L : ℝ≥0∞) * ((2 * ⨆ x ∈ s, ‖fderiv ℝ f x‖ₑ) * edist x y ^ (α : ℝ)) := by
      rw [← eDist_eq_eNorm_sub]
      refine (hL (hmemK x hx) (hmemK y hy)).trans ?_
      refine mul_le_mul' le_rfl ?_
      calc edist (f x) (f y) ≤ eHolderNorm α (s.domRestrict f) * edist x y ^ (α : ℝ) :=
            edist_le_holder_domRestrict (α := α) (s := s) f hx hy
        _ ≤ _ := by gcongr
    have e2 : ‖fderiv ℝ f x - fderiv ℝ f y‖ₑ ≤
        eHolderNorm α (s.domRestrict (fderiv ℝ f)) * edist x y ^ (α : ℝ) := by
      rw [← eDist_eq_eNorm_sub]
      exact edist_le_holder_domRestrict (α := α) (s := s) (fderiv ℝ f) hx hy
    have e3 : ‖fderiv ℝ f x‖ₑ ≤ ⨆ x ∈ s, ‖fderiv ℝ f x‖ₑ :=
      le_iSup₂ (f := fun x (_ : x ∈ s) => ‖fderiv ℝ f x‖ₑ) x hx
    have e4 : ‖fderiv ℝ G (f y)‖ₑ ≤ (M1.toNNReal : ℝ≥0∞) := enorm_le_toNNReal (hM1 _ (hmemK y hy))
    calc _ ≤ ‖(fderiv ℝ G (f x) - fderiv ℝ G (f y)).comp (fderiv ℝ f x)‖ₑ +
          ‖(fderiv ℝ G (f y)).comp (fderiv ℝ f x - fderiv ℝ f y)‖ₑ := eNorm_add_le _ _
      _ ≤ ‖fderiv ℝ G (f x) - fderiv ℝ G (f y)‖ₑ * ‖fderiv ℝ f x‖ₑ +
          ‖fderiv ℝ G (f y)‖ₑ * ‖fderiv ℝ f x - fderiv ℝ f y‖ₑ :=
        add_le_add (ContinuousLinearMap.opENorm_comp_le _ _)
          (ContinuousLinearMap.opENorm_comp_le _ _)
      _ ≤ (L : ℝ≥0∞) * ((2 * ⨆ x ∈ s, ‖fderiv ℝ f x‖ₑ) * edist x y ^ (α : ℝ)) *
            (⨆ x ∈ s, ‖fderiv ℝ f x‖ₑ) +
          (M1.toNNReal : ℝ≥0∞) * (eHolderNorm α (s.domRestrict (fderiv ℝ f)) *
            edist x y ^ (α : ℝ)) := add_le_add (mul_le_mul' e1 e3) (mul_le_mul' e4 e2)
      _ = _ := by ring
  generalize (⨆ x ∈ s, ‖f x‖ₑ) = A0 at *
  generalize (⨆ x ∈ s, ‖fderiv ℝ f x‖ₑ) = A1 at *
  generalize eHolderNorm α (s.domRestrict (fderiv ℝ f)) = A2 at *
  set m0 : ℝ≥0∞ := (M0.toNNReal : ℝ≥0∞) with hm0
  set m1 : ℝ≥0∞ := (M1.toNNReal : ℝ≥0∞) with hm1
  have h1 : (1 : ℝ≥0∞) ≤ 1 + (A0 + A1 + A2) := le_self_add
  have hP : ∀ t : ℝ≥0∞, t ≤ A0 + A1 + A2 → t ≤ (1 + (A0 + A1 + A2)) ^ 2 := fun t ht =>
    calc t ≤ 1 + (A0 + A1 + A2) := ht.trans le_add_self
      _ ≤ (1 + (A0 + A1 + A2)) ^ 2 := by
        calc _ = (1 + (A0 + A1 + A2)) * 1 := by ring
          _ ≤ (1 + (A0 + A1 + A2)) * (1 + (A0 + A1 + A2)) := by gcongr
          _ = _ := by ring
  have hA1 : A1 ≤ (1 + (A0 + A1 + A2)) ^ 2 := hP _ (by
    calc A1 ≤ A0 + A1 := le_add_self
      _ ≤ _ := le_self_add)
  have hA2 : A2 ≤ (1 + (A0 + A1 + A2)) ^ 2 := hP _ le_add_self
  have hA1' : A1 ≤ 1 + (A0 + A1 + A2) :=
    calc A1 ≤ A0 + A1 := le_add_self
      _ ≤ _ := le_self_add
      _ ≤ _ := le_add_self
  have hA11 : A1 * A1 ≤ (1 + (A0 + A1 + A2)) ^ 2 := by
    calc A1 * A1 ≤ (1 + (A0 + A1 + A2)) * (1 + (A0 + A1 + A2)) := by
          gcongr
      _ = _ := by ring
  have hone : (1 : ℝ≥0∞) ≤ (1 + (A0 + A1 + A2)) ^ 2 := by
    calc (1 : ℝ≥0∞) = 1 ^ 2 := by simp
      _ ≤ _ := by gcongr
  generalize (1 + (A0 + A1 + A2)) ^ 2 = P at *
  calc _ ≤ m0 + m1 * A1 + ((L : ℝ≥0∞) * (2 * A1) * A1 + m1 * A2) :=
        add_le_add (add_le_add hS0 hS1) hH
    _ ≤ m0 * P + m1 * P + ((L : ℝ≥0∞) * 2 * P + m1 * P) := by
        refine add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_)
        · simpa using mul_le_mul' le_rfl hone
        · exact mul_le_mul' le_rfl hA1
        · calc (L : ℝ≥0∞) * (2 * A1) * A1 = (L : ℝ≥0∞) * 2 * (A1 * A1) := by ring
            _ ≤ _ := mul_le_mul' le_rfl hA11
        · exact mul_le_mul' le_rfl hA2
    _ = _ := by push_cast; ring

/-- The dilation `p ↦ lam • p` as a continuous linear equivalence. -/
noncomputable def dilationEquiv (lam : ℝ) (hlam : 0 < lam) : E7 ≃L[ℝ] E7 where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℝ E7 lam hlam.ne'
  continuous_toFun := continuous_const_smul lam
  continuous_invFun := continuous_const_smul _

/-- Action of the dilation. -/
theorem dilationEquiv_apply (lam : ℝ) (hlam : 0 < lam) (p : E7) :
    dilationEquiv lam hlam p = lam • p := rfl

/-- `Dʲ(f(λ·))(p) = λʲ (Dʲf)(λp)`. -/
theorem iteratedFDeriv_comp_dilation (lam : ℝ) (hlam : 0 < lam) (f : E7 → F) (j : ℕ) (p : E7) :
    iteratedFDeriv ℝ j (fun p => f (lam • p)) p = lam ^ j • iteratedFDeriv ℝ j f (lam • p) := by
  have h := (dilationEquiv lam hlam).iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (x := p) (mem_univ _) j
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  have h2 : (fun p => f (lam • p)) = f ∘ (dilationEquiv lam hlam) := rfl
  rw [h2, h]
  ext m
  simp [dilationEquiv_apply, ContinuousMultilinearMap.map_smul_univ]

/-- `λʲ ≤ max 1 λ^(k+α)` for `j ≤ k`. -/
theorem pow_le_max_rpow {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (α : ℝ≥0) {j : ℕ} (hj : j ≤ k) :
    lam ^ j ≤ max 1 (lam ^ ((k : ℝ) + α)) := by
  rcases le_or_gt lam 1 with h | h
  · exact (pow_le_one₀ hlam.le h).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    calc lam ^ j ≤ lam ^ k := pow_le_pow_right₀ h.le hj
      _ = lam ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h.le (by simp)

/-- **Lemma (scaling).** For `λ > 0`:
`‖f(λ ·)‖_{C^{k,α}(B_c)} ≤ max(1, λ^{k+α}) ‖f‖_{C^{k,α}(B_{λc})}`. No regularity needed
(composition with the linear isomorphism `p ↦ λ p` commutes with `iteratedFDeriv` everywhere:
`iteratedFDeriv_comp_right`-type lemma for `ContinuousLinearEquiv`, giving
`Dʲ(f(λ·))(p) = λʲ (Dʲf)(λp)`; Hölder seminorms scale by `λ^{k+α}`; and `λʲ ≤ max(1, λ^{k+α})`
for `j ≤ k`). Used to pass between charts at scale `ρ(x)` and unit scale (Step 1 of
the scaled local estimate). -/
theorem holderENormOn_comp_smul (k : ℕ) (α : ℝ≥0) {lam c : ℝ} (hlam : 0 < lam) (f : E7 → F) :
    holderENormOn k α (ball 0 c) (fun p => f (lam • p)) ≤
      ENNReal.ofReal (max 1 (lam ^ ((k : ℝ) + α))) * holderENormOn k α (ball 0 (lam * c)) f := by
  have hmem : ∀ p ∈ ball (0 : E7) c, lam • p ∈ ball (0 : E7) (lam * c) := by
    intro p hp
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg hlam.le]
    exact mul_lt_mul_of_pos_left hp hlam
  set M := ENNReal.ofReal (max 1 (lam ^ ((k : ℝ) + α))) with hM
  unfold holderENormOn
  rw [mul_add, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_
  · have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine iSup₂_le fun p hp => ?_
    rw [iteratedFDeriv_comp_dilation lam hlam, eNorm_smul]
    have : ‖lam ^ j‖ₑ ≤ M := by
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
      exact ENNReal.ofReal_le_ofReal (pow_le_max_rpow hlam k α hjk)
    calc _ ≤ M * ‖iteratedFDeriv ℝ j f (lam • p)‖ₑ := by gcongr
      _ ≤ _ := mul_le_mul' le_rfl (le_biSup (fun q => ‖iteratedFDeriv ℝ j f q‖ₑ) (hmem p hp))
  · refine holder_domRestrict_le fun p hp q hq => ?_
    rw [iteratedFDeriv_comp_dilation lam hlam, iteratedFDeriv_comp_dilation lam hlam,
      eDist_eq_eNorm_sub, ← smul_sub, eNorm_smul, ← eDist_eq_eNorm_sub]
    have h1 := edist_le_holder_domRestrict (α := α) (s := ball 0 (lam * c))
      (iteratedFDeriv ℝ k f) (hmem p hp) (hmem q hq)
    have h2 : edist (lam • p) (lam • q) = ENNReal.ofReal lam * edist p q := by
      rw [edist_smul₀, ENNReal.smul_def, smul_eq_mul]
      congr 1
      show ‖lam‖ₑ = _
      rw [← ofReal_norm, Real.norm_of_nonneg hlam.le]
    rw [h2, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hlam.le (by positivity)] at h1
    have h3 : ‖lam ^ k‖ₑ * ENNReal.ofReal (lam ^ (α : ℝ)) ≤ M := by
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_add hlam]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    calc _ ≤ ‖lam ^ k‖ₑ * (eHolderNorm α ((ball 0 (lam * c)).domRestrict (iteratedFDeriv ℝ k f)) *
          (ENNReal.ofReal (lam ^ (α : ℝ)) * edist p q ^ (α : ℝ))) := by gcongr
      _ = (‖lam ^ k‖ₑ * ENNReal.ofReal (lam ^ (α : ℝ))) *
          eHolderNorm α ((ball 0 (lam * c)).domRestrict (iteratedFDeriv ℝ k f)) *
            edist p q ^ (α : ℝ) := by ring
      _ ≤ _ := by gcongr

end Existence
end EinsteinSmallDiameter
