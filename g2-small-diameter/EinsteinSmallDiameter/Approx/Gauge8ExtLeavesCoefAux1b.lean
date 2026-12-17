import EinsteinSmallDiameter.Approx.Gauge8ExtDefs

/-!
# Jets of functions of `X` at scale `L`: the class `JetOK L B f` and its algebra

`JetOK L B f` : `f : E³ → ℝ` is smooth on the ball `|X| < 3L/8` and `‖D^k f(X)‖ ≤ B L^{-k}` for `k ≤ 5`, `|X| ≤ 9L/32`.
Closed under sums, scalar multiples, products (constant `32 B₁B₂`), and composition with a continuous linear map.
-/

open scoped ContDiff

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX
namespace CoefAux1b
open EinsteinSmallDiameter.Approx

abbrev E3a := EuclideanSpace ℝ (Fin 3)

/-- The jet class at scale `L` with constant `B`. -/
def JetOK (L B : ℝ) (f : E3a → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Metric.ball (0 : E3a) (3 * L / 8)) ∧
  ∀ k ≤ 5, ∀ x : E3a, ‖x‖ ≤ 9 * L / 32 → ‖iteratedFDeriv ℝ k f x‖ ≤ B * L ^ (-(k : ℤ))

variable {L : ℝ}

theorem mem_ball_of_le (hL : 0 < L) {x : E3a} (hx : ‖x‖ ≤ 9 * L / 32) : x ∈ Metric.ball (0 : E3a) (3 * L / 8) := by
  rw [mem_ball_zero_iff]; linarith

theorem contDiffAt_of_JetOK (hL : 0 < L) {f : E3a → ℝ} (hf : ContDiffOn ℝ ∞ f (Metric.ball (0 : E3a) (3 * L / 8)))
    {x : E3a} (hx : ‖x‖ ≤ 9 * L / 32) (k : ℕ) : ContDiffAt ℝ k f x :=
  ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_of_le hL hx)))).of_le (by exact_mod_cast le_top)

theorem JetOK.mono {B B' : ℝ} {f : E3a → ℝ} (hL : 0 < L) (h : JetOK L B f) (hB : B ≤ B') : JetOK L B' f :=
  ⟨h.1, fun k hk x hx => (h.2 k hk x hx).trans (mul_le_mul_of_nonneg_right hB (zpow_nonneg hL.le _))⟩

theorem JetOK.add {B1 B2 : ℝ} {f g : E3a → ℝ} (hL : 0 < L) (hf : JetOK L B1 f) (hg : JetOK L B2 g) :
    JetOK L (B1 + B2) (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun k hk x hx => ?_⟩
  have h := iteratedFDeriv_add_apply (contDiffAt_of_JetOK hL hf.1 hx k) (contDiffAt_of_JetOK hL hg.1 hx k)
  show ‖iteratedFDeriv ℝ k (f + g) x‖ ≤ _
  rw [h]
  refine (norm_add_le _ _).trans ?_
  have := hf.2 k hk x hx
  have := hg.2 k hk x hx
  linarith

theorem JetOK.const_mul (c : ℝ) {B : ℝ} {f : E3a → ℝ} (hL : 0 < L) (hf : JetOK L B f) :
    JetOK L (|c| * B) (fun x => c * f x) := by
  refine ⟨contDiffOn_const.mul hf.1, fun k hk x hx => ?_⟩
  have h := iteratedFDeriv_const_smul_apply' (a := c) (contDiffAt_of_JetOK hL hf.1 hx k)
  simp only [smul_eq_mul] at h
  rw [h, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2 k hk x hx) (abs_nonneg _)

theorem JetOK.neg {B : ℝ} {f : E3a → ℝ} (hL : 0 < L) (hf : JetOK L B f) : JetOK L B (fun x => -f x) := by
  have := (hf.const_mul (-1) hL)
  simp only [abs_neg, abs_one, one_mul, neg_mul] at this
  exact this

theorem JetOK.sub {B1 B2 : ℝ} {f g : E3a → ℝ} (hL : 0 < L) (hf : JetOK L B1 f) (hg : JetOK L B2 g) :
    JetOK L (B1 + B2) (fun x => f x - g x) := by
  have := hf.add hL (hg.neg hL)
  simpa [sub_eq_add_neg] using this

theorem JetOK.const (hL : 0 < L) (c B : ℝ) (hc : |c| ≤ B) : JetOK L B (fun _ => c) := by
  refine ⟨contDiffOn_const, fun k hk x hx => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [norm_iteratedFDeriv_zero]
    simpa using hc
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simp only [Pi.zero_apply, norm_zero]
    have : 0 ≤ B := (abs_nonneg _).trans hc
    positivity

theorem JetOK.mul {B1 B2 : ℝ} {f g : E3a → ℝ} (hL : 0 < L) (hf : JetOK L B1 f) (hg : JetOK L B2 g) :
    JetOK L (32 * B1 * B2) (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun k hk x hx => ?_⟩
  have hxT := mem_ball_of_le hL hx
  have hU : UniqueDiffOn ℝ (Metric.ball (0 : E3a) (3 * L / 8)) := Metric.isOpen_ball.uniqueDiffOn
  have h := norm_iteratedFDerivWithin_mul_le (N := ∞) hf.1 hg.1 hU hxT (n := k) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen _ Metric.isOpen_ball hxT] at h
  simp only [iteratedFDerivWithin_of_isOpen _ Metric.isOpen_ball hxT] at h
  refine h.trans ?_
  have hB1 : 0 ≤ B1 := by
    have := (norm_nonneg _).trans (hf.2 0 (by norm_num) x hx)
    simpa using this
  have hB2 : 0 ≤ B2 := by
    have := (norm_nonneg _).trans (hg.2 0 (by norm_num) x hx)
    simpa using this
  have hterm : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
      ‖iteratedFDeriv ℝ (k - i) g x‖ ≤ (k.choose i : ℝ) * (B1 * B2 * L ^ (-(k : ℤ))) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := hf.2 i (hik.trans hk) x hx
    have h2 := hg.2 (k - i) ((Nat.sub_le _ _).trans hk) x hx
    have e : L ^ (-(i : ℤ)) * L ^ (-((k - i : ℕ) : ℤ)) = L ^ (-(k : ℤ)) := by
      rw [← zpow_add₀ hL.ne']
      congr 1
      rw [Nat.cast_sub hik]; ring
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖
        ≤ (k.choose i : ℝ) * (B1 * L ^ (-(i : ℤ))) * (B2 * L ^ (-((k - i : ℕ) : ℤ))) := by
          gcongr
      _ = (k.choose i : ℝ) * (B1 * B2 * (L ^ (-(i : ℤ)) * L ^ (-((k - i : ℕ) : ℤ)))) := by ring
      _ = _ := by rw [e]
  refine (Finset.sum_le_sum hterm).trans ?_
  have hs : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  rw [← Finset.sum_mul, hs]
  have h2k : (2 : ℝ) ^ k ≤ 32 := by
    calc (2 : ℝ) ^ k ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) hk
      _ = 32 := by norm_num
  have hP : 0 ≤ B1 * B2 * L ^ (-(k : ℤ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h2k hP]

theorem JetOK.congr {B : ℝ} {f g : E3a → ℝ} (hL : 0 < L)
    (hfg : ∀ x ∈ Metric.ball (0 : E3a) (3 * L / 8), f x = g x) (hf : JetOK L B f) : JetOK L B g := by
  refine ⟨hf.1.congr (fun x hx => (hfg x hx).symm), fun k hk x hx => ?_⟩
  have hev : g =ᶠ[nhds x] f := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_of_le hL hx)] with y hy using (hfg y hy).symm
  rw [(hev.iteratedFDeriv ℝ k).self_of_nhds]
  exact hf.2 k hk x hx

/-- Composition with a continuous linear map: the caller supplies the arithmetic of the chain rule. -/
theorem JetOK.comp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hL : 0 < L) (F : E → ℝ) (U : Set E)
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (M : E3a →L[ℝ] E)
    (hM : ∀ x ∈ Metric.ball (0 : E3a) (3 * L / 8), M x ∈ U) (B : ℝ)
    (hB : ∀ k ≤ 5, ∀ x : E3a, ‖x‖ ≤ 9 * L / 32 →
      ‖iteratedFDeriv ℝ k F (M x)‖ * ‖M‖ ^ k ≤ B * L ^ (-(k : ℤ))) : JetOK L B (fun x => F (M x)) := by
  refine ⟨?_, fun k hk x hx => ?_⟩
  · exact hF.comp M.contDiff.contDiffOn (fun x hx => hM x hx)
  · exact (BulkTorsion.cfb_iter_comp_right F U hU hF M x (hM x (mem_ball_of_le hL hx)) k).trans (hB k hk x hx)

end CoefAux1b
end GaugeExtX
end Approx
end EinsteinSmallDiameter
