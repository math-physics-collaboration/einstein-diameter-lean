import EinsteinSmallDiameter.Approx.AtlasBulkJet3Aux5
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2b_Tarr

/-!
# JC2b, atoms M and L, piece 1: the order-5 calculus (`Good5`, product, `Ipr`, `aInt`)

Order-5 versions of `Jet3.GoodAt3` (and its algebra), of `Jet3.Ipr_iter_bound3` (here an induction on the order,
one coordinate step `Jet3.iter_succ_coord` per order) and of `Jet3.aInt_iter_bound3`.
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux2b.Blk
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CE Assembly.Potentials
open EinsteinSmallDiameter.Approx.BulkTorsion

/-- Leibniz for orders `≤ 5`, sharp constant `2^5 = 32`. -/
theorem prod5 (f g : E3a → ℝ) (U : Set E3a) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (x : E3a) (hx : x ∈ U) (s Bf Bg : ℝ) (hs : 0 < s) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (n : ℕ) (hn : n ≤ 5) (hfb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ Bf * s⁻¹ ^ i)
    (hgb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ Bg * s⁻¹ ^ i) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ 32 * Bf * Bg * s⁻¹ ^ n := by
  have key := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) hf hg hU.uniqueDiffOn (x := x) hx
    (n := n) (N := ∞) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen _ hU hx] at key
  simp only [iteratedFDerivWithin_of_isOpen _ hU hx] at key
  have e : (fun y => f y * g y) = f * g := rfl
  rw [e]
  refine key.trans ?_
  have hsp : 0 ≤ s⁻¹ := inv_nonneg.2 hs.le
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ ≤
        (n.choose i : ℝ) * (Bf * Bg * s⁻¹ ^ n) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := hfb i (by omega)
    have h2 := hgb (n - i) (by omega)
    have e2 : s⁻¹ ^ i * s⁻¹ ^ (n - i) = s⁻¹ ^ n := by rw [← pow_add, show i + (n - i) = n by omega]
    calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖
        ≤ (n.choose i : ℝ) * (Bf * s⁻¹ ^ i) * (Bg * s⁻¹ ^ (n - i)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (norm_nonneg _) (by positivity)
      _ = (n.choose i : ℝ) * (Bf * Bg * (s⁻¹ ^ i * s⁻¹ ^ (n - i))) := by ring
      _ = _ := by rw [e2]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, show (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n by
    exact_mod_cast Nat.sum_range_choose n]
  have h8 : (2 : ℝ) ^ n ≤ 32 := by
    calc (2 : ℝ) ^ n ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) hn
      _ = 32 := by norm_num
  have : 0 ≤ Bf * Bg * s⁻¹ ^ n := by positivity
  nlinarith

/-- Smooth near `X` with `σ`-weighted derivative bounds up to order `5`. -/
def Good5 (G : E3a → ℝ) (X : E3a) (B σ : ℝ) : Prop :=
  (∃ U : Set E3a, IsOpen U ∧ X ∈ U ∧ ContDiffOn ℝ ∞ G U) ∧
    ∀ j ≤ 5, ‖iteratedFDeriv ℝ j G X‖ ≤ B * σ⁻¹ ^ j

namespace Good5

variable {f g : E3a → ℝ} {X : E3a} {B B' σ : ℝ}

theorem contDiffAt (h : Good5 f X B σ) : ContDiffAt ℝ ∞ f X := by
  obtain ⟨⟨U, hU, hXU, hf⟩, -⟩ := h
  exact (hf X hXU).contDiffAt (hU.mem_nhds hXU)

theorem nonneg (h : Good5 f X B σ) : 0 ≤ B := by
  have := h.2 0 (by norm_num)
  simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one] at this
  exact (norm_nonneg _).trans this

theorem mono (h : Good5 f X B σ) (hB : B ≤ B') (hσ : 0 < σ) : Good5 f X B' σ := by
  refine ⟨h.1, fun j hj => (h.2 j hj).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hB (pow_nonneg (inv_nonneg.2 hσ.le) _)

theorem add (hf : Good5 f X B σ) (hg : Good5 g X B' σ) : Good5 (fun X => f X + g X) X (B + B') σ := by
  obtain ⟨⟨U, hU, hXU, hfU⟩, hfb⟩ := hf
  obtain ⟨⟨V, hV, hXV, hgV⟩, hgb⟩ := hg
  refine ⟨⟨U ∩ V, hU.inter hV, ⟨hXU, hXV⟩, (hfU.mono Set.inter_subset_left).add (hgV.mono Set.inter_subset_right)⟩,
    fun j hj => ?_⟩
  have hf' : ContDiffAt ℝ j f X := ((hfU X hXU).contDiffAt (hU.mem_nhds hXU)).of_le (by exact_mod_cast le_top)
  have hg' : ContDiffAt ℝ j g X := ((hgV X hXV).contDiffAt (hV.mem_nhds hXV)).of_le (by exact_mod_cast le_top)
  have e : (fun X => f X + g X) = f + g := rfl
  rw [e, iteratedFDeriv_add_apply hf' hg']
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add (hfb j hj) (hgb j hj)

theorem const_mul (c : ℝ) (hf : Good5 f X B σ) : Good5 (fun X => c * f X) X (|c| * B) σ := by
  obtain ⟨⟨U, hU, hXU, hfU⟩, hfb⟩ := hf
  refine ⟨⟨U, hU, hXU, contDiffOn_const.mul hfU⟩, fun j hj => ?_⟩
  have hf' : ContDiffAt ℝ j f X := ((hfU X hXU).contDiffAt (hU.mem_nhds hXU)).of_le (by exact_mod_cast le_top)
  have e : (fun X => c * f X) = c • f := by funext X; simp
  rw [e, iteratedFDeriv_const_smul_apply hf', norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hfb j hj) (abs_nonneg c)

theorem mul (hσ : 0 < σ) (hf : Good5 f X B σ) (hg : Good5 g X B' σ) :
    Good5 (fun X => f X * g X) X (32 * B * B') σ := by
  have hB := hf.nonneg
  have hB' := hg.nonneg
  obtain ⟨⟨U, hU, hXU, hfU⟩, hfb⟩ := hf
  obtain ⟨⟨V, hV, hXV, hgV⟩, hgb⟩ := hg
  have hfU' : ContDiffOn ℝ ∞ f (U ∩ V) := hfU.mono Set.inter_subset_left
  have hgV' : ContDiffOn ℝ ∞ g (U ∩ V) := hgV.mono Set.inter_subset_right
  refine ⟨⟨U ∩ V, hU.inter hV, ⟨hXU, hXV⟩, hfU'.mul hgV'⟩, fun j hj => ?_⟩
  exact prod5 f g (U ∩ V) (hU.inter hV) hfU' hgV' X ⟨hXU, hXV⟩ σ B B' hσ hB hB' j hj
    (fun i hi => hfb i (by omega)) (fun i hi => hgb i (by omega))

theorem coord (q : Fin 3) (hσ : 0 < σ) (h : |X q| ≤ σ) : Good5 (fun X : E3a => X q) X σ σ := by
  have hL : (fun X : E3a => X q) = fun X => (EuclideanSpace.proj q : E3a →L[ℝ] ℝ) X + 0 := by
    funext X; simp
  have hn : ‖(EuclideanSpace.proj q : E3a →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun X => ?_)
    simpa using PiLp.norm_apply_le X q
  refine ⟨⟨Set.univ, isOpen_univ, Set.mem_univ _, (contDiff_coord3 q).contDiffOn⟩, fun j hj => ?_⟩
  have hσi : 0 < σ⁻¹ := inv_pos.2 hσ
  rw [hL]
  obtain ⟨h1, h2⟩ := aff_iter (EuclideanSpace.proj q : E3a →L[ℝ] ℝ) 0 X
  rcases j with _ | _ | k
  · simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    simpa using h
  · calc ‖iteratedFDeriv ℝ 1 (fun y => (EuclideanSpace.proj q : E3a →L[ℝ] ℝ) y + 0) X‖ ≤ 1 := h1.trans hn
      _ = σ * σ⁻¹ ^ 1 := by field_simp
  · rw [h2 k]; simp only [norm_zero]; positivity

theorem neg (hf : Good5 f X B σ) : Good5 (fun X => -f X) X B σ := by
  have := hf.const_mul (-1)
  simpa using this

theorem sub (hf : Good5 f X B σ) (hg : Good5 g X B' σ) : Good5 (fun X => f X - g X) X (B + |(-1 : ℝ)| * B') σ := by
  have := hf.add (hg.const_mul (-1))
  simpa [sub_eq_add_neg] using this

theorem fderiv_apply {U : Set E3a} (hU : IsOpen U) (hXU : X ∈ U) (hf : ContDiffOn ℝ ∞ f U) (v : E3a)
    (hv : ‖v‖ ≤ 1) (hσ : 0 < σ)
    (hb : ∀ j ≤ 5, ‖iteratedFDeriv ℝ (j + 1) f X‖ ≤ B * σ⁻¹ ^ (j + 1)) :
    Good5 (fun X => fderiv ℝ f X v) X (B * σ⁻¹) σ := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  refine ⟨⟨U, hU, hXU, hfd.clm_apply contDiffOn_const⟩, fun j hj => ?_⟩
  have hfdX : ContDiffAt ℝ ∞ (fderiv ℝ f) X := (hfd X hXU).contDiffAt (hU.mem_nhds hXU)
  have h1 := norm_iteratedFDeriv_clm_apply_const (c := v) hfdX (n := j) (N := ∞) (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at h1
  refine h1.trans ?_
  have h2 := hb j hj
  have hσi : 0 < σ⁻¹ := inv_pos.2 hσ
  calc ‖v‖ * ‖iteratedFDeriv ℝ (j + 1) f X‖ ≤ 1 * (B * σ⁻¹ ^ (j + 1)) :=
        mul_le_mul hv h2 (norm_nonneg _) zero_le_one
    _ = B * σ⁻¹ * σ⁻¹ ^ j := by rw [pow_succ]; ring

end Good5

/-- Order `n+1` bound of the primitive of a periodic mean-zero function, by induction on `n` (one coordinate step each). -/
theorem Ipr_iter_boundN : ∀ (n : ℕ) {g : E3a → ℝ} {T : ℝ}, PerZ g T → 0 < T → ∀ {Y : E3a},
    Y 0 ^ 2 + Y 1 ^ 2 ≠ 0 → ∀ B : ℕ → ℝ,
    (∀ k ≤ n + 1, ∀ t, ‖iteratedFDeriv ℝ k g (mk3 (Y 0) (Y 1) t)‖ ≤ B k) →
    ‖iteratedFDeriv ℝ (n + 1) (Ipr g) Y‖ ≤ 3 ^ (n + 1) * (B n + T * B (n + 1)) := by
  intro n
  induction n with
  | zero =>
    intro g T hg hT Y hY B hb
    have hB : ∀ k ≤ 1, 0 ≤ B k := fun k hk => (norm_nonneg _).trans (hb k hk 0)
    have hcd : ContDiffAt ℝ ∞ (Ipr g) Y := (contDiffOn_Ipr hg).contDiffAt (isOpen_axisFree.mem_nhds hY)
    have hT0 := mul_nonneg hT.le (hB 1 le_rfl)
    have := Jet3.iter_succ_coord (Ipr g) Y hcd 0 (B 0 + T * B 1) (fun a => ?_)
    · calc _ ≤ 3 * (B 0 + T * B 1) := by simpa using this
        _ = _ := by simp
    by_cases ha : a = 2
    · subst ha
      have hev : (fun Z => fderiv ℝ (Ipr g) Z (ev3 2)) =ᶠ[nhds Y] g := by
        filter_upwards [isOpen_axisFree.mem_nhds hY] with Z hZ
        exact fderiv_Ipr_z hg hZ
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev 0).self_of_nhds]
      have h1 := hb 0 (by omega) (Y 2)
      rw [mk3_self] at h1
      linarith
    · have hev : (fun Z => fderiv ℝ (Ipr g) Z (ev3 a)) =ᶠ[nhds Y] Ipr (fun Z => fderiv ℝ g Z (ev3 a)) := by
        filter_upwards [isOpen_axisFree.mem_nhds hY] with Z hZ
        exact fderiv_Ipr_xy hg hZ a ha
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev 0).self_of_nhds]
      have hdg := hg.deriv a
      have := Ipr_abs_le hdg hT hY (B 1) (fun t => by
        have h1 := iter_fderiv_apply_le g ((contDiffAt_of_PerZ hg (axisFree_mk3 hY t)).fderiv_right (m := ∞) (by simp)) (ev3 a) 0
        rw [norm_ev3, one_mul] at h1
        have h2 := hb 1 le_rfl t
        simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1 ⊢
        exact h1.trans h2)
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      linarith [hB 0 (by omega)]
  | succ n ih =>
    intro g T hg hT Y hY B hb
    have hB : ∀ k ≤ n + 2, 0 ≤ B k := fun k hk => (norm_nonneg _).trans (hb k hk 0)
    have hcd : ContDiffAt ℝ ∞ (Ipr g) Y := (contDiffOn_Ipr hg).contDiffAt (isOpen_axisFree.mem_nhds hY)
    have hK : 0 ≤ 3 ^ (n + 1) * (B (n + 1) + T * B (n + 2)) := by
      have := hB (n + 1) (by omega); have := hB (n + 2) le_rfl; positivity
    have := Jet3.iter_succ_coord (Ipr g) Y hcd (n + 1) (3 ^ (n + 1) * (B (n + 1) + T * B (n + 2))) (fun a => ?_)
    · calc _ ≤ 3 * (3 ^ (n + 1) * (B (n + 1) + T * B (n + 2))) := this
        _ = _ := by ring
    by_cases ha : a = 2
    · subst ha
      have hev : (fun Z => fderiv ℝ (Ipr g) Z (ev3 2)) =ᶠ[nhds Y] g := by
        filter_upwards [isOpen_axisFree.mem_nhds hY] with Z hZ
        exact fderiv_Ipr_z hg hZ
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev (n + 1)).self_of_nhds]
      have h1 := hb (n + 1) (by omega) (Y 2)
      rw [mk3_self] at h1
      have h3 : (1 : ℝ) ≤ 3 ^ (n + 1) := one_le_pow₀ (by norm_num)
      have := hB (n + 1) (by omega)
      have := hB (n + 2) le_rfl
      nlinarith [mul_nonneg hT.le (hB (n + 2) le_rfl), mul_nonneg (sub_nonneg.2 h3) (hB (n + 1) (by omega)),
        mul_nonneg (sub_nonneg.2 h3) (mul_nonneg hT.le (hB (n + 2) le_rfl))]
    · have hev : (fun Z => fderiv ℝ (Ipr g) Z (ev3 a)) =ᶠ[nhds Y] Ipr (fun Z => fderiv ℝ g Z (ev3 a)) := by
        filter_upwards [isOpen_axisFree.mem_nhds hY] with Z hZ
        exact fderiv_Ipr_xy hg hZ a ha
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev (n + 1)).self_of_nhds]
      have hdg := hg.deriv a
      have hk : ∀ k t, ‖iteratedFDeriv ℝ k (fun Z => fderiv ℝ g Z (ev3 a)) (mk3 (Y 0) (Y 1) t)‖ ≤
          ‖iteratedFDeriv ℝ (k + 1) g (mk3 (Y 0) (Y 1) t)‖ := fun k t => by
        have h1 := iter_fderiv_apply_le g ((contDiffAt_of_PerZ hg (axisFree_mk3 hY t)).fderiv_right (m := ∞) (by simp)) (ev3 a) k
        rw [norm_ev3, one_mul] at h1
        exact h1
      exact ih hdg hT hY (fun k => B (k + 1)) (fun k hk' t => (hk k t).trans (hb (k + 1) (by omega) t))

end EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux2b.Blk
