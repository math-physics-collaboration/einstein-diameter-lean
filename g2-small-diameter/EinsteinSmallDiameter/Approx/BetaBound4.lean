import EinsteinSmallDiameter.Approx.ParBoundAux3

/-!
# `bt_beta_bound`, part 4: a small calculus of `σ`-weighted functions on the transverse space

`GoodAt G X B σ`: `G` is smooth on an open set containing `X` and `‖D^jG(X)‖ ≤ B σ^{-j}` for `j ≤ 2`
(`σ = L_T + ρ_X` in the applications). Closed under sums, scalar multiples, products (constant `8BfBg`), and contains
constants, coordinates and derivatives (`fderiv f · v`) of functions with bounds of one order more.
`arr_dbound_good`: a `GoodAt` function of the transverse coordinates `X_b(y)` has frame derivatives
(orders `≤ 2`) bounded by `9 B σ^{-|l|}`.
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials

/-- Smooth near `X` with `σ`-weighted derivative bounds up to order `2`. -/
def GoodAt (G : E3a → ℝ) (X : E3a) (B σ : ℝ) : Prop :=
  (∃ U : Set E3a, IsOpen U ∧ X ∈ U ∧ ContDiffOn ℝ ∞ G U) ∧
    ∀ j ≤ 2, ‖iteratedFDeriv ℝ j G X‖ ≤ B * σ⁻¹ ^ j

namespace GoodAt

variable {f g : E3a → ℝ} {X : E3a} {B B' σ : ℝ}

theorem contDiffAt (h : GoodAt f X B σ) : ContDiffAt ℝ ∞ f X := by
  obtain ⟨⟨U, hU, hXU, hf⟩, -⟩ := h
  exact (hf X hXU).contDiffAt (hU.mem_nhds hXU)

theorem nonneg (h : GoodAt f X B σ) (hσ : 0 < σ) : 0 ≤ B := by
  have := h.2 0 (by norm_num)
  simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one] at this
  exact (norm_nonneg _).trans this

theorem mono (h : GoodAt f X B σ) (hB : B ≤ B') (hσ : 0 < σ) : GoodAt f X B' σ := by
  refine ⟨h.1, fun j hj => (h.2 j hj).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hB (pow_nonneg (inv_nonneg.2 hσ.le) _)

theorem add (hf : GoodAt f X B σ) (hg : GoodAt g X B' σ) : GoodAt (fun X => f X + g X) X (B + B') σ := by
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

theorem const_mul (c : ℝ) (hf : GoodAt f X B σ) : GoodAt (fun X => c * f X) X (|c| * B) σ := by
  obtain ⟨⟨U, hU, hXU, hfU⟩, hfb⟩ := hf
  refine ⟨⟨U, hU, hXU, contDiffOn_const.mul hfU⟩, fun j hj => ?_⟩
  have hf' : ContDiffAt ℝ j f X := ((hfU X hXU).contDiffAt (hU.mem_nhds hXU)).of_le (by exact_mod_cast le_top)
  have e : (fun X => c * f X) = c • f := by funext X; simp
  rw [e, iteratedFDeriv_const_smul_apply hf', norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hfb j hj) (abs_nonneg c)

theorem mul (hσ : 0 < σ) (hf : GoodAt f X B σ) (hg : GoodAt g X B' σ) :
    GoodAt (fun X => f X * g X) X (8 * B * B') σ := by
  obtain ⟨⟨U, hU, hXU, hfU⟩, hfb⟩ := hf
  obtain ⟨⟨V, hV, hXV, hgV⟩, hgb⟩ := hg
  have hB : 0 ≤ B := by
    have := hfb 0 (by norm_num)
    simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  have hB' : 0 ≤ B' := by
    have := hgb 0 (by norm_num)
    simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  have hfU' : ContDiffOn ℝ ∞ f (U ∩ V) := hfU.mono Set.inter_subset_left
  have hgV' : ContDiffOn ℝ ∞ g (U ∩ V) := hgV.mono Set.inter_subset_right
  refine ⟨⟨U ∩ V, hU.inter hV, ⟨hXU, hXV⟩, hfU'.mul hgV'⟩, fun j hj => ?_⟩
  exact cfb_prod_bound f g (U ∩ V) (hU.inter hV) hfU' hgV' X ⟨hXU, hXV⟩ σ B B' hσ hB hB' j (by omega)
    (fun i hi => hfb i (by omega)) (fun i hi => hgb i (by omega))

theorem const (c : ℝ) (hσ : 0 < σ) : GoodAt (fun _ => c) X |c| σ := by
  refine ⟨⟨Set.univ, isOpen_univ, Set.mem_univ _, contDiffOn_const⟩, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; simp
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp only [Pi.zero_apply, norm_zero]
    have := inv_pos.2 hσ
    positivity

theorem coord (q : Fin 3) (hσ : 0 < σ) (h : |X q| ≤ σ) : GoodAt (fun X : E3a => X q) X σ σ := by
  have hL : (fun X : E3a => X q) = fun X => (EuclideanSpace.proj q : E3a →L[ℝ] ℝ) X + 0 := by
    funext X; simp
  have hn : ‖(EuclideanSpace.proj q : E3a →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun X => ?_)
    simpa using PiLp.norm_apply_le X q
  refine ⟨⟨Set.univ, isOpen_univ, Set.mem_univ _, (contDiff_coord3 q).contDiffOn⟩, fun j hj => ?_⟩
  have hσi : 0 < σ⁻¹ := inv_pos.2 hσ
  rw [hL]
  obtain ⟨h1, h2⟩ := aff_iter (EuclideanSpace.proj q : E3a →L[ℝ] ℝ) 0 X
  interval_cases j
  · simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    simpa using h
  · calc ‖iteratedFDeriv ℝ 1 (fun y => (EuclideanSpace.proj q : E3a →L[ℝ] ℝ) y + 0) X‖ ≤ 1 := h1.trans hn
      _ = σ * σ⁻¹ ^ 1 := by field_simp
  · rw [h2 0]; simp only [norm_zero]; positivity

end GoodAt

/-- Frame derivatives (orders `≤ 2`) of a function of the transverse coordinates `X_b(y)`. -/
theorem arr_dbound_good (P : Params) (a b : ℤ) (z : E6) (G : E3a → ℝ) (V : Set E3a) (hV : IsOpen V)
    (hXV : Xarr P a b (toE6.symm z) ∈ V) (hGV : ∀ c ∈ V, ContDiffAt ℝ ∞ G c) (B : ℝ) (hB : 0 ≤ B)
    (hrb : rhoAx (Xarr P a b (toE6.symm z)) ≤ 3 * P.L2 / 4)
    (hG : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j G (Xarr P a b (toE6.symm z))‖ ≤
      B * (P.LT + rhoAx (Xarr P a b (toE6.symm z)))⁻¹ ^ j)
    (l : List (Fin 6)) (hl : l.length ≤ 2) :
    |DIter P l (fun w => G (Xarr P a b (toE6.symm w))) z| ≤
      9 * B * (P.LT + rhoAx (Xarr P a b (toE6.symm z)))⁻¹ ^ l.length := by
  set X := Xarr P a b (toE6.symm z) with hX
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  set σ := P.LT + rhoAx X with hσ
  have hσ0 : 0 < σ := by positivity
  have hσL : σ ≤ P.L2 := by have := P.L2_ge; linarith
  have hmt : 0 < Scales.mt P := by unfold Scales.mt; have := P.L3_pos; positivity
  have hmtL : 2 * Scales.mt P * P.L2 = P.LT / P.L3 := by unfold Scales.mt; field_simp
  have hL3 : 4 * P.LT ≤ P.L3 := P.L3_ge
  have h2mt : 2 * Scales.mt P * P.L2 ≤ 1 := by
    rw [hmtL, div_le_one P.L3_pos]; linarith
  have h2mtσ : 2 * Scales.mt P ≤ σ⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hσ0, inv_eq_one_div, le_div_iff₀ (by positivity)]
    · nlinarith [mul_le_mul_of_nonneg_left hσL (by positivity : (0:ℝ) ≤ 2 * Scales.mt P)]
  have hmtρ : 2 * Scales.mt P * rhoAx X ≤ 1 := by
    have : rhoAx X ≤ P.L2 := by linarith [P.L2_ge]
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * Scales.mt P)]
  have hW : ∀ a, ContDiff ℝ ∞ (wArr P a) := fun a => by
    obtain ⟨L, c, hc, -⟩ := wArr_affine P a; rw [hc]; exact (L.contDiff).add contDiff_const
  have key : DIter P l (G ∘ fun w : E6 => Xarr P a b (toE6.symm w)) z = Dop (wArr P) l G X :=
    DIter_comp_intertwine P (wArr P) hW _ (contDiff_Xarr P a b) (fun i z => fderiv_Xarr_frame P a b i z) hV G hGV
      l z hXV
  have h0 : ∀ a, ‖wArr P a X‖ ≤ 1 := fun a => wArr_norm_le P a X hmtρ
  have h1 : ∀ a, ‖iteratedFDeriv ℝ 1 (wArr P a) X‖ ≤ 1 * σ⁻¹ := fun a => by
    obtain ⟨L, c, hc, hLn⟩ := wArr_affine P a
    rw [hc]
    exact ((aff_iter L c X).1.trans hLn).trans (by linarith)
  have h2 : ∀ a (k : ℕ), iteratedFDeriv ℝ (k + 2) (wArr P a) X = 0 := fun a k => by
    obtain ⟨L, c, hc, -⟩ := wArr_affine P a
    rw [hc]; exact (aff_iter L c X).2 k
  have hdop := cfb_dop_bound (wArr P) X σ 1 hσ0 zero_le_one hW h0 h1 h2 l G 0 0 B
    (hGV X hXV) hB (by omega) (fun j hj => by
      have := hG j (by omega)
      simpa using this) 0 le_rfl
  have e : (fun w => G (Xarr P a b (toE6.symm w))) = G ∘ fun w : E6 => Xarr P a b (toE6.symm w) := rfl
  rw [e, key]
  simp only [norm_iteratedFDeriv_zero, mul_one, one_pow, zero_add, add_zero] at hdop
  rw [← Real.norm_eq_abs]
  refine hdop.trans ?_
  have hm3 : (3 : ℝ) ^ l.length ≤ 9 := by
    calc (3 : ℝ) ^ l.length ≤ 3 ^ 2 := pow_le_pow_right₀ (by norm_num) hl
      _ = 9 := by norm_num
  have hp : 0 ≤ B * σ⁻¹ ^ l.length := by have := inv_pos.2 hσ0; positivity
  nlinarith [mul_le_mul_of_nonneg_right hm3 hp]

end EinsteinSmallDiameter.Approx.BulkTorsion
