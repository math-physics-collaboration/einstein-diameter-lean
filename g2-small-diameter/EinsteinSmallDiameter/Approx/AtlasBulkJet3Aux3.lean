import EinsteinSmallDiameter.Approx.AtlasBulkJet3Aux2
import EinsteinSmallDiameter.Approx.BetaBound12
import EinsteinSmallDiameter.Approx.ParBoundAux1

/-!
# Order-3 calculus of `σ`-weighted functions (copy of `BetaBound4/5` with `j ≤ 3`)
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.Jet3
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials
open EinsteinSmallDiameter.Approx.BulkTorsion

/-- **No logarithm for derivatives of `Aarr`**: for `1 ≤ k ≤ 4` and `X` at distance `≥ L_T/64` from the charges,
`‖D^k Aarr‖ ≤ C ε (L_T + ρ_X)^{-k}` (copy of the `k > 0` branch of `Aarr_iter_bound`, keeping the sharp form). -/
theorem Aarr_iter_nolog_j3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : Assembly.Potentials.E3),
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
    ‖iteratedFDeriv ℝ k (Aarr P) X‖ ≤ C * Scales.ε P * (P.LT + rhoAx X)⁻¹ ^ k := by
  obtain ⟨Ca, hCa0, hCa⟩ := GaugeExtX.PotAux1.cfb_array_unit6
  refine ⟨Ca, hCa0, fun P X hd k hkpos hk => ?_⟩
  have hLT := P.LT_pos
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  set κ : ℝ := 1 / P.LT with hκ
  have hκ0 : 0 < κ := by positivity
  set Y := κ • X with hY
  have hρY : rhoAx Y = κ * rhoAx X := fcC_rho_smul κ hκ0.le X
  have hdY : ∀ j : ℤ, 1 / 64 ≤ ‖Y - ((2 * j : ℝ)) • ez‖ := by
    intro j
    have e : Y - ((2 * j : ℝ)) • ez = κ • (X - ((2 * j : ℝ) * P.LT) • ez) := by
      simp only [hY, smul_sub, smul_smul]; congr 2; simp only [hκ]; field_simp
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hκ0]
    have := hd j
    calc (1 : ℝ) / 64 = κ * (P.LT / 64) := by simp only [hκ]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this hκ0.le
  obtain ⟨h0, hk'⟩ := hCa Y hdY
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  set σ := P.LT + rhoAx X with hσ
  have hσ0 : 0 < σ := by positivity
  have hnc := notCharge_of_dist P X hd
  have hopen : IsOpen chargesᶜ := Assembly.Potentials.isClosed_charges.isOpen_compl
  have hcd : ContDiffOn ℝ ∞ arrayPot chargesᶜ := Assembly.Potentials.arrayPot_props.1.of_le (by exact_mod_cast le_top)
  let M : Assembly.Potentials.E3 →L[ℝ] Assembly.Potentials.E3 := κ • ContinuousLinearMap.id ℝ _
  have hM : ‖M‖ ≤ κ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hκ0.le (fun w => ?_)
    simp [M, norm_smul, abs_of_pos hκ0]
  have hMX : M X = Y := by simp [M, hY]
  have hcomp : ContDiffAt ℝ k (arrayPot ∘ M) X := by
    have h1 : ContDiffAt ℝ ∞ arrayPot (M X) := by
      rw [hMX]; exact hcd.contDiffAt (hopen.mem_nhds hnc)
    exact (h1.comp X M.contDiff.contDiffAt).of_le (by exact_mod_cast le_top)
  have e : Aarr P = (Scales.ε P • (arrayPot ∘ M)) + fun _ => -(2 * Scales.ε P * Real.eulerMascheroniConstant) := by
    funext X'; simp [Aarr, M, hκ]; ring
  have hsm : ContDiffAt ℝ k (Scales.ε P • (arrayPot ∘ M)) X := ContDiffAt.const_smul (Scales.ε P) hcomp
  rw [e, iteratedFDeriv_add_apply hsm contDiffAt_const, iteratedFDeriv_const_smul_apply hcomp,
    iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hε]
  have h1 := cfb_iter_comp_right arrayPot chargesᶜ hopen hcd M X (by rw [hMX]; exact hnc) k
  rw [hMX] at h1
  have h2 := hk' k hkpos (by omega)
  have h3 : ‖iteratedFDeriv ℝ k (arrayPot ∘ M) X‖ ≤ Ca * (1 + rhoAx Y)⁻¹ ^ k * κ ^ k :=
    h1.trans (mul_le_mul h2 (pow_le_pow_left₀ (norm_nonneg _) hM k) (by positivity)
      (mul_nonneg hCa0 (pow_nonneg (inv_nonneg.2 (by have : 0 ≤ rhoAx Y := Real.sqrt_nonneg _; linarith)) k)))
  have hσe : κ * (1 + rhoAx Y)⁻¹ = σ⁻¹ := by
    rw [hρY, hσ]; simp only [hκ]; field_simp
  have h4 : Ca * (1 + rhoAx Y)⁻¹ ^ k * κ ^ k = Ca * σ⁻¹ ^ k := by
    rw [← hσe, mul_pow]; ring
  rw [h4] at h3
  calc Scales.ε P * ‖iteratedFDeriv ℝ k (arrayPot ∘ M) X‖ ≤ Scales.ε P * (Ca * σ⁻¹ ^ k) :=
        mul_le_mul_of_nonneg_left h3 hε
    _ = _ := by ring


/-- Smooth near `X` with `σ`-weighted derivative bounds up to order `2`. -/
def GoodAt3 (G : E3a → ℝ) (X : E3a) (B σ : ℝ) : Prop :=
  (∃ U : Set E3a, IsOpen U ∧ X ∈ U ∧ ContDiffOn ℝ ∞ G U) ∧
    ∀ j ≤ 3, ‖iteratedFDeriv ℝ j G X‖ ≤ B * σ⁻¹ ^ j

namespace GoodAt3

variable {f g : E3a → ℝ} {X : E3a} {B B' σ : ℝ}

theorem contDiffAt (h : GoodAt3 f X B σ) : ContDiffAt ℝ ∞ f X := by
  obtain ⟨⟨U, hU, hXU, hf⟩, -⟩ := h
  exact (hf X hXU).contDiffAt (hU.mem_nhds hXU)

theorem nonneg (h : GoodAt3 f X B σ) (hσ : 0 < σ) : 0 ≤ B := by
  have := h.2 0 (by norm_num)
  simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one] at this
  exact (norm_nonneg _).trans this

theorem mono (h : GoodAt3 f X B σ) (hB : B ≤ B') (hσ : 0 < σ) : GoodAt3 f X B' σ := by
  refine ⟨h.1, fun j hj => (h.2 j hj).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hB (pow_nonneg (inv_nonneg.2 hσ.le) _)

theorem add (hf : GoodAt3 f X B σ) (hg : GoodAt3 g X B' σ) : GoodAt3 (fun X => f X + g X) X (B + B') σ := by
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

theorem const_mul (c : ℝ) (hf : GoodAt3 f X B σ) : GoodAt3 (fun X => c * f X) X (|c| * B) σ := by
  obtain ⟨⟨U, hU, hXU, hfU⟩, hfb⟩ := hf
  refine ⟨⟨U, hU, hXU, contDiffOn_const.mul hfU⟩, fun j hj => ?_⟩
  have hf' : ContDiffAt ℝ j f X := ((hfU X hXU).contDiffAt (hU.mem_nhds hXU)).of_le (by exact_mod_cast le_top)
  have e : (fun X => c * f X) = c • f := by funext X; simp
  rw [e, iteratedFDeriv_const_smul_apply hf', norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hfb j hj) (abs_nonneg c)

theorem mul (hσ : 0 < σ) (hf : GoodAt3 f X B σ) (hg : GoodAt3 g X B' σ) :
    GoodAt3 (fun X => f X * g X) X (8 * B * B') σ := by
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

theorem const (c : ℝ) (hσ : 0 < σ) : GoodAt3 (fun _ => c) X |c| σ := by
  refine ⟨⟨Set.univ, isOpen_univ, Set.mem_univ _, contDiffOn_const⟩, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; simp
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp only [Pi.zero_apply, norm_zero]
    have := inv_pos.2 hσ
    positivity

theorem coord (q : Fin 3) (hσ : 0 < σ) (h : |X q| ≤ σ) : GoodAt3 (fun X : E3a => X q) X σ σ := by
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
  · rw [h2 1]; simp only [norm_zero]; positivity

end GoodAt3

/-- Frame derivatives (orders `≤ 2`) of a function of the transverse coordinates `X_b(y)`. -/
theorem arr_dbound_good3 (P : Params) (a b : ℤ) (z : E6) (G : E3a → ℝ) (V : Set E3a) (hV : IsOpen V)
    (hXV : Xarr P a b (toE6.symm z) ∈ V) (hGV : ∀ c ∈ V, ContDiffAt ℝ ∞ G c) (B : ℝ) (hB : 0 ≤ B)
    (hrb : rhoAx (Xarr P a b (toE6.symm z)) ≤ 3 * P.L2 / 4)
    (hG : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j G (Xarr P a b (toE6.symm z))‖ ≤
      B * (P.LT + rhoAx (Xarr P a b (toE6.symm z)))⁻¹ ^ j)
    (l : List (Fin 6)) (hl : l.length ≤ 3) :
    |DIter P l (fun w => G (Xarr P a b (toE6.symm w))) z| ≤
      64 * B * (P.LT + rhoAx (Xarr P a b (toE6.symm z)))⁻¹ ^ l.length := by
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
  have hdop := cfb_dop_bound_j3 (wArr P) X σ 1 hσ0 zero_le_one hW h0 h1 h2 l G 0 0 B
    (hGV X hXV) hB (by omega) (fun j hj => by
      have := hG j (by omega)
      simpa using this) 0 le_rfl
  have e : (fun w => G (Xarr P a b (toE6.symm w))) = G ∘ fun w : E6 => Xarr P a b (toE6.symm w) := rfl
  rw [e, key]
  simp only [norm_iteratedFDeriv_zero, mul_one, one_pow, zero_add, add_zero] at hdop
  rw [← Real.norm_eq_abs]
  refine hdop.trans ?_
  have hm3 : (4 : ℝ) ^ l.length ≤ 64 := by
    calc (4 : ℝ) ^ l.length ≤ 4 ^ 3 := pow_le_pow_right₀ (by norm_num) hl
      _ = 64 := by norm_num
  have hp : 0 ≤ B * σ⁻¹ ^ l.length := by have := inv_pos.2 hσ0; positivity
  nlinarith [mul_le_mul_of_nonneg_right hm3 hp]


namespace GoodAt3

variable {f g : E3a → ℝ} {X : E3a} {B B' σ : ℝ}

theorem neg (hf : GoodAt3 f X B σ) : GoodAt3 (fun X => -f X) X B σ := by
  have := hf.const_mul (-1)
  simpa using this

theorem sub (hf : GoodAt3 f X B σ) (hg : GoodAt3 g X B' σ) : GoodAt3 (fun X => f X - g X) X (B + |(-1 : ℝ)| * B') σ := by
  have := hf.add (hg.const_mul (-1))
  simpa [sub_eq_add_neg] using this

/-- Derivative along a fixed unit vector loses one order and gains one factor `σ⁻¹`. -/
theorem fderiv_apply {U : Set E3a} (hU : IsOpen U) (hXU : X ∈ U) (hf : ContDiffOn ℝ ∞ f U) (v : E3a)
    (hv : ‖v‖ ≤ 1) (hσ : 0 < σ)
    (hb : ∀ j ≤ 3, ‖iteratedFDeriv ℝ (j + 1) f X‖ ≤ B * σ⁻¹ ^ (j + 1)) :
    GoodAt3 (fun X => fderiv ℝ f X v) X (B * σ⁻¹) σ := by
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

end GoodAt3


/-- The cut-off `χ(ρ_X/ρ₀)` is `σ`-good for every `σ ≤ L₂` (constant independent of `P`, `X`). -/
theorem good_chi3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : E3a) (σ : ℝ), 0 < σ → σ ≤ P.L2 →
    GoodAt3 (chiXf P) X C σ ∧ ∀ c : Fin 3, GoodAt3 (chiG P c) X (C * σ⁻¹) σ := by
  obtain ⟨Cf, hCf0, hCf⟩ := chiX_bound_j3
  refine ⟨256 * Cf, by positivity, fun P X σ hσ hσL => ?_⟩
  have hL2 := P.L2_pos
  have hρ0 : 0 < P.L2 / 4 := by positivity
  have hsm : ContDiffOn ℝ ∞ (chiXf P) Set.univ := (contDiff_chiX _ hρ0).contDiffOn
  have hinv : (P.L2 / 4)⁻¹ ≤ 4 * σ⁻¹ := by
    rw [inv_div, show (4 : ℝ) * σ⁻¹ = 4 / σ by ring]
    exact div_le_div_of_nonneg_left (by norm_num) hσ hσL
  have hbd : ∀ k ≤ 4, ‖iteratedFDeriv ℝ k (chiXf P) X‖ ≤ (256 * Cf) * σ⁻¹ ^ k := by
    intro k hk
    have h1 := hCf (P.L2 / 4) hρ0 k hk X
    refine h1.trans ?_
    have hσi : 0 < σ⁻¹ := inv_pos.2 hσ
    have h2 : (P.L2 / 4)⁻¹ ^ k ≤ (4 * σ⁻¹) ^ k := pow_le_pow_left₀ (by positivity) hinv k
    have h3 : (4 : ℝ) ^ k ≤ 256 := by
      calc (4 : ℝ) ^ k ≤ 4 ^ 4 := pow_le_pow_right₀ (by norm_num) hk
        _ = 256 := by norm_num
    calc Cf * (P.L2 / 4)⁻¹ ^ k ≤ Cf * (4 * σ⁻¹) ^ k := mul_le_mul_of_nonneg_left h2 hCf0
      _ = Cf * 4 ^ k * σ⁻¹ ^ k := by rw [mul_pow]; ring
      _ ≤ Cf * 256 * σ⁻¹ ^ k := by
          have := mul_le_mul_of_nonneg_left h3 hCf0
          have hp : 0 ≤ σ⁻¹ ^ k := by positivity
          nlinarith [mul_le_mul_of_nonneg_right this hp]
      _ = _ := by ring
  refine ⟨⟨⟨Set.univ, isOpen_univ, Set.mem_univ _, hsm⟩, fun j hj => hbd j (by omega)⟩, fun c => ?_⟩
  exact GoodAt3.fderiv_apply isOpen_univ (Set.mem_univ _) hsm (ev3 c) (by simp [ev3]) hσ
    (fun j hj => hbd (j + 1) (by omega))


/-- `∂_c𝔥` is `σ`-good with the sharp bound `Cεσ⁻¹` (distance `≥ L_T/64` from the charges). -/
theorem good_gArr3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : E3a) (σ : ℝ), σ = P.LT + rhoAx X →
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → ∀ c : Fin 3,
    GoodAt3 (gArr P c) X (C * Scales.ε P * σ⁻¹) σ := by
  obtain ⟨CA, hCA0, hCA⟩ := Aarr_iter_nolog_j3
  refine ⟨CA, hCA0, fun P X σ hσ hd c => ?_⟩
  have hLT := P.LT_pos
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  set U : Set E3a := {X | (1 / P.LT) • X ∉ charges} with hU
  have hUo : IsOpen U := by
    have hc : Continuous (fun X : E3a => (1 / P.LT) • X) := continuous_const_smul _
    exact (Assembly.Potentials.isClosed_charges.isOpen_compl).preimage hc
  have hXU : X ∈ U := notCharge_of_dist P X hd
  have hAU : ContDiffOn ℝ ∞ (Aarr P) U := fun X' hX' => (contDiffAt_Aarr P X' hX').contDiffWithinAt
  have e : gArr P c = fun X => fderiv ℝ (Aarr P) X (ev3 c) := by
    funext X'
    unfold gArr Aarr hArr
    rw [fderiv_sub_const]
  rw [e]
  have h := GoodAt3.fderiv_apply hUo hXU hAU (ev3 c) (by simp [ev3]) hσ0 (B := CA * Scales.ε P) (fun j hj => by
    have := hCA P X hd (j + 1) (by omega) (by omega)
    rw [hσ]
    simpa [mul_assoc] using this)
  exact h

/-- **The main part of the block** is `σ`-good with bound `C m̃ ε` (no logarithm). -/
theorem good_main3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : E3a) (σ : ℝ), σ = P.LT + rhoAx X → σ ≤ P.L2 →
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → ∀ i j : Fin 6,
    GoodAt3 (blkMain P i j) X (C * (Scales.mt P * Scales.ε P)) σ := by
  obtain ⟨Cχ, hCχ0, hCχ⟩ := good_chi3
  obtain ⟨Cg, hCg0, hCg⟩ := good_gArr3
  refine ⟨(2 * (8 * Cχ * (4 * (8 * Cg)))), by positivity, fun P X σ hσ hσL hd i j => ?_⟩
  have hLT := P.LT_pos
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  have hmt : 0 < Scales.mt P := by unfold Scales.mt; have := P.L3_pos; have := P.L2_pos; positivity
  have hρσ : rhoAx X ≤ σ := by rw [hσ]; linarith
  have hχ := (hCχ P X σ hσ0 hσL).1
  have hg := fun c => hCg P X σ hσ hd c
  have hX0 : GoodAt3 (fun X : E3a => X 0) X σ σ := GoodAt3.coord 0 hσ0 ((abs_coord_le_rho X 0 (by decide)).trans hρσ)
  have hX1 : GoodAt3 (fun X : E3a => X 1) X σ σ := GoodAt3.coord 1 hσ0 ((abs_coord_le_rho X 1 (by decide)).trans hρσ)
  have t00 := (hg 0).mul hσ0 hX0
  have t01 := (hg 0).mul hσ0 hX1
  have t10 := (hg 1).mul hσ0 hX0
  have t11 := (hg 1).mul hσ0 hX1
  have s1 := t01.const_mul (evp 4 1 i j)
  have s2 := t00.const_mul (evp 4 2 i j)
  have s3 := t11.const_mul (evp 1 3 i j)
  have s4 := t10.const_mul (evp 2 3 i j)
  have hsum := ((s1.add s2).add s3).add s4
  have hprod := GoodAt3.mul hσ0 hχ hsum
  have hres := hprod.const_mul (2 * Scales.mt P)
  refine hres.mono ?_ hσ0
  have hB0 : 8 * (Cg * Scales.ε P * σ⁻¹) * σ = 8 * Cg * Scales.ε P := by field_simp
  rw [hB0]
  have hBnn : 0 ≤ 8 * Cg * Scales.ε P := by positivity
  have e1 := mul_le_mul_of_nonneg_right (abs_evp_le 4 1 i j) hBnn
  have e2 := mul_le_mul_of_nonneg_right (abs_evp_le 4 2 i j) hBnn
  have e3 := mul_le_mul_of_nonneg_right (abs_evp_le 1 3 i j) hBnn
  have e4 := mul_le_mul_of_nonneg_right (abs_evp_le 2 3 i j) hBnn
  have hsum' : |evp 4 1 i j| * (8 * Cg * Scales.ε P) + |evp 4 2 i j| * (8 * Cg * Scales.ε P) +
      |evp 1 3 i j| * (8 * Cg * Scales.ε P) + |evp 2 3 i j| * (8 * Cg * Scales.ε P) ≤ 4 * (8 * Cg * Scales.ε P) := by
    linarith
  rw [abs_of_pos (by positivity : (0:ℝ) < 2 * Scales.mt P)]
  have h8 : 0 ≤ 8 * Cχ := by positivity
  have := mul_le_mul_of_nonneg_left hsum' h8
  have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * Scales.mt P)
  nlinarith [this]


end EinsteinSmallDiameter.Approx.Jet3
