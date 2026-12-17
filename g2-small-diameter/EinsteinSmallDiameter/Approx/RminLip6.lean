import EinsteinSmallDiameter.Approx.RminLip5

/-!
# `r_min` is `2`-Lipschitz for the coframe length

`rml_rmin_lip`: for a smooth curve `γ : [0,1] → ℝ⁶` (chart of `H`) of coframe speed `≤ L`
(`rmlSpeed = (Σ_a e^a(γ')²)^{1/2}`, the length of the horizontal lift in the bulk cover is at least this),
`r_min(γ 1) ≤ r_min(γ 0) + L (1 + 2 m̃ r_min(γ 0)) e^{2 m̃ L}` (`rml_rmin_up`), and consequently
`|r_min(γ 1) − r_min(γ 0)| ≤ 2 L` as soon as `m̃ r_min ≤ 3/10` at the end points and `m̃ L ≤ 1/10`.
-/

open scoped ContDiff Manifold RealInnerProductSpace
open Filter
namespace EinsteinSmallDiameter.Approx.RminLip
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CM BulkTorsion

theorem rml_gronwall_ineq (δ K ε x : ℝ) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    gronwallBound δ K ε x ≤ δ + (δ * K + ε) * x * Real.exp (K * x) := by
  unfold gronwallBound
  split_ifs with h
  · subst h; simp
  · have hKp : 0 < K := lt_of_le_of_ne hK (Ne.symm h)
    have he := Real.exp_pos (K * x)
    have h1 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have h0 := Real.add_one_le_exp (-(K * x))
      rw [Real.exp_neg] at h0
      have h2 := mul_le_mul_of_nonneg_left h0 he.le
      rw [mul_inv_cancel₀ he.ne'] at h2
      nlinarith
    have a := mul_le_mul_of_nonneg_left h1 hδ
    have b := mul_le_mul_of_nonneg_left h1 (div_nonneg hε hK)
    have c : ε / K * (K * x * Real.exp (K * x)) = ε * x * Real.exp (K * x) := by field_simp
    nlinarith

/-- Grönwall step for a curve with `‖f'‖ ≤ K ‖f‖ + L` on `[0,1]`. -/
theorem rml_gronwall_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f f' : ℝ → E)
    (hder : ∀ t, HasDerivAt f (f' t) t) (K L : ℝ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f' t‖ ≤ K * ‖f t‖ + L) :
    ‖f 1‖ ≤ ‖f 0‖ + (‖f 0‖ * K + L) * Real.exp K := by
  have hcont : ContinuousOn f (Set.Icc 0 1) := fun t _ => (hder t).continuousAt.continuousWithinAt
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := ‖f 0‖) (K := K) (ε := L)
    (a := 0) (b := 1) hcont (fun x _ => (hder x).hasDerivWithinAt) le_rfl
    (fun t ht => hb t ⟨ht.1, ht.2.le⟩) 1 ⟨zero_le_one, le_rfl⟩
  have h1 : ‖f 1‖ ≤ gronwallBound ‖f 0‖ K L 1 := by simpa using h
  have h2 := rml_gronwall_ineq ‖f 0‖ K L 1 (norm_nonneg _) hK hL zero_le_one
  simp only [mul_one] at h2
  exact h1.trans h2

/-- Growth of `‖Y ∘ γ‖` along a curve of coframe speed `≤ L` (Grönwall). -/
theorem rml_curve_single (P : Params) (p : PlaneIdx) (γ : ℝ → E6) (hγ : ContDiff ℝ ∞ γ) (L : ℝ) (hL : 0 ≤ L)
    (hsp : ∀ t ∈ Set.Icc (0 : ℝ) 1, rmlSpeed P (γ t) (deriv γ t) ≤ L) :
    ‖rmlY P p (γ 1)‖ ≤ ‖rmlY P p (γ 0)‖ +
      (L + 2 * Scales.mt P * L * ‖rmlY P p (γ 0)‖) * Real.exp (2 * Scales.mt P * L) := by
  have hmt : 0 ≤ Scales.mt P := by
    unfold Scales.mt; have := P.L2_pos; have := P.L3_pos; have := P.LT_pos; positivity
  have hder : ∀ t, HasDerivAt (fun t => rmlY P p (γ t)) (fderiv ℝ (rmlY P p) (γ t) (deriv γ t)) t := by
    intro t
    have h1 : HasFDerivAt (rmlY P p) (fderiv ℝ (rmlY P p) (γ t)) (γ t) :=
      (((rml_contDiff_Y P p).differentiable (by simp)) _).hasFDerivAt
    have h2 : HasDerivAt γ (deriv γ t) t := ((hγ.differentiable (by simp)) t).hasDerivAt
    exact h1.comp_hasDerivAt t h2
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ (rmlY P p) (γ t) (deriv γ t)‖ ≤
      2 * Scales.mt P * L * ‖rmlY P p (γ t)‖ + L := by
    intro t ht
    have h1 := rml_DY_bound P p (γ t) (deriv γ t)
    have h2 := hsp t ht
    have h3 : 0 ≤ 1 + 2 * Scales.mt P * ‖rmlY P p (γ t)‖ := by positivity
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    nlinarith
  have := rml_gronwall_step (fun t => rmlY P p (γ t)) (fun t => fderiv ℝ (rmlY P p) (γ t) (deriv γ t)) hder
    (2 * Scales.mt P * L) L (by positivity) hL hb
  refine this.trans (le_of_eq ?_)
  ring

theorem rml_r_chart (P : Params) (w : E6) :
    rmin P.L2 P.L3 P.LT (toE6.symm w) = ⨅ p : PlaneIdx, ‖rmlY P p w‖ := by
  unfold rmin
  exact iInf_congr fun p => rml_r_eq P p w

/-- `r_min` grows at most like `L (1 + 2 m̃ r) e^{2 m̃ L}` along a curve of coframe speed `≤ L`. -/
theorem rml_rmin_up (P : Params) (γ : ℝ → E6) (hγ : ContDiff ℝ ∞ γ) (L : ℝ) (hL : 0 ≤ L)
    (hsp : ∀ t ∈ Set.Icc (0 : ℝ) 1, rmlSpeed P (γ t) (deriv γ t) ≤ L) :
    rmin P.L2 P.L3 P.LT (toE6.symm (γ 1)) ≤ rmin P.L2 P.L3 P.LT (toE6.symm (γ 0)) +
      (L + 2 * Scales.mt P * L * rmin P.L2 P.L3 P.LT (toE6.symm (γ 0))) * Real.exp (2 * Scales.mt P * L) := by
  have hmt : 0 ≤ Scales.mt P := by
    unfold Scales.mt; have := P.L2_pos; have := P.L3_pos; have := P.LT_pos; positivity
  set r0 := rmin P.L2 P.L3 P.LT (toE6.symm (γ 0)) with hr0
  set E := Real.exp (2 * Scales.mt P * L) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set C : ℝ := 1 + 2 * Scales.mt P * L * E with hC
  have hCpos : 0 < C := by positivity
  have key : ∀ ε : ℝ, 0 < ε → rmin P.L2 P.L3 P.LT (toE6.symm (γ 1)) ≤ r0 + (L + 2 * Scales.mt P * L * r0) * E + C * ε := by
    intro ε hε
    obtain ⟨q, hq⟩ := exists_lt_of_ciInf_lt (f := fun q : PlaneIdx => rPlane P.L2 P.L3 P.LT q (toE6.symm (γ 0)))
      (show (⨅ q : PlaneIdx, rPlane P.L2 P.L3 P.LT q (toE6.symm (γ 0))) < r0 + ε by
        show rmin P.L2 P.L3 P.LT (toE6.symm (γ 0)) < r0 + ε
        linarith)
    have h1 := rml_curve_single P q γ hγ L hL hsp
    simp only [← rml_r_eq] at h1
    have h2 := rmin_le_rPlane P.L2 P.L3 P.LT q (toE6.symm (γ 1))
    have h3 : 0 ≤ 2 * Scales.mt P * L * E := by positivity
    have hq' : rPlane P.L2 P.L3 P.LT q (toE6.symm (γ 0)) ≤ r0 + ε := hq.le
    nlinarith [mul_le_mul_of_nonneg_left hq' h3]
  refine le_of_forall_pos_le_add fun η hη => ?_
  have := key (η / C) (div_pos hη hCpos)
  rwa [mul_div_cancel₀ _ hCpos.ne'] at this

/-- **`r_min` is `2`-Lipschitz for the coframe length** (precisely: `|Δ r_min| ≤ L e^{2m̃L}(1 + 2m̃ r_min)` at the
worse end point, and `≤ 2L` if `m̃ r_min ≤ 3/10` at both end points and `m̃ L ≤ 1/10`). -/
theorem rml_rmin_lip (P : Params) (γ : ℝ → E6) (hγ : ContDiff ℝ ∞ γ) (L : ℝ) (hL : 0 ≤ L)
    (hsp : ∀ t ∈ Set.Icc (0 : ℝ) 1, rmlSpeed P (γ t) (deriv γ t) ≤ L)
    (h0 : Scales.mt P * rmin P.L2 P.L3 P.LT (toE6.symm (γ 0)) ≤ 3 / 10)
    (h1 : Scales.mt P * rmin P.L2 P.L3 P.LT (toE6.symm (γ 1)) ≤ 3 / 10)
    (hmL : Scales.mt P * L ≤ 1 / 10) :
    |rmin P.L2 P.L3 P.LT (toE6.symm (γ 1)) - rmin P.L2 P.L3 P.LT (toE6.symm (γ 0))| ≤ 2 * L := by
  have hmt : 0 ≤ Scales.mt P := by
    unfold Scales.mt; have := P.L2_pos; have := P.L3_pos; have := P.LT_pos; positivity
  have hexp : Real.exp (2 * Scales.mt P * L) ≤ 5 / 4 := by
    have hx : 2 * Scales.mt P * L ≤ 1 / 5 := by nlinarith
    have h := Real.add_one_le_exp (-(2 * Scales.mt P * L))
    rw [Real.exp_neg] at h
    have he := Real.exp_pos (2 * Scales.mt P * L)
    have h2 := mul_le_mul_of_nonneg_left h he.le
    rw [mul_inv_cancel₀ he.ne'] at h2
    nlinarith
  have hexp0 := Real.exp_pos (2 * Scales.mt P * L)
  have hr0 := rmin_nonneg P.L2 P.L3 P.LT (toE6.symm (γ 0))
  have hr1 := rmin_nonneg P.L2 P.L3 P.LT (toE6.symm (γ 1))
  -- upward estimate
  have up := rml_rmin_up P γ hγ L hL hsp
  -- reversed curve
  set γ' : ℝ → E6 := fun t => γ (1 - t) with hγ'
  have hγ'sm : ContDiff ℝ ∞ γ' := hγ.comp (contDiff_const.sub contDiff_id)
  have hd' : ∀ t, deriv γ' t = -deriv γ (1 - t) := fun t => deriv_comp_const_sub (f := γ) 1 t
  have hsp' : ∀ t ∈ Set.Icc (0 : ℝ) 1, rmlSpeed P (γ' t) (deriv γ' t) ≤ L := by
    intro t ht
    have := hsp (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [hd' t]
    simpa [rmlSpeed, hγ', map_neg, neg_sq] using this
  have down := rml_rmin_up P γ' hγ'sm L hL hsp'
  have e1 : γ' 1 = γ 0 := by simp [hγ']
  have e0 : γ' 0 = γ 1 := by simp [hγ']
  rw [e1, e0] at down
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg hL hexp0.le, mul_le_mul_of_nonneg_left h1 (mul_nonneg hL hexp0.le)]
  · nlinarith [mul_nonneg hL hexp0.le, mul_le_mul_of_nonneg_left h0 (mul_nonneg hL hexp0.le)]

end EinsteinSmallDiameter.Approx.RminLip
