import EinsteinSmallDiameter.Existence.PackageSplit2AuxQ1

/-!
# Helpers of `PackageSplit2.lean`: the second-order difference estimate

`hq_rem_diff`: for `G ∈ C³(P)`, `K ⊆ P` compact, the Taylor remainder
`rem(w,u) = G(w+u) - G(w) - DG(w)u` satisfies, for `C^{0,α}` data `w ∈ K`, `u, u'` small in sup norm,
`‖rem(w,u) - rem(w,u')‖_{C^{0,α}} ≤ 2 (M₀ + L(2‖w‖ + ‖u‖ + ‖u'‖)) (‖u‖ + ‖u'‖) ‖u - u'‖`.
(The `DG(w)(u - u')` cancellation of the first-order estimate `HolderDiff.hd_diff`.)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence

section Q2
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

theorem hq_h0_add_le (α : ℝ≥0) (s : Set E7) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g : E7 → F) :
    holderENormOn 0 α s (fun x => f x + g x) ≤ holderENormOn 0 α s f + holderENormOn 0 α s g :=
  holderENormOn_add_le_of 0 α s f g (fun i hi x _ => by
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    exact iteratedFDeriv_zero_add f g 0 le_rfl x (mem_univ x))

theorem hq_h0_smul_le (α : ℝ≥0) (s : Set E7) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) (hc : |c| ≤ 1) (f : E7 → F) :
    holderENormOn 0 α s (fun x => c • f x) ≤ holderENormOn 0 α s f := by
  have h := gh_h0_clm α s (fun y : F => c • y) (fun a b => smul_sub c a b) (C := 1) zero_le_one
    (fun y => by rw [norm_smul, Real.norm_eq_abs, one_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hc) f
  simpa using h

theorem hq_rem_diff {G : V → W} {P K : Set V} (hP : IsOpen P) (hG : ContDiffOn ℝ 3 G P)
    (hK : IsCompact K) (hKP : K ⊆ P) (α : ℝ≥0) :
    ∃ r : ℝ, 0 < r ∧ ∃ M0 L : ℝ, 0 ≤ M0 ∧ 0 ≤ L ∧ ∀ (s : Set E7) (w u u' : E7 → V)
      (Nw Nu Nu' : ℝ≥0∞), (∀ x ∈ s, w x ∈ K) → (∀ x ∈ s, ‖u x‖ ≤ r) → (∀ x ∈ s, ‖u' x‖ ≤ r) →
      holderENormOn 0 α s w ≤ Nw → holderENormOn 0 α s u ≤ Nu → holderENormOn 0 α s u' ≤ Nu' →
      holderENormOn 0 α s (fun x => (G (w x + u x) - G (w x) - fderiv ℝ G (w x) (u x)) -
          (G (w x + u' x) - G (w x) - fderiv ℝ G (w x) (u' x))) ≤
        2 * ((ENNReal.ofReal M0 + ENNReal.ofReal L * (2 * Nw + Nu + Nu')) * (Nu + Nu')) *
          holderENormOn 0 α s (fun x => u x - u' x) := by
  have hG1 : ContDiffOn ℝ 1 G P := hG.of_le (by norm_num)
  have hG2 : ContDiffOn ℝ 2 (fderiv ℝ G) P := hG.fderiv_of_isOpen hP (m := 2) (by norm_num)
  obtain ⟨r₁, hr₁, M0, L, hM0, hL, hdiff⟩ := HolderDiff.hd_diff (G := fderiv ℝ G) hP hG2 hK hKP α
  obtain ⟨r₃, hr₃, hnear⟩ := HolderDiff.hd_near hP hK hKP
  refine ⟨min (r₁ / 2) r₃, lt_min (by positivity) hr₃, M0, L, hM0, hL, ?_⟩
  intro s w u u' Nw Nu Nu' hwK hu hu' hNw hNu hNu'
  set r := min (r₁ / 2) r₃ with hr
  have hrr₁ : 2 * r ≤ r₁ := by have := min_le_left (r₁ / 2) r₃; linarith
  have hrr₃ : r ≤ r₃ := min_le_right _ _
  set a : ℝ → E7 → V := fun t x => w x + u' x + t • (u x - u' x) with ha
  have hat : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ s, a t x - w x = (1 - t) • u' x + t • u x := by
    intro t ht x hx
    simp only [ha]
    rw [sub_smul, one_smul, smul_sub]; module
  have hnorm_at : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ s, ‖a t x - w x‖ ≤ r := by
    intro t ht x hx
    rw [hat t ht x hx]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
    nlinarith [hu x hx, hu' x hx, ht.1, ht.2, norm_nonneg (u x), norm_nonneg (u' x)]
  have haP : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ s, a t x ∈ P := fun t ht x hx =>
    hnear _ (hwK x hx) _ ((hnorm_at t ht x hx).trans hrr₃)
  -- the family `f t = DG∘w - DG∘a_t`
  set f : ℝ → E7 → (V →L[ℝ] W) := fun t x => fderiv ℝ G (w x) - fderiv ℝ G (a t x) with hf
  have hDc : ContinuousOn (fderiv ℝ G) P := hG1.continuousOn_fderiv_of_isOpen hP le_rfl
  have hcont : ∀ x ∈ s, ContinuousOn (fun t => fderiv ℝ G (a t x)) (Icc 0 1) := by
    intro x hx
    refine hDc.comp (by simp only [ha]; fun_prop) (fun t ht => haP t ht x hx)
  have hfcont : ∀ x ∈ s, ContinuousOn (fun t => f t x) (Icc 0 1) := by
    intro x hx
    exact continuousOn_const.sub (hcont x hx)
  -- norm of `a_t`
  have hNa : ∀ t ∈ Icc (0 : ℝ) 1, holderENormOn 0 α s (a t) ≤ Nw + Nu + Nu' := by
    intro t ht
    have e : a t = fun x => (w x + (1 - t) • u' x) + t • u x := by
      funext x; simp only [ha]; rw [sub_smul, one_smul, smul_sub]; module
    rw [e]
    have h1 := hq_h0_add_le α s (fun x => w x + (1 - t) • u' x) (fun x => t • u x)
    have h2 := hq_h0_add_le α s w (fun x => (1 - t) • u' x)
    have h3 := hq_h0_smul_le α s (1 - t) (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]) u'
    have h4 := hq_h0_smul_le α s t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]) u
    calc _ ≤ _ := h1
      _ ≤ (Nw + Nu') + Nu := add_le_add (h2.trans (add_le_add hNw (h3.trans hNu'))) (h4.trans hNu)
      _ = _ := by ring
  have hND : ∀ t ∈ Icc (0 : ℝ) 1, holderENormOn 0 α s (fun x => w x - a t x) ≤ Nu + Nu' := by
    intro t ht
    have e : (fun x => w x - a t x) = fun x => (-1 : ℝ) • ((1 - t) • u' x + t • u x) := by
      funext x
      simp only [ha]; rw [sub_smul, one_smul, smul_sub]; module
    rw [e]
    refine (hq_h0_smul_le α s (-1) (by simp) _).trans ?_
    refine (hq_h0_add_le α s (fun x => (1 - t) • u' x) (fun x => t • u x)).trans ?_
    have h3 := hq_h0_smul_le α s (1 - t) (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]) u'
    have h4 := hq_h0_smul_le α s t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]) u
    calc _ ≤ Nu' + Nu := add_le_add (h3.trans hNu') (h4.trans hNu)
      _ = _ := add_comm _ _
  set c : ℝ≥0∞ := (ENNReal.ofReal M0 + ENNReal.ofReal L * (2 * Nw + Nu + Nu')) * (Nu + Nu') with hc
  have hr0 : 0 < r := lt_min (by positivity) hr₃
  have hfb : ∀ t ∈ Icc (0 : ℝ) 1, holderENormOn 0 α s (f t) ≤ c := by
    intro t ht
    have h := hdiff s w (a t) hwK (fun x hx => (hnorm_at t ht x hx).trans (by linarith [hrr₁]))
    refine h.trans (mul_le_mul' ?_ (hND t ht))
    refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
    calc holderENormOn 0 α s w + holderENormOn 0 α s (a t) ≤ Nw + (Nw + Nu + Nu') :=
          add_le_add hNw (hNa t ht)
      _ = 2 * Nw + Nu + Nu' := by ring
  have hint := hq_h0_int α s f c hfcont hfb
  -- the identity
  set Bf : E7 → (V →L[ℝ] W) := fun x => ∫ t in (0 : ℝ)..1, f t x with hBf
  have hid : ∀ x ∈ s, (G (w x + u x) - G (w x) - fderiv ℝ G (w x) (u x)) -
      (G (w x + u' x) - G (w x) - fderiv ℝ G (w x) (u' x)) = -(Bf x (u x - u' x)) := by
    intro x hx
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (w x + u' x) + t • ((w x + u x) - (w x + u' x)) ∈ P := by
      intro t ht
      have := haP t ht x hx
      simp only [ha] at this
      convert this using 2
      abel_nf
    have hm := HolderDiff.hd_mvt hP hG1 hseg
    have hi : IntervalIntegrable (fun t : ℝ => fderiv ℝ G (a t x)) volume 0 1 :=
      (hcont x hx).intervalIntegrable_of_Icc zero_le_one
    have hBx : Bf x = fderiv ℝ G (w x) - HolderDiff.hdAvg G (w x + u x) (w x + u' x) := by
      simp only [hBf, hf, HolderDiff.hdAvg]
      rw [intervalIntegral.integral_sub intervalIntegrable_const hi]
      simp only [intervalIntegral.integral_const, sub_zero, one_smul]
      congr 2
      funext t
      simp only [ha]
      congr 1
      abel_nf
    rw [add_sub_add_left_eq_sub] at hm
    rw [hBx, ContinuousLinearMap.sub_apply, ← hm, map_sub]
    abel
  rw [gh_h0_congr α s hid]
  have hn : ∀ (A : V →L[ℝ] W) (v : V), ‖-(A v)‖ₑ ≤ 1 * ‖A‖ₑ * ‖v‖ₑ := by
    intro A v
    rw [enorm_neg, one_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (A.le_opNorm v)
  have hprod := HolderComp.hc_h0_bilF α s (fun (A : V →L[ℝ] W) (v : V) => -(A v)) (m := 1)
    (fun A A' v v' => by simp only [ContinuousLinearMap.sub_apply, map_sub]; abel) hn Bf
    (fun x => u x - u' x)
  refine hprod.trans ?_
  rw [one_mul]
  exact mul_le_mul' hint le_rfl

end Q2

end Existence
end EinsteinSmallDiameter
