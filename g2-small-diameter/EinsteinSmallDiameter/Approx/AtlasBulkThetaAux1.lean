import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bulk atlas, fibre part: the radial Poincare identity (generic)

A 1-form `b` on an open star-shaped set `U` of a normed space `E` with `b_x(x) = 0` for all `x` equals the radial integral
of its exterior derivative: `b_x(ξ) = ∫₀¹ t · G_{tx}(x, ξ) dt`, where `G_x(ξ, η) = Db_x(ξ)(η) − Db_x(η)(ξ)`.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory intervalIntegral

namespace EinsteinSmallDiameter
namespace Approx

universe uF

variable {E : Type uF} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The antisymmetrised derivative of a `1`-form given as `E → (E →L ℝ)`. -/
noncomputable def abt_dform (b : E → E →L[ℝ] ℝ) (x : E) (ξ η : E) : ℝ :=
  fderiv ℝ b x ξ η - fderiv ℝ b x η ξ

/-- Differentiating `b y y = 0`. -/
theorem abt_diag_deriv {U : Set E} (hU : IsOpen U) {b : E → E →L[ℝ] ℝ} (hb : ContDiffOn ℝ 1 b U)
    (h0 : ∀ y ∈ U, b y y = 0) {y : E} (hy : y ∈ U) (ξ : E) :
    fderiv ℝ b y ξ y + b y ξ = 0 := by
  have hbd : DifferentiableAt ℝ b y := (hb.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hy)
  have h1 : HasFDerivAt (fun z => b z z) ((b y).comp (ContinuousLinearMap.id ℝ E) + (fderiv ℝ b y).flip y) y :=
    hbd.hasFDerivAt.clm_apply (hasFDerivAt_id y)
  have h2 : HasFDerivAt (fun z : E => b z z) (0 : E →L[ℝ] ℝ) y := by
    refine (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hy] with z hz using h0 z hz
  have := congrArg (fun L => L ξ) (h1.unique h2)
  simpa [add_comm] using this

theorem abt_radial {U : Set E} (hU : IsOpen U) (hstar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U)
    {b : E → E →L[ℝ] ℝ} (hb : ContDiffOn ℝ 1 b U) (h0 : ∀ y ∈ U, b y y = 0) {x : E} (hx : x ∈ U) (ξ : E) :
    b x ξ = ∫ t in (0 : ℝ)..1, t * abt_dform b (t • x) x ξ := by
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s * b (s • x) ξ)
      (b (t • x) ξ + t * fderiv ℝ b (t • x) x ξ) t := by
    intro t ht
    have hy := hstar x hx t ht
    have hbd : DifferentiableAt ℝ b (t • x) := (hb.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hy)
    have hc : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have h1 : HasDerivAt (fun s : ℝ => b (s • x)) (fderiv ℝ b (t • x) x) t :=
      hbd.hasFDerivAt.comp_hasDerivAt t hc
    have h2 : HasDerivAt (fun s : ℝ => b (s • x) ξ) (fderiv ℝ b (t • x) x ξ) t :=
      (ContinuousLinearMap.apply ℝ ℝ ξ).hasFDerivAt.comp_hasDerivAt t h1
    have := (hasDerivAt_id t).mul h2
    simpa [Pi.mul_def] using this
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, b (t • x) ξ + t * fderiv ℝ b (t • x) x ξ =
      t * abt_dform b (t • x) x ξ := by
    intro t ht
    have hy := hstar x hx t ht
    have hd := abt_diag_deriv hU hb h0 hy ξ
    unfold abt_dform
    have : fderiv ℝ b (t • x) ξ (t • x) = t * fderiv ℝ b (t • x) ξ x := by simp
    rw [this] at hd
    linarith
  have hcont : ContinuousOn (fun t : ℝ => b (t • x) ξ + t * fderiv ℝ b (t • x) x ξ) (Icc 0 1) := by
    have hm : ContinuousOn (fun t : ℝ => t • x) (Icc 0 1) := (continuous_id.smul continuous_const).continuousOn
    have hmaps : MapsTo (fun t : ℝ => t • x) (Icc 0 1) U := fun t ht => hstar x hx t ht
    have hb0 : ContinuousOn b U := hb.continuousOn
    have hb1 : ContinuousOn (fderiv ℝ b) U := hb.continuousOn_fderiv_of_isOpen hU le_rfl
    have c1 : ContinuousOn (fun t : ℝ => b (t • x) ξ) (Icc 0 1) :=
      (ContinuousLinearMap.apply ℝ ℝ ξ).continuous.comp_continuousOn (hb0.comp hm hmaps)
    have c2 : ContinuousOn (fun t : ℝ => fderiv ℝ b (t • x) x ξ) (Icc 0 1) :=
      ((ContinuousLinearMap.apply ℝ ℝ ξ).continuous.comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) x).continuous).comp_continuousOn
        (hb1.comp hm hmaps)
    exact c1.add (continuousOn_id.mul c2)
  have key := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun s : ℝ => s * b (s • x) ξ) (f' := fun t => b (t • x) ξ + t * fderiv ℝ b (t • x) x ξ)
    (fun t ht => hdiff t (by simpa [uIcc_of_le zero_le_one] using ht))
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  have e2 : ∫ t in (0 : ℝ)..1, t * abt_dform b (t • x) x ξ =
      ∫ t in (0 : ℝ)..1, (b (t • x) ξ + t * fderiv ℝ b (t • x) x ξ) := by
    refine integral_congr (fun t ht => ?_)
    rw [uIcc_of_le zero_le_one] at ht
    exact (heq t ht).symm
  rw [e2, key]
  simp


/-! ### Jets of parametric integrals over `[0,1]` (bounds only) -/

/-- If `K` is `C^j` on `U ×ˢ [0,1]` (`U` open) and the `j`-th `x`-derivatives of `K · t` are bounded by `M` on `U`,
then so is the `j`-th derivative of `x ↦ ∫₀¹ K x t dt`. -/
theorem abt_int_bound {U : Set E} (hU : IsOpen U) :
    ∀ (j : ℕ) (F : Type uF) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (K : E → ℝ → F) (M : ℝ), ContDiffOn ℝ j K.uncurry (U ×ˢ uIcc (0 : ℝ) 1) →
      (∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ j (fun y => K y t) x‖ ≤ M) →
      ∀ x ∈ U, ‖iteratedFDeriv ℝ j (fun y => ∫ t in (0 : ℝ)..1, K y t) x‖ ≤ M := by
  intro j
  induction j with
  | zero =>
    intro F _ _ _ K M _ hM x hx
    rw [norm_iteratedFDeriv_zero]
    have h1 : ‖∫ t in (0 : ℝ)..1, K x t‖ ≤ M * |1 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => ?_)
      rw [uIoc_of_le zero_le_one] at ht
      have := hM x hx t (Ioc_subset_Icc_self ht)
      rwa [norm_iteratedFDeriv_zero] at this
    simpa using h1
  | succ j ih =>
    intro F _ _ _ K M hK hM x hx
    have hK1 : ContDiffOn ℝ 1 K.uncurry (U ×ˢ uIcc (0 : ℝ) 1) := hK.of_le (by exact_mod_cast Nat.le_add_left 1 j)
    have hder : ∀ y ∈ U, HasFDerivAt (fun z => ∫ t in (0 : ℝ)..1, K z t)
        (∫ t in (0 : ℝ)..1, fderiv ℝ (fun z => K z t) y) y := fun y hy =>
      intervalIntegral.hasFDerivAt_integral_of_contDiffOn (hU.mem_nhds hy) hK1
    have hK' : ContDiffOn ℝ j (fun z : E × ℝ => fderiv ℝ (fun y => K y z.2) z.1) (U ×ˢ uIcc (0 : ℝ) 1) := by
      have := ContDiffOn.fderiv_left (n := (j : ℕ∞ω)) (f := K) hU (s := uIcc (0 : ℝ) 1)
        (by simpa using hK)
      exact this
    rw [← norm_iteratedFDeriv_fderiv]
    have heq : fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, K y t) =ᶠ[nhds x]
        fun y => ∫ t in (0 : ℝ)..1, fderiv ℝ (fun z => K z t) y := by
      filter_upwards [hU.mem_nhds hx] with y hy using (hder y hy).fderiv
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    refine ih (E →L[ℝ] F) (fun y t => fderiv ℝ (fun z => K z t) y) M ?_ ?_ x hx
    · exact hK'
    · intro y hy t ht
      rw [norm_iteratedFDeriv_fderiv]
      exact hM y hy t ht


section generic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Y : Type uF} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace Y]

/-- The radial integral `β_x = ∫₀¹ t · B(G_{tx}, x) dt` (`B` a bilinear pairing, `G : E → X`). -/
noncomputable def abtBeta (B : X →L[ℝ] E →L[ℝ] Y) (G : E → X) (x : E) : Y :=
  ∫ t in (0 : ℝ)..1, t • B (G (t • x)) x

/-- Norms of the derivatives of the identity. -/
theorem abt_id_norm (x : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y : E => y) x‖ ≤ if k = 0 then ‖x‖ else if k = 1 then 1 else 0 := by
  rcases k with _ | _ | k
  · simp [norm_iteratedFDeriv_zero]
  · show ‖iteratedFDeriv ℝ 1 (fun y : E => y) x‖ ≤ if 1 = 0 then ‖x‖ else if 1 = 1 then 1 else 0
    rw [norm_iteratedFDeriv_one]
    simp only [one_ne_zero, ite_false, ite_true]
    rw [show (fun y : E => y) = id from rfl, fderiv_id]
    exact ContinuousLinearMap.norm_id_le
  · have h : iteratedFDeriv ℝ (k + 1 + 1) (fun y : E => y) x = 0 := by
      have e : iteratedFDeriv ℝ (k + 1 + 1) (fun y : E => y) x =
          ((continuousMultilinearCurryRightEquiv' ℝ (k + 1) E E).symm ∘
            iteratedFDeriv ℝ (k + 1) fun y => fderiv ℝ (fun y : E => y) y) x := iteratedFDeriv_succ_eq_comp_right
      rw [e]
      have : (fun y : E => fderiv ℝ (fun y : E => y) y) = fun _ => ContinuousLinearMap.id ℝ E := by
        funext y; exact fderiv_id
      rw [this, iteratedFDeriv_succ_const]
      simp
    simp [h]

theorem abt_pointwise (B : X →L[ℝ] E →L[ℝ] Y) (hB0 : ∀ A x, ‖B A x‖ ≤ ‖A‖ * ‖x‖) {U : Set E} (hU : IsOpen U) (hstar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U)
    {r : ℝ} (hr : ∀ x ∈ U, ‖x‖ ≤ r) {G : E → X} {n : ℕ} (hG : ContDiffOn ℝ n G U)
    {g : ℕ → ℝ} (hg : ∀ x ∈ U, ∀ i ≤ n, ‖iteratedFDeriv ℝ i G x‖ ≤ g i)
    {j : ℕ} (hj : j ≤ n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : E} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ j (fun y => t • B (G (t • y)) y) x‖ ≤ r * g j + j * g (j - 1) := by
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun A =>
    by rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (fun x => hB0 A x))
  set m : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E with hm
  have hmx : ∀ y, m y = t • y := fun y => by simp [hm]
  have hmn : ‖m‖ ≤ 1 := by
    refine (norm_smul _ _).trans_le ?_
    have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
    rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg (ContinuousLinearMap.id ℝ E)]
  set s : Set E := m ⁻¹' U with hs
  have hsopen : IsOpen s := hU.preimage m.continuous
  have hxs : x ∈ s := by show m x ∈ U; rw [hmx]; exact hstar x hx t ht
  have hf : ContDiffOn ℝ n (G ∘ m) s := hG.comp_continuousLinearMap m
  have hid : ContDiffOn ℝ n (fun y : E => y) s := contDiffOn_id
  have hfi : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (G ∘ m) x‖ ≤ g i := by
    intro i hi
    have h1 := m.iteratedFDerivWithin_comp_right (n := n) (s := U) (f := G) hG hU.uniqueDiffOn
      hsopen.uniqueDiffOn (x := x) (by rw [hmx]; exact hstar x hx t ht) (by exact_mod_cast hi)
    rw [iteratedFDerivWithin_of_isOpen _ hsopen hxs, iteratedFDerivWithin_of_isOpen _ hU
      (by rw [hmx]; exact hstar x hx t ht)] at h1
    rw [h1]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hp : ∏ _i : Fin i, ‖m‖ ≤ 1 := by
      rw [Finset.prod_const]
      exact pow_le_one₀ (norm_nonneg _) hmn
    have hgi := hg (t • x) (by rw [← hmx]; exact (by rw [hmx]; exact hstar x hx t ht)) i hi
    calc _ ≤ ‖iteratedFDeriv ℝ i G (m x)‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ ≤ g i := by rw [mul_one, hmx x]; exact hgi
  have hbil := B.norm_iteratedFDerivWithin_le_of_bilinear (f := G ∘ m) (g := fun y : E => y) (s := s) (x := x)
    hf hid hsopen.uniqueDiffOn hxs (n := j) (by exact_mod_cast hj)
  rw [iteratedFDerivWithin_of_isOpen _ hsopen hxs] at hbil
  have hbil' : ‖iteratedFDeriv ℝ j (fun y => B (G (m y)) y) x‖ ≤ r * g j + j * g (j - 1) := by
    refine hbil.trans ?_
    have hnorm : ∀ i, ‖iteratedFDerivWithin ℝ i (fun y : E => y) s x‖ ≤
        if i = 0 then r else if i = 1 then 1 else 0 := by
      intro i
      rw [iteratedFDerivWithin_of_isOpen _ hsopen hxs]
      refine (abt_id_norm x i).trans ?_
      by_cases h0 : i = 0
      · simp [h0, hr x hx]
      · simp [h0]
    have hg0 : ∀ i, i ≤ n → 0 ≤ g i := fun i hi =>
      (norm_nonneg _).trans (hg x hx i hi)
    have hfi' : ∀ i, i ≤ j → ‖iteratedFDerivWithin ℝ i (G ∘ m) s x‖ ≤ g i := by
      intro i hi
      rw [iteratedFDerivWithin_of_isOpen _ hsopen hxs]
      exact hfi i (hi.trans hj)
    have hsum : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (G ∘ m) s x‖ *
        ‖iteratedFDerivWithin ℝ (j - i) (fun y : E => y) s x‖ ≤ r * g j + j * g (j - 1) := by
      rcases j with _ | j
      · simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul,
          Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
        have := hnorm 0
        have h1 := hfi' 0 le_rfl
        simp only [if_true] at this
        calc _ ≤ g 0 * r := mul_le_mul h1 this (norm_nonneg _) (hg0 0 (Nat.zero_le _))
          _ = r * g 0 := mul_comm _ _
      · rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hz : ∑ i ∈ Finset.range j, ((j + 1).choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (G ∘ m) s x‖ *
            ‖iteratedFDerivWithin ℝ (j + 1 - i) (fun y : E => y) s x‖ = 0 := by
          refine Finset.sum_eq_zero (fun i hi => ?_)
          have hi' := Finset.mem_range.1 hi
          have h2 := hnorm (j + 1 - i)
          have h3 : ¬ (j + 1 - i = 0) := by omega
          have h4 : ¬ (j + 1 - i = 1) := by omega
          simp only [h3, h4, if_false] at h2
          have : ‖iteratedFDerivWithin ℝ (j + 1 - i) (fun y : E => y) s x‖ = 0 :=
            le_antisymm h2 (norm_nonneg _)
          rw [this, mul_zero]
        rw [hz, zero_add]
        have e1 := hnorm (j + 1 - j)
        have e0 := hnorm (j + 1 - (j + 1))
        have h5 : j + 1 - j = 1 := by omega
        have h6 : j + 1 - (j + 1) = 0 := by omega
        rw [h5] at e1
        rw [h6] at e0
        simp only [if_true, Nat.one_ne_zero, if_false] at e1 e0
        have f1 := hfi' j (by omega)
        have f0 := hfi' (j + 1) le_rfl
        have g1 := hg0 j (by omega)
        have g0 := hg0 (j + 1) hj
        simp only [Nat.choose_succ_self_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.add_sub_cancel]
        have hr0 : 0 ≤ r := (norm_nonneg x).trans (hr x hx)
        have t1 : ((j + 1 : ℕ) : ℝ) * ‖iteratedFDerivWithin ℝ j (G ∘ m) s x‖ *
            ‖iteratedFDerivWithin ℝ 1 (fun y : E => y) s x‖ ≤ ((j + 1 : ℕ) : ℝ) * g j * 1 := by
          gcongr
        have t2 : ‖iteratedFDerivWithin ℝ (j + 1) (G ∘ m) s x‖ *
            ‖iteratedFDerivWithin ℝ 0 (fun y : E => y) s x‖ ≤ g (j + 1) * r := by
          gcongr
        push_cast at t1 ⊢
        rw [h5, h6]
        nlinarith [t1, t2]
    exact (mul_le_of_le_one_left (by
      exact (Finset.sum_nonneg (fun i _ => by positivity))) hB).trans hsum
  have hcs : ContDiffAt ℝ j (fun y => B (G (m y)) y) x :=
    ((((B.contDiff.comp_contDiffOn (hf.of_le (by exact_mod_cast hj))).clm_apply (hid.of_le (by exact_mod_cast hj)))).contDiffAt (hsopen.mem_nhds hxs))
  have : (fun y => t • B (G (t • y)) y) = fun y => t • B (G (m y)) y := by
    funext y; rw [hmx]
  rw [this, iteratedFDeriv_const_smul_apply' hcs]
  refine (norm_smul _ _).trans_le ?_
  have ht1 : ‖t‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
  have hnn : 0 ≤ ‖iteratedFDeriv ℝ j (fun y => B (G (m y)) y) x‖ := norm_nonneg _
  calc ‖t‖ * ‖iteratedFDeriv ℝ j (fun y => B (G (m y)) y) x‖ ≤ 1 * ‖iteratedFDeriv ℝ j (fun y => B (G (m y)) y) x‖ :=
        mul_le_mul_of_nonneg_right ht1 hnn
    _ ≤ _ := by rw [one_mul]; exact hbil'

/-- **Jets of the radial integral.** -/
theorem abt_beta_jets (B : X →L[ℝ] E →L[ℝ] Y) (hB : ∀ A x, ‖B A x‖ ≤ ‖A‖ * ‖x‖) {U : Set E} (hU : IsOpen U)
    (hstar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U)
    {r : ℝ} (hr : ∀ x ∈ U, ‖x‖ ≤ r) {G : E → X} {n : ℕ} (hG : ContDiffOn ℝ n G U)
    {g : ℕ → ℝ} (hg : ∀ x ∈ U, ∀ i ≤ n, ‖iteratedFDeriv ℝ i G x‖ ≤ g i) :
    ContDiffOn ℝ n (abtBeta B G) U ∧
      ∀ j ≤ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ j (abtBeta B G) x‖ ≤ r * g j + j * g (j - 1) := by
  have hK : ∀ m : ℕ, m ≤ n → ContDiffOn ℝ m (Function.uncurry fun (x : E) (t : ℝ) => t • B (G (t • x)) x)
      (U ×ˢ uIcc (0 : ℝ) 1) := by
    intro m hm
    have hmaps : Set.MapsTo (fun p : E × ℝ => p.2 • p.1) (U ×ˢ uIcc (0 : ℝ) 1) U := by
      intro p hp
      rw [uIcc_of_le zero_le_one] at hp
      exact hstar p.1 hp.1 p.2 hp.2
    have h1 : ContDiffOn ℝ m (fun p : E × ℝ => G (p.2 • p.1)) (U ×ˢ uIcc (0 : ℝ) 1) :=
      ((hG.of_le (by exact_mod_cast hm)).comp (contDiff_snd.smul contDiff_fst).contDiffOn hmaps)
    have h2 : ContDiffOn ℝ m (fun p : E × ℝ => B (G (p.2 • p.1)) p.1) (U ×ˢ uIcc (0 : ℝ) 1) :=
      (B.contDiff.comp_contDiffOn h1).clm_apply contDiff_fst.contDiffOn
    exact contDiff_snd.contDiffOn.smul h2
  refine ⟨?_, fun j hj x hx => ?_⟩
  · exact ContDiffOn.parametric_intervalIntegral (μ := MeasureTheory.volume) hU (hK n le_rfl)
  · refine abt_int_bound hU j Y (fun x t => t • B (G (t • x)) x) _ (hK j hj) (fun y hy t ht => ?_) x hx
    exact abt_pointwise B hB hU hstar hr hG hg hj ht hy

end generic

end Approx
end EinsteinSmallDiameter
