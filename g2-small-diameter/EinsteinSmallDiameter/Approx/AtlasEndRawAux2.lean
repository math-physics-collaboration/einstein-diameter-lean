import EinsteinSmallDiameter.Approx.AtlasEndRawAux1

/-!
# Derivative bounds of the unwrapped end chart map `ghF`

`ghF w = e^{i(ψ₀+κw⁰)/4}·hopf(x₀ + κ·(w¹,w²,w³))`, `κ = s/(8g_s) ≤ |x₀|/8`, on `‖w‖ ≤ 1`, `k ≤ 4`.
**Exponents** (checked by hand and by the homogeneity of `hopf`: `hopf(λx) = √λ hopf(x)`; the guess
`|D^k ghF| ≤ Cκ^k|x₀|^{1/2−k}` is FALSE in the circle direction, where `∂_{w⁰} ghF = (iκ/4) ghF` has size `κ|x₀|^{1/2}`):
* `ghF_iteratedFDeriv_leG`: `‖D^k ghF(w)‖ ≤ C κ^k |x₀|^{1/2}`.
* `ghF_iteratedFDeriv_apply_leG` (weighted, sharp): `‖D^k ghF(w)(v₁..v_k)‖ ≤ C κ^k |x₀|^{1/2} ∏ᵢ (|vᵢ⁰| + ‖ghX3 vᵢ‖/|x₀|)`,
  i.e. every `x`-direction gains `|x₀|^{-1}`, the circle direction does not.
`C` is an absolute constant (independent of `P, AH, north, x₀, ψ₀, s`).
-/

open scoped ContDiff Manifold
open Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel
open Models


/-- Two-scale version of `ghF`: `u ↦ e^{i(ψ₀+μu⁰)/4}·hopf(x₀ + λ·ghX3 u)`. -/
noncomputable def ghFgG (north : Bool) (x₀ : E3) (ψ₀ μ lam : ℝ) (u : E4) : C2 :=
  Complex.exp (Complex.I * (((ψ₀ + μ * u.ofLp 0) / 4 : ℝ) : ℂ)) • ghHopf north (x₀ + lam • ghX3 u)

theorem u1_ghF_eq_ghFgG (P : Params) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) :
    ghF P north x₀ ψ₀ s = ghFgG north x₀ ψ₀ (ghκ P s) (ghκ P s) := rfl

theorem u1_hopf_smulG (north : Bool) (r : ℝ) (hr : 0 < r) (y : E3) :
    ghHopf north (r • y) = (Real.sqrt r) • ghHopf north y := by
  have hn : ‖r • y‖ = r * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hc : ∀ i, (r • y) i = r * y i := fun i => by simp
  have hs : (r : ℂ) = (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
  have hs0 : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hr).ne'
  have key : ∀ (c a : ℂ), (r : ℂ) * c / (2 * ((Real.sqrt r : ℂ) * a)) = (Real.sqrt r : ℂ) * (c / (2 * a)) := by
    intro c a
    rw [hs, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
    have : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)⁻¹ = (Real.sqrt r : ℂ) := by
      field_simp
    linear_combination (c * (2⁻¹ * a⁻¹)) * this
  cases north
  · unfold ghHopf
    simp only [Bool.false_eq_true, if_false, hn, hc]
    have e1 : (r * ‖y‖ - r * y 2) / 2 = r * ((‖y‖ - y 2) / 2) := by ring
    rw [e1, Real.sqrt_mul hr.le]
    have e2 : (⟨r * y 0, -(r * y 1)⟩ : ℂ) = (r : ℂ) * (⟨y 0, -y 1⟩ : ℂ) := by
      apply Complex.ext <;> simp
    simp only [Prod.smul_mk, Complex.real_smul]
    refine Prod.ext ?_ ?_
    · simp only
      rw [e2]
      push_cast
      exact key _ _
    · simp only; push_cast; rfl
  · unfold ghHopf
    simp only [if_true, hn, hc]
    have e1 : (r * ‖y‖ + r * y 2) / 2 = r * ((‖y‖ + y 2) / 2) := by ring
    rw [e1, Real.sqrt_mul hr.le]
    simp only [Prod.smul_mk, Complex.real_smul]
    refine Prod.ext ?_ ?_
    · simp only; push_cast; rfl
    · simp only
      have e3 : (⟨r * y 0, r * y 1⟩ : ℂ) = (r : ℂ) * (⟨y 0, y 1⟩ : ℂ) := by
        apply Complex.ext <;> simp
      rw [e3]
      push_cast
      exact key _ _



theorem u1_iteratedDeriv_EphG (ψ₀ : ℝ) (i : ℕ) :
    iteratedDeriv i (fun t : ℝ => Complex.exp (Complex.I * (((ψ₀ + t) / 4 : ℝ) : ℂ))) =
      fun t => (Complex.I / 4) ^ i * Complex.exp (Complex.I * (((ψ₀ + t) / 4 : ℝ) : ℂ)) := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h1 : HasDerivAt (fun t : ℝ => (ψ₀ + t) / 4) (1 / 4) t := ((hasDerivAt_id t).const_add ψ₀).div_const 4
    have h2 := ((h1.ofReal_comp.const_mul Complex.I).cexp).const_mul ((Complex.I / 4) ^ n)
    rw [h2.deriv]
    push_cast
    ring

theorem u1_norm_EphG (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

theorem u1_contDiff_EphG (ψ₀ : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (Complex.I * (((ψ₀ + t) / 4 : ℝ) : ℂ))) := by
  apply Complex.contDiff_exp.comp
  apply contDiff_const.mul
  exact Complex.ofRealCLM.contDiff.comp ((contDiff_const.add contDiff_id).div_const 4)

theorem u1_norm_iteratedFDeriv_EphG (ψ₀ : ℝ) (i : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ i (fun t : ℝ => Complex.exp (Complex.I * (((ψ₀ + t) / 4 : ℝ) : ℂ))) t‖ = (1 / 4) ^ i := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, u1_iteratedDeriv_EphG]
  simp only [norm_mul, norm_pow, u1_norm_EphG, mul_one]
  simp

theorem u1_abs_coord4G (u : E4) (i : Fin 4) : |u.ofLp i| ≤ ‖u‖ := by
  have h := PiLp.norm_apply_le (show EuclideanSpace ℝ (Fin 4) from u) i
  rw [Real.norm_eq_abs] at h
  convert h using 1
  rfl

theorem u1_norm_iteratedFDeriv_phaseG (ψ₀ μ : ℝ) (hμ : 0 ≤ μ) (i : ℕ) (u : E4) :
    ‖iteratedFDeriv ℝ i (fun u : E4 => Complex.exp (Complex.I * (((ψ₀ + μ * u.ofLp 0) / 4 : ℝ) : ℂ))) u‖
      ≤ (μ / 4) ^ i := by
  let ℓ : E4 →L[ℝ] ℝ := μ • (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
  have hℓ : ∀ u : E4, ℓ u = μ * u.ofLp 0 := fun u => rfl
  have hn : ‖ℓ‖ ≤ μ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hμ (fun u => ?_)
    rw [hℓ, Real.norm_eq_abs, abs_mul, abs_of_nonneg hμ]
    exact mul_le_mul_of_nonneg_left (u1_abs_coord4G u 0) hμ
  have e : (fun u : E4 => Complex.exp (Complex.I * (((ψ₀ + μ * u.ofLp 0) / 4 : ℝ) : ℂ))) =
      (fun t : ℝ => Complex.exp (Complex.I * (((ψ₀ + t) / 4 : ℝ) : ℂ))) ∘ ℓ := by
    funext u; simp [hℓ]
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right ℓ (u1_contDiff_EphG ψ₀) u (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [u1_norm_iteratedFDeriv_EphG]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc (1 / 4 : ℝ) ^ i * ‖ℓ‖ ^ i ≤ (1 / 4) ^ i * μ ^ i := by gcongr
    _ = (μ / 4) ^ i := by rw [← mul_pow]; ring_nf

/-- The compact set of directions of the chart region (rescaled to `|x₀| = 1`). -/
def u1KG (north : Bool) : Set E3 :=
  {y | 7 / 8 ≤ ‖y‖ ∧ ‖y‖ ≤ 9 / 8 ∧ (if north then 1 / 4 ≤ ‖y‖ + y 2 else 1 / 4 ≤ ‖y‖ - y 2)}

def u1VG (north : Bool) : Set E3 :=
  {y | if north then 0 < ‖y‖ + y 2 else 0 < ‖y‖ - y 2}

theorem u1V_openG (north : Bool) : IsOpen (u1VG north) := by
  have h2 : Continuous (fun y : E3 => y 2) := (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous
  cases north
  · simp only [u1VG, Bool.false_eq_true, if_false]
    exact isOpen_lt continuous_const (continuous_norm.sub h2)
  · simp only [u1VG, if_true]
    exact isOpen_lt continuous_const (continuous_norm.add h2)

theorem u1K_compactG (north : Bool) : IsCompact (u1KG north) := by
  have h2 : Continuous (fun y : E3 => y 2) := (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · cases north
    · simp only [u1KG, Bool.false_eq_true, if_false, setOf_and]
      exact (isClosed_le continuous_const continuous_norm).inter
        ((isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const (continuous_norm.sub h2)))
    · simp only [u1KG, if_true, setOf_and]
      exact (isClosed_le continuous_const continuous_norm).inter
        ((isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const (continuous_norm.add h2)))
  · refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := 9 / 8)).subset ?_
    intro y hy
    simpa using hy.2.1

theorem u1K_sub_VG (north : Bool) : u1KG north ⊆ u1VG north := by
  intro y hy
  have := hy.2.2
  cases north
  · simp only [u1VG, Bool.false_eq_true, if_false, mem_setOf_eq] at this ⊢; linarith
  · simp only [u1VG, if_true, mem_setOf_eq] at this ⊢; linarith

theorem u1_hopf_contDiffOnG (north : Bool) : ContDiffOn ℝ ∞ (ghHopf north) (u1VG north) :=
  fun y hy => (u1_contDiffAt_hopfG north y hy).contDiffWithinAt

theorem u1_hopf_bound_nbG (north : Bool) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ u1KG north, ‖iteratedFDeriv ℝ k (ghHopf north) y‖ ≤ C := by
  have hc : ContinuousOn (iteratedFDeriv ℝ k (ghHopf north)) (u1VG north) := by
    have := (u1_hopf_contDiffOnG north).continuousOn_iteratedFDerivWithin (m := k) (by simp)
      (u1V_openG north).uniqueDiffOn
    exact this.congr (iteratedFDerivWithin_of_isOpen k (u1V_openG north)).symm
  obtain ⟨C, hC⟩ := (u1K_compactG north).exists_bound_of_continuousOn (hc.mono (u1K_sub_VG north))
  exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩

theorem u1_hopf_boundG (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (north : Bool) (y : E3), y ∈ u1KG north → ‖iteratedFDeriv ℝ k (ghHopf north) y‖ ≤ C := by
  obtain ⟨C1, h1, hC1⟩ := u1_hopf_bound_nbG true k
  obtain ⟨C2, h2, hC2⟩ := u1_hopf_bound_nbG false k
  refine ⟨max C1 C2, le_max_of_le_left h1, fun north y hy => ?_⟩
  cases north
  · exact (hC2 y hy).trans (le_max_right _ _)
  · exact (hC1 y hy).trans (le_max_left _ _)



theorem u1_nat_le_inftyG (j : ℕ) : ((j : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top

theorem u1_ghX3_opNorm_leG : ‖ghX3‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w => by simpa using u1_ghX3_norm_leG w)

theorem u1_G0G : ∃ C : ℝ, 0 ≤ C ∧ ∀ (north : Bool) (x₀ : E3), ‖x₀‖ = 1 →
    (1 / 2 ≤ 1 + (if north then x₀ 2 else -x₀ 2)) → ∀ (ψ₀ μ lam : ℝ), 0 ≤ μ → 0 ≤ lam → ∀ u : E4,
    lam * ‖ghX3 u‖ ≤ 1 / 8 → ∀ k : ℕ, k ≤ 4 →
    ‖iteratedFDeriv ℝ k (ghFgG north x₀ ψ₀ μ lam) u‖ ≤
      C * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (μ / 4) ^ i * lam ^ (k - i) := by
  choose C hC0 hC using u1_hopf_boundG
  refine ⟨∑ j ∈ Finset.range 5, C j, Finset.sum_nonneg (fun j _ => hC0 j), ?_⟩
  intro north x₀ hx1 hx0 ψ₀ μ lam hμ hlam u hu k hk
  have hCj : ∀ j, j ≤ 4 → C j ≤ ∑ j ∈ Finset.range 5, C j := fun j hj =>
    Finset.single_le_sum (f := C) (fun i _ => hC0 i) (Finset.mem_range.2 (by omega))
  set L : E4 →L[ℝ] E3 := lam • ghX3 with hL
  have hLu : ∀ u, L u = lam • ghX3 u := fun u => rfl
  have hLn : ‖L‖ ≤ lam := by
    calc ‖L‖ ≤ ‖lam‖ * ‖ghX3‖ := by rw [hL]; exact norm_smul_le lam (ghX3 : E4 →L[ℝ] E3)
      _ ≤ lam * 1 := by rw [Real.norm_of_nonneg hlam]; exact mul_le_mul_of_nonneg_left u1_ghX3_opNorm_leG hlam
      _ = lam := mul_one _
  -- the region
  have hreg : ∀ u : E4, lam * ‖ghX3 u‖ ≤ 1 / 8 → x₀ + L u ∈ u1KG north := by
    intro u hu
    have hd : ‖(x₀ + L u) - x₀‖ ≤ ‖x₀‖ / 8 := by
      rw [add_sub_cancel_left, hLu, norm_smul, Real.norm_of_nonneg hlam, hx1]; linarith
    obtain ⟨r1, r2, r3⟩ := u1_regionG north x₀ _ (by rw [hx1]; exact hx0) hd
    rw [hx1] at r1 r2 r3
    exact ⟨by linarith, by linarith, by split_ifs at r3 ⊢ <;> linarith⟩
  set U : Set E4 := {u | x₀ + L u ∈ u1VG north} with hUdef
  have hUo : IsOpen U := (u1V_openG north).preimage (continuous_const.add L.continuous)
  have huU : u ∈ U := u1K_sub_VG north (hreg u hu)
  set fe : E4 → ℂ := fun u => Complex.exp (Complex.I * (((ψ₀ + μ * u.ofLp 0) / 4 : ℝ) : ℂ)) with hfe
  set g : E4 → C2 := fun u => ghHopf north (x₀ + L u) with hg
  have hfeC : ContDiff ℝ ∞ fe := by
    apply Complex.contDiff_exp.comp
    apply contDiff_const.mul
    apply Complex.ofRealCLM.contDiff.comp
    exact (contDiff_const.add (contDiff_const.mul (u1_contDiff_coord4G 0))).div_const 4
  have hgC : ContDiffOn ℝ ∞ g U := by
    refine (u1_hopf_contDiffOnG north).comp (contDiffOn_const.add L.contDiff.contDiffOn) (fun v hv => hv)
  have hF : ghFgG north x₀ ψ₀ μ lam = fun u => (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] C2 →L[ℝ] C2) (fe u) (g u) := by
    funext u; rfl
  have hB : ‖(ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] C2 →L[ℝ] C2)‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  have key := (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] C2 →L[ℝ] C2).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    (N := ∞) (n := k) hfeC.contDiffOn hgC hUo.uniqueDiffOn huU (by exact_mod_cast le_top) hB
  rw [← hF, iteratedFDerivWithin_of_isOpen k hUo huU] at key
  refine key.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
  -- derivative of fe
  have h1 : ‖iteratedFDerivWithin ℝ i fe U u‖ ≤ (μ / 4) ^ i := by
    rw [iteratedFDerivWithin_of_isOpen i hUo huU]
    exact u1_norm_iteratedFDeriv_phaseG ψ₀ μ hμ i u
  -- derivative of g
  have h2 : ‖iteratedFDerivWithin ℝ (k - i) g U u‖ ≤ (∑ j ∈ Finset.range 5, C j) * lam ^ (k - i) := by
    rw [iteratedFDerivWithin_of_isOpen (k - i) hUo huU]
    set V₀ : Set E3 := {z | x₀ + z ∈ u1VG north} with hV0
    have hV0o : IsOpen V₀ := (u1V_openG north).preimage (continuous_const.add continuous_id)
    have hh0 : ContDiffOn ℝ ∞ (fun z : E3 => ghHopf north (x₀ + z)) V₀ :=
      (u1_hopf_contDiffOnG north).comp (contDiffOn_const.add contDiffOn_id) (fun v hv => hv)
    have hpre : L ⁻¹' V₀ = U := rfl
    have hc := L.iteratedFDerivWithin_comp_right (f := fun z : E3 => ghHopf north (x₀ + z)) (s := V₀) (n := ∞)
      hh0 hV0o.uniqueDiffOn (by rw [hpre]; exact hUo.uniqueDiffOn) (x := u) huU (i := k - i)
      (u1_nat_le_inftyG (k - i))
    rw [hpre] at hc
    rw [iteratedFDerivWithin_of_isOpen (k - i) hUo huU] at hc
    have hg' : g = (fun z : E3 => ghHopf north (x₀ + z)) ∘ L := rfl
    rw [hg', hc, iteratedFDerivWithin_of_isOpen (k - i) hV0o (show L u ∈ V₀ from huU)]
    rw [iteratedFDeriv_comp_add_left]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hb := hC (k - i) north (x₀ + L u) (hreg u hu)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hb2 := (hb).trans (hCj _ (by omega))
    exact mul_le_mul hb2 (pow_le_pow_left₀ (norm_nonneg _) hLn _) (by positivity)
      (Finset.sum_nonneg (fun j _ => hC0 j))
  have hmul : (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i fe U u‖ * ‖iteratedFDerivWithin ℝ (k - i) g U u‖
      ≤ (k.choose i : ℝ) * (μ / 4) ^ i * ((∑ j ∈ Finset.range 5, C j) * lam ^ (k - i)) := by
    gcongr
  have heq : (k.choose i : ℝ) * (μ / 4) ^ i * ((∑ j ∈ Finset.range 5, C j) * lam ^ (k - i)) =
      (∑ j ∈ Finset.range 5, C j) * ((k.choose i : ℝ) * (μ / 4) ^ i * lam ^ (k - i)) := by ring
  rw [heq] at hmul
  exact hmul



theorem u1_contDiffAt_ghFgG (north : Bool) (x₀ : E3) (ψ₀ μ lam : ℝ) (u : E4)
    (h : if north then 0 < ‖x₀ + lam • ghX3 u‖ + (x₀ + lam • ghX3 u) 2
      else 0 < ‖x₀ + lam • ghX3 u‖ - (x₀ + lam • ghX3 u) 2) :
    ContDiffAt ℝ ∞ (ghFgG north x₀ ψ₀ μ lam) u := by
  have hH : ContDiffAt ℝ ∞ (fun w : E4 => ghHopf north (x₀ + lam • ghX3 w)) u :=
    (u1_contDiffAt_hopfG north _ h).comp u
      ((contDiffAt_const.add ((ghX3.contDiff.const_smul lam).contDiffAt)))
  have hp : ContDiff ℝ ∞ (fun w : E4 => Complex.exp (Complex.I * (((ψ₀ + μ * w.ofLp 0) / 4 : ℝ) : ℂ))) := by
    apply Complex.contDiff_exp.comp
    apply contDiff_const.mul
    apply Complex.ofRealCLM.contDiff.comp
    exact (contDiff_const.add (contDiff_const.mul (u1_contDiff_coord4G 0))).div_const 4
  exact hp.contDiffAt.smul hH

theorem u1_ghFg_scaleG (north : Bool) (x₀ : E3) (r : ℝ) (hr : 0 < r) (ψ₀ μ lam : ℝ) :
    ghFgG north x₀ ψ₀ μ lam = fun u => (Real.sqrt r) • ghFgG north (r⁻¹ • x₀) ψ₀ μ (lam / r) u := by
  funext u
  unfold ghFgG
  have e : x₀ + lam • ghX3 u = r • (r⁻¹ • x₀ + (lam / r) • ghX3 u) := by
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, mul_div_cancel₀ _ hr.ne']
  rw [e, u1_hopf_smulG north r hr, smul_comm]

theorem u1_GscaledG : ∃ C : ℝ, 0 ≤ C ∧ ∀ (north : Bool) (x₀ : E3), 0 < ‖x₀‖ →
    (‖x₀‖ / 2 ≤ ‖x₀‖ + (if north then x₀ 2 else -x₀ 2)) → ∀ (ψ₀ μ lam : ℝ), 0 ≤ μ → 0 ≤ lam → ∀ u : E4,
    lam * ‖ghX3 u‖ ≤ ‖x₀‖ / 8 → ∀ k : ℕ, k ≤ 4 →
    ‖iteratedFDeriv ℝ k (ghFgG north x₀ ψ₀ μ lam) u‖ ≤
      C * Real.sqrt ‖x₀‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (μ / 4) ^ i * (lam / ‖x₀‖) ^ (k - i) := by
  obtain ⟨C, hC0, hC⟩ := u1_G0G
  refine ⟨C, hC0, ?_⟩
  intro north x₀ hr hx0 ψ₀ μ lam hμ hlam u hu k hk
  set r := ‖x₀‖ with hrdef
  have hx1 : ‖r⁻¹ • x₀‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
  have hx0' : (1 / 2 ≤ 1 + (if north then (r⁻¹ • x₀) 2 else -(r⁻¹ • x₀) 2)) := by
    have : (r⁻¹ • x₀) 2 = r⁻¹ * x₀ 2 := by simp
    rw [this]
    have hri : 0 < r⁻¹ := inv_pos.2 hr
    have hm : r⁻¹ * (r / 2) ≤ r⁻¹ * (r + (if north then x₀ 2 else -x₀ 2)) := mul_le_mul_of_nonneg_left hx0 hri.le
    have e1 : r⁻¹ * (r / 2) = 1 / 2 := by field_simp
    have e2 : r⁻¹ * (r + (if north then x₀ 2 else -x₀ 2)) = 1 + (if north then r⁻¹ * x₀ 2 else -(r⁻¹ * x₀ 2)) := by
      split_ifs <;> field_simp
    rw [e1, e2] at hm; exact hm
  have hlam' : 0 ≤ lam / r := div_nonneg hlam hr.le
  have hu' : lam / r * ‖ghX3 u‖ ≤ 1 / 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]; linarith
  have hreg : if north then 0 < ‖r⁻¹ • x₀ + (lam / r) • ghX3 u‖ + (r⁻¹ • x₀ + (lam / r) • ghX3 u) 2
      else 0 < ‖r⁻¹ • x₀ + (lam / r) • ghX3 u‖ - (r⁻¹ • x₀ + (lam / r) • ghX3 u) 2 := by
    have hd : ‖(r⁻¹ • x₀ + (lam / r) • ghX3 u) - r⁻¹ • x₀‖ ≤ ‖r⁻¹ • x₀‖ / 8 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hlam', hx1]; linarith
    obtain ⟨r1, r2, r3⟩ := u1_regionG north (r⁻¹ • x₀) _ (by rw [hx1]; exact hx0') hd
    rw [hx1] at r1 r2 r3
    split_ifs at r3 ⊢ <;> linarith
  have hsm := u1_contDiffAt_ghFgG north (r⁻¹ • x₀) ψ₀ μ (lam / r) u hreg
  rw [u1_ghFg_scaleG north x₀ r hr, iteratedFDeriv_const_smul_apply' (hsm.of_le (u1_nat_le_inftyG k)), norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg r)]
  have := hC north (r⁻¹ • x₀) hx1 hx0' ψ₀ μ (lam / r) hμ hlam' u hu' k hk
  calc Real.sqrt r * ‖iteratedFDeriv ℝ k (ghFgG north (r⁻¹ • x₀) ψ₀ μ (lam / r)) u‖
      ≤ Real.sqrt r * (C * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (μ / 4) ^ i * (lam / r) ^ (k - i)) := by
        gcongr
    _ = C * Real.sqrt r * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (μ / 4) ^ i * (lam / r) ^ (k - i) := by ring



theorem u1_sum_boundG (κ r : ℝ) (hκ : 0 ≤ κ) (hr : 1 ≤ r) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (κ / 4) ^ i * (κ / r) ^ (k - i) ≤ 2 ^ k * κ ^ k := by
  have hr0 : 0 < r := by linarith
  have h1 : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (κ / 4) ^ i * (κ / r) ^ (k - i) ≤
      (k.choose i : ℝ) * κ ^ k := by
    intro i hi
    have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
    have a1 : (κ / 4) ^ i ≤ κ ^ i := pow_le_pow_left₀ (by positivity) (by linarith) i
    have a2 : (κ / r) ^ (k - i) ≤ κ ^ (k - i) :=
      pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ hr0]; nlinarith) _
    calc (k.choose i : ℝ) * (κ / 4) ^ i * (κ / r) ^ (k - i)
        ≤ (k.choose i : ℝ) * κ ^ i * κ ^ (k - i) := by gcongr
      _ = (k.choose i : ℝ) * κ ^ k := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi']
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  have : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by exact_mod_cast Nat.sum_range_choose k
  rw [this]

theorem ghF_iteratedFDeriv_leG : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtG P AH north x₀ s hi → ∀ k : ℕ, k ≤ 4 → ∀ w : E4, ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (ghF P north x₀ ψ₀ s) w‖ ≤ C * ghκ P s ^ k * ‖x₀‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := u1_GscaledG
  refine ⟨16 * C, by positivity, ?_⟩
  intro P AH north x₀ ψ₀ s hi h k hk w hw
  have hR := AH.two_lt_R₁
  have hr : 1 ≤ ‖x₀‖ := by have := h.2.1; linarith
  have hκ0 : 0 ≤ ghκ P s := by have := P.gs_pos; have := h.1; unfold ghκ; positivity
  have hd := u1_ball_ptG P AH north x₀ ψ₀ s hi h w hw
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hκ0] at hd
  rw [u1_ghF_eq_ghFgG]
  have := hC north x₀ (by linarith) h.2.2.2.2 ψ₀ (ghκ P s) (ghκ P s) hκ0 hκ0 w hd k hk
  refine this.trans ?_
  have hs := u1_sum_boundG (ghκ P s) ‖x₀‖ hκ0 hr k
  rw [← Real.sqrt_eq_rpow]
  have h2k : (2 : ℝ) ^ k ≤ 16 := by
    calc (2 : ℝ) ^ k ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hk
      _ = 16 := by norm_num
  have hsq := Real.sqrt_nonneg ‖x₀‖
  calc C * Real.sqrt ‖x₀‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (ghκ P s / 4) ^ i * (ghκ P s / ‖x₀‖) ^ (k - i)
      ≤ C * Real.sqrt ‖x₀‖ * (2 ^ k * ghκ P s ^ k) := by gcongr
    _ ≤ C * Real.sqrt ‖x₀‖ * (16 * ghκ P s ^ k) := by gcongr
    _ = 16 * C * ghκ P s ^ k * Real.sqrt ‖x₀‖ := by ring



/-- `u ↦ (u⁰, c u¹, c u², c u³)`: dilation of the `x`-directions by `c` (weights of the derivative bound). -/
theorem u1_E4_addG (x y : E4) (i : Fin 4) : (x + y).ofLp i = x.ofLp i + y.ofLp i := rfl

/-- `u ↦ (u⁰, c u¹, c u², c u³)`: dilation of the `x`-directions by `c` (weights of the derivative bound). -/
noncomputable def u1TG (c : ℝ) : E4 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (WithLp.toLp 2 ![u.ofLp 0, c * u.ofLp 1, c * u.ofLp 2, c * u.ofLp 3] : EuclideanSpace ℝ (Fin 4))
      map_add' := fun x y ↦ by
        refine PiLp.ext (p := 2) (fun i => ?_)
        fin_cases i
        · rfl
        · show c * (x.ofLp 1 + y.ofLp 1) = c * x.ofLp 1 + c * y.ofLp 1
          ring
        · show c * (x.ofLp 2 + y.ofLp 2) = c * x.ofLp 2 + c * y.ofLp 2
          ring
        · show c * (x.ofLp 3 + y.ofLp 3) = c * x.ofLp 3 + c * y.ofLp 3
          ring
      map_smul' := fun a x ↦ by
        refine PiLp.ext (p := 2) (fun i => ?_)
        fin_cases i
        · rfl
        · show c * (a * x.ofLp 1) = a * (c * x.ofLp 1)
          ring
        · show c * (a * x.ofLp 2) = a * (c * x.ofLp 2)
          ring
        · show c * (a * x.ofLp 3) = a * (c * x.ofLp 3)
          ring }

theorem u1T_apply0G (c : ℝ) (u : E4) : (u1TG c u).ofLp 0 = u.ofLp 0 := rfl
theorem u1T_apply1G (c : ℝ) (u : E4) : (u1TG c u).ofLp 1 = c * u.ofLp 1 := rfl
theorem u1T_apply2G (c : ℝ) (u : E4) : (u1TG c u).ofLp 2 = c * u.ofLp 2 := rfl
theorem u1T_apply3G (c : ℝ) (u : E4) : (u1TG c u).ofLp 3 = c * u.ofLp 3 := rfl

theorem u1T_ghX3G (c : ℝ) (u : E4) : ghX3 (u1TG c u) = c • ghX3 u := by
  refine PiLp.ext (p := 2) (fun i => ?_)
  fin_cases i <;> rfl

theorem u1T_compG (a b : ℝ) (u : E4) : u1TG a (u1TG b u) = u1TG (a * b) u := by
  refine PiLp.ext (p := 2) (fun i => ?_)
  fin_cases i
  · rfl
  · show a * (b * u.ofLp 1) = a * b * u.ofLp 1
    ring
  · show a * (b * u.ofLp 2) = a * b * u.ofLp 2
    ring
  · show a * (b * u.ofLp 3) = a * b * u.ofLp 3
    ring

theorem u1T_oneG (u : E4) : u1TG 1 u = u := by
  refine PiLp.ext (p := 2) (fun i => ?_)
  fin_cases i
  · rfl
  · show 1 * u.ofLp 1 = u.ofLp 1
    ring
  · show 1 * u.ofLp 2 = u.ofLp 2
    ring
  · show 1 * u.ofLp 3 = u.ofLp 3
    ring

theorem u1T_norm_leG (c : ℝ) (u : E4) : ‖u1TG c u‖ ≤ |u.ofLp 0| + |c| * ‖ghX3 u‖ := by
  have h1 := prc_E4_norm_sq (u1TG c u)
  have h2 := u1_normsqG (ghX3 u)
  have e0G : (ghX3 u).ofLp 0 = u.ofLp 1 := rfl
  have e1 : (ghX3 u).ofLp 1 = u.ofLp 2 := rfl
  have e2 : (ghX3 u).ofLp 2 = u.ofLp 3 := rfl
  rw [e0G, e1, e2] at h2
  rw [u1T_apply0G, u1T_apply1G, u1T_apply2G, u1T_apply3G] at h1
  refine le_of_sq_le_sq ?_ (by positivity)
  have hn := norm_nonneg (ghX3 u)
  have : (|u.ofLp 0| + |c| * ‖ghX3 u‖) ^ 2 = u.ofLp 0 ^ 2 + c ^ 2 * ‖ghX3 u‖ ^ 2 + 2 * |u.ofLp 0| * (|c| * ‖ghX3 u‖) := by
    rw [add_sq, mul_pow, sq_abs, sq_abs]; ring
  rw [this, h1, h2]
  nlinarith [mul_nonneg (abs_nonneg (u.ofLp 0)) (mul_nonneg (abs_nonneg c) hn)]



theorem ghF_iteratedFDeriv_apply_leG : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool)
    (x₀ : E3) (ψ₀ s hi : ℝ), GHPtG P AH north x₀ s hi → ∀ k : ℕ, k ≤ 4 → ∀ w : E4, ‖w‖ ≤ 1 → ∀ v : Fin k → E4,
      ‖iteratedFDeriv ℝ k (ghF P north x₀ ψ₀ s) w v‖ ≤
        C * ghκ P s ^ k * ‖x₀‖ ^ (1 / 2 : ℝ) * ∏ i, (|(v i).ofLp 0| + ‖ghX3 (v i)‖ / ‖x₀‖) := by
  obtain ⟨C, hC0, hC⟩ := u1_GscaledG
  refine ⟨16 * C, by positivity, ?_⟩
  intro P AH north x₀ ψ₀ s hi h k hk w hw v
  have hR := AH.two_lt_R₁
  have hr1 : 1 ≤ ‖x₀‖ := by have := h.2.1; linarith
  set r := ‖x₀‖ with hrdef
  have hr : 0 < r := by linarith
  have hκ0' : 0 ≤ ghκ P s := by have := P.gs_pos; have := h.1; unfold ghκ; positivity
  set κ := ghκ P s with hκdef
  have hκ0 : 0 ≤ κ := hκ0'
  have hd := u1_ball_ptG P AH north x₀ ψ₀ s hi h w hw
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hκ0] at hd
  set T := u1TG r with hT
  set Ti := u1TG r⁻¹ with hTi
  have hTTi : ∀ u, T (Ti u) = u := fun u => by
    rw [hT, hTi, u1T_compG, mul_inv_cancel₀ hr.ne', u1T_oneG]
  set u := Ti w with hu
  set Ft := ghFgG north x₀ ψ₀ κ (κ * r) with hFt
  have hcomp : Ft = ghF P north x₀ ψ₀ s ∘ T := by
    funext u'
    simp only [hFt, Function.comp, ghF, ghFgG, ghZ, hT, u1T_apply0G, u1T_ghX3G, smul_smul]
    rfl
  -- region
  set W : Set E4 := {w' | x₀ + κ • ghX3 w' ∈ u1VG north} with hW
  have hWo : IsOpen W := (u1V_openG north).preimage (continuous_const.add (ghX3.continuous.const_smul κ))
  have hwW : w ∈ W := u1_hcG P AH north x₀ s hi h w hw
  have hsm : ContDiffOn ℝ ∞ (ghF P north x₀ ψ₀ s) W := fun w' hw' =>
    (u1_contDiffAt_ghFgG north x₀ ψ₀ κ κ w' hw').contDiffWithinAt
  have hTW : T ⁻¹' W = {u' | x₀ + (κ * r) • ghX3 u' ∈ u1VG north} := by
    ext u'; simp only [hW, mem_preimage, mem_setOf_eq, hT, u1T_ghX3G, smul_smul]
  have hTWo : IsOpen (T ⁻¹' W) := hWo.preimage T.continuous
  have huW : T u ∈ W := by rw [hu, hTTi]; exact hwW
  have hc := T.iteratedFDerivWithin_comp_right (f := ghF P north x₀ ψ₀ s) (s := W) (n := ∞) hsm
    hWo.uniqueDiffOn hTWo.uniqueDiffOn (x := u) huW (i := k) (u1_nat_le_inftyG k)
  rw [iteratedFDerivWithin_of_isOpen k hTWo (show u ∈ T ⁻¹' W from huW), ← hcomp,
    iteratedFDerivWithin_of_isOpen k hWo huW, hu, hTTi] at hc
  -- evaluate
  have hev : iteratedFDeriv ℝ k (ghF P north x₀ ψ₀ s) w v = iteratedFDeriv ℝ k Ft u (fun i => Ti (v i)) := by
    rw [hc]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hTTi]
  rw [hev]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  -- bound on ‖D^k Ft u‖
  have hgu : ‖ghX3 u‖ = r⁻¹ * ‖ghX3 w‖ := by
    rw [hu, hTi, u1T_ghX3G, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  have hcond : κ * r * ‖ghX3 u‖ ≤ r / 8 := by
    rw [hgu]
    have : κ * r * (r⁻¹ * ‖ghX3 w‖) = κ * ‖ghX3 w‖ := by field_simp
    rw [this]; exact hd
  have hG := hC north x₀ hr h.2.2.2.2 ψ₀ κ (κ * r) hκ0 (by positivity) u hcond k hk
  rw [mul_div_cancel_right₀ _ hr.ne'] at hG
  have hs := u1_sum_boundG κ 1 hκ0 le_rfl k
  simp only [div_one] at hs
  have h2k : (2 : ℝ) ^ k ≤ 16 := by
    calc (2 : ℝ) ^ k ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hk
      _ = 16 := by norm_num
  have hsq := Real.sqrt_nonneg r
  have hD : ‖iteratedFDeriv ℝ k Ft u‖ ≤ 16 * C * κ ^ k * Real.sqrt r := by
    refine hG.trans ?_
    calc C * Real.sqrt r * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (κ / 4) ^ i * κ ^ (k - i)
        ≤ C * Real.sqrt r * (2 ^ k * κ ^ k) := by gcongr
      _ ≤ C * Real.sqrt r * (16 * κ ^ k) := by gcongr
      _ = 16 * C * κ ^ k * Real.sqrt r := by ring
  have hprod : ∏ i, ‖Ti (v i)‖ ≤ ∏ i, (|(v i).ofLp 0| + ‖ghX3 (v i)‖ / r) := by
    gcongr with i _
    refine (u1T_norm_leG _ _).trans ?_
    rw [abs_of_nonneg (inv_nonneg.2 hr.le), div_eq_inv_mul]
  rw [← Real.sqrt_eq_rpow]
  calc ‖iteratedFDeriv ℝ k Ft u‖ * ∏ i, ‖Ti (v i)‖
      ≤ (16 * C * κ ^ k * Real.sqrt r) * ∏ i, (|(v i).ofLp 0| + ‖ghX3 (v i)‖ / r) := by
        apply mul_le_mul hD hprod (Finset.prod_nonneg (fun i _ => norm_nonneg _)) (by positivity)
    _ = _ := by ring


end Approx
end EinsteinSmallDiameter
