import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCutAux2
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs

/-!
# Composition with a step function

* `sblcx_ends_jets`: a smooth `h : ℝ → ℝ` constant outside `[a,b]` has globally bounded jets of order `≤ 4`;
* `sblcx_step_comp`: if `w` has derivatives of order `1..4` bounded by `σ` on an open set, then `h ∘ w` has derivatives
  of order `1..4` bounded by `K σ`, `K = K(C, B, σ)` (the smallness `σ` is kept: Leibniz on `d(h∘w) = h'(w) dw`);
* `Hn`: the profile of `χ_c`, `χ_c = Hn(g_s r_Y/r_c)`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace SblcAux

open Construction Existence Nil ShellReduceAux

/-- A smooth function constant outside `[a,b]` has bounded jets of order `≤ 4`. -/
theorem sblcx_ends_jets {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {a b : ℝ} (hab : a ≤ b)
    (h1 : ∀ x ≤ a, h x = h a) (h2 : ∀ x, b ≤ x → h x = h b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ 4, ∀ x : ℝ, ‖iteratedFDeriv ℝ i h x‖ ≤ C := by
  have hK : IsCompact (Icc a b) := isCompact_Icc
  have h1' : ∀ i : ℕ, ∃ M : ℝ, ∀ x ∈ Icc a b, ‖iteratedFDeriv ℝ i h x‖ ≤ M := fun i ↦
    hK.exists_bound_of_continuousOn
      ((hh.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn)
  choose M hM using h1'
  refine ⟨∑ i ∈ Finset.range 5, |M i|, Finset.sum_nonneg fun i _ ↦ abs_nonneg _, fun i hi x ↦ ?_⟩
  have hs : |M i| ≤ ∑ i ∈ Finset.range 5, |M i| :=
    Finset.single_le_sum (f := fun i ↦ |M i|) (fun j _ ↦ abs_nonneg _) (Finset.mem_range.2 (by omega))
  by_cases hx : x ∈ Icc a b
  · exact ((hM i x hx).trans (le_abs_self _)).trans hs
  · have hx' : x < a ∨ b < x := by
      by_contra hc
      push Not at hc
      exact hx ⟨hc.1, hc.2⟩
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      simp only [norm_iteratedFDeriv_zero]
      rcases hx' with hx' | hx'
      · rw [h1 x hx'.le]
        have := hM 0 a ⟨le_rfl, hab⟩
        simp only [norm_iteratedFDeriv_zero] at this
        exact (this.trans (le_abs_self _)).trans hs
      · rw [h2 x hx'.le]
        have := hM 0 b ⟨hab, le_rfl⟩
        simp only [norm_iteratedFDeriv_zero] at this
        exact (this.trans (le_abs_self _)).trans hs
    · have hz : iteratedFDeriv ℝ i h x = 0 := by
        rcases hx' with hx' | hx'
        · have hev : h =ᶠ[nhds x] fun _ ↦ h a := by
            filter_upwards [Iio_mem_nhds hx'] with y hy using h1 y hy.le
          rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_of_ne hpos.ne']; rfl
        · have hev : h =ᶠ[nhds x] fun _ ↦ h b := by
            filter_upwards [Ioi_mem_nhds hx'] with y hy using h2 y hy.le
          rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_of_ne hpos.ne']; rfl
      rw [hz, norm_zero]
      exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _

/-- The profile of `χ_c`: `χ_c = Hn (g_s r_Y / r_c)`; `0` on `(−∞, 1]`, `1` on `[3/2, ∞)`. -/
noncomputable def Hn (u : ℝ) : ℝ := Real.smoothTransition (2 * u - 2)

theorem Hn_contDiff : ContDiff ℝ ∞ Hn := by
  unfold Hn
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem Hn_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ 4, ∀ x : ℝ, ‖iteratedFDeriv ℝ i Hn x‖ ≤ C := by
  refine sblcx_ends_jets Hn_contDiff (a := 1) (b := 3 / 2) (by norm_num) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · unfold Hn
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith)]
  · unfold Hn
    rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith)]

theorem Hn_mem (u : ℝ) : 0 ≤ Hn u ∧ Hn u ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem T_jets4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ 4, ∀ x : ℝ, ‖iteratedFDeriv ℝ i T x‖ ≤ C := by
  refine sblcx_ends_jets T_contDiff (a := 1 / 16) (b := 1 / 4) (by norm_num) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [T_zero hx, T_zero le_rfl]
  · rw [T_one hx, T_one le_rfl]

/-- `χ_c = Hn (g_s r_Y / r_c)`. -/
theorem shellChi_eq_Hn (I : ConstructionInput) (q : CoreCover I.P I.AH) :
    shellChi I q = Hn (I.P.gs * I.AH.r q.1.2 / Scales.rc I.P) := by
  have hrc := sr_rc_pos I
  unfold shellChi cutPsi cutoff Hn
  have : 2 * (I.P.gs * I.AH.r q.1.2 / Scales.rc I.P) - 2 =
      1 + (I.P.gs * I.AH.r q.1.2 - Scales.rc I.P) / (3 * Scales.rc I.P / 2 - Scales.rc I.P) - 1 := by
    field_simp
    ring
  rw [this]
  ring

/-- Leibniz for a scalar times a vector valued function (no nested operator spaces). -/
theorem sblcx_JB_smul {n : ℕ} {s : Set E7} (hs : IsOpen s) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E7 → ℝ} {g : E7 → V} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hf : JB n s f c₁) (hg : JB n s g c₂) : JB n s (fun x ↦ f x • g x) (2 ^ n * c₁ * c₂) := by
  refine ⟨hf.1.smul hg.1, ?_⟩
  intro i hi x hx
  have h := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (𝕜' := ℝ) hf.1 hg.1 hs.uniqueDiffOn hx
    (n := i) (N := n) (by exact_mod_cast hi)
  rw [iteratedFDerivWithin_of_isOpen _ hs hx] at h
  refine h.trans ?_
  have hsum : ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ‖iteratedFDerivWithin ℝ k f s x‖ *
      ‖iteratedFDerivWithin ℝ (i - k) g s x‖ ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * c₁ * c₂ := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' : k ≤ i := by simpa [Nat.lt_succ_iff] using hk
    rw [iteratedFDerivWithin_of_isOpen _ hs hx, iteratedFDerivWithin_of_isOpen _ hs hx]
    have a1 := hf.2 k (hk'.trans hi) x hx
    have a2 := hg.2 (i - k) (by omega) x hx
    have : (0 : ℝ) ≤ i.choose k := Nat.cast_nonneg _
    gcongr
  have h2 : ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * c₁ * c₂ = 2 ^ i * c₁ * c₂ := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  have h3 : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
  have := hsum.trans h2.le
  have step : (2 : ℝ) ^ i * c₁ * c₂ ≤ 2 ^ n * c₁ * c₂ := by gcongr
  linarith

/-- **Composition with a step function.** -/
theorem sblcx_step_comp {W : Set E7} (hW : IsOpen W) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {C : ℝ}
    (hC : ∀ i ≤ 4, ∀ x, ‖iteratedFDeriv ℝ i h x‖ ≤ C) {w : E7 → ℝ} {B σ : ℝ}
    (hw4 : ContDiffOn ℝ 4 w W) (hw0 : ∀ v ∈ W, |w v| ≤ B)
    (hwi : ∀ v ∈ W, ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ‖iteratedFDeriv ℝ i w v‖ ≤ σ) :
    ∀ v ∈ W, ∀ m : ℕ, 1 ≤ m → m ≤ 4 →
      ‖iteratedFDeriv ℝ m (fun v ↦ h (w v)) v‖ ≤ 8 * (6 * C * (max (max B σ) 1) ^ 3) * σ := by
  intro v0 hv0 m hm1 hm4
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num) 0)
  have hσ0 : 0 ≤ σ := by
    exact (norm_nonneg _).trans (hwi v0 hv0 1 le_rfl (by norm_num))
  set d := max B σ with hd
  have hdw : JB 3 W w d := by
    refine ⟨hw4.of_le (by exact_mod_cast (by norm_num : (3 : ℕ) ≤ 4)), fun i hi v hv ↦ ?_⟩
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (hw0 v hv).trans (le_max_left _ _)
    · exact (hwi v hv i hpos (by omega)).trans (le_max_right _ _)
  have hfd : JB 3 W (fderiv ℝ w) σ := by
    refine ⟨hw4.fderiv_of_isOpen hW (m := 3) (by norm_num), fun i hi v hv ↦ ?_⟩
    rw [norm_iteratedFDeriv_fderiv]
    exact hwi v hv (i + 1) (by omega) (by omega)
  have hhd : ContDiffOn ℝ 3 (fderiv ℝ h) univ := by
    have : ContDiff ℝ 3 (fderiv ℝ h) := hh.fderiv_right (m := 3) (by norm_num)
    exact this.contDiffOn
  have hc : JB 3 W (fun v ↦ fderiv ℝ h (w v)) ((Nat.factorial 3 : ℝ) * C * (max d 1) ^ 3) :=
    JB.comp (n := 3) hW isOpen_univ hhd hdw (fun _ _ ↦ mem_univ _) hC0 (fun v _ i hi ↦ by
      rw [norm_iteratedFDeriv_fderiv]
      exact hC (i + 1) (by omega) _)
  have hc1 : 0 ≤ (Nat.factorial 3 : ℝ) * C * (max d 1) ^ 3 := by positivity
  set L : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) with hL
  have hLn : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f ↦ ?_)
    simp only [hL, ContinuousLinearMap.apply_apply, norm_one, mul_one]
    simpa using f.le_opNorm 1
  have hca := (hc.clm hW L).mono le_rfl (c' := (Nat.factorial 3 : ℝ) * C * (max d 1) ^ 3) (by
    calc ‖L‖ * ((Nat.factorial 3 : ℝ) * C * (max d 1) ^ 3) ≤ 1 * ((Nat.factorial 3 : ℝ) * C * (max d 1) ^ 3) := by
          gcongr
      _ = _ := one_mul _)
  have hprod := sblcx_JB_smul (n := 3) hW (V := E7 →L[ℝ] ℝ) hc1 hσ0 hca hfd
  have hsw : ∀ v ∈ W, fderiv ℝ (fun v ↦ h (w v)) v = (fderiv ℝ h (w v) 1) • fderiv ℝ w v := by
    intro v hv
    have hwd : DifferentiableAt ℝ w v :=
      ((hw4.contDiffAt (hW.mem_nhds hv)).differentiableAt (by norm_num))
    have hhd' : DifferentiableAt ℝ h (w v) := (hh.differentiable (by simp)) _
    rw [show (fun v ↦ h (w v)) = h ∘ w from rfl, fderiv_comp v hhd' hwd]
    ext u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have : fderiv ℝ w v u = fderiv ℝ w v u • (1 : ℝ) := by simp
    conv_lhs => rw [this]
    rw [map_smul, smul_eq_mul, mul_comm]
  have hfin : JB 3 W (fderiv ℝ (fun v ↦ h (w v)))
      (2 ^ 3 * ((Nat.factorial 3 : ℝ) * C * (max d 1) ^ 3) * σ) := by
    refine hprod.congr hW (fun v hv ↦ ?_)
    rw [hsw v hv]; rfl
  have := hfin.2 (m - 1) (by omega) v0 hv0
  rw [norm_iteratedFDeriv_fderiv, show m - 1 + 1 = m by omega] at this
  refine this.trans (le_of_eq ?_)
  have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hf3]
  ring

end SblcAux
end Approx
end EinsteinSmallDiameter
