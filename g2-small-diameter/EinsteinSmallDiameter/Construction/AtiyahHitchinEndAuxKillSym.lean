import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxLap
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAux
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Weighted symbol class on the end of `ℂ²` (helper file for the C³ bounds of `φ₁`)

`SymB n T w f`: `f` is `C^n` on `{T < |z|²}` and `‖D^k f(z)‖ ≤ C |z|^{w-k}` for `k ≤ n`. Closed under sums, bilinear products
(weights add), `fderivWithin` (weight `w - 1`), inverses of functions bounded below by `c |z|^w`; linear maps have weight `1`.
-/

open scoped ContDiff

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

/-- The open end `{T < |z|²}` of `ℂ²`. -/
def endU (T : ℝ) : Set C2 := {z | T < sqNorm z}

theorem endU_open (T : ℝ) : IsOpen (endU T) := isOpen_lt continuous_const sqNorm_cont

/-- `ρ = |z| = √(|z|²)`. -/
noncomputable def rho (z : C2) : ℝ := Real.sqrt (sqNorm z)

theorem rho_sq (z : C2) : rho z ^ 2 = sqNorm z := by
  unfold rho; exact Real.sq_sqrt (by unfold sqNorm; exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

theorem one_lt_rho {T : ℝ} (hT : 1 ≤ T) {z : C2} (hz : z ∈ endU T) : 1 < rho z := by
  have h : (1:ℝ) < sqNorm z := lt_of_le_of_lt hT hz
  unfold rho
  rw [show (1:ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) h

theorem rho_pos {T : ℝ} (hT : 1 ≤ T) {z : C2} (hz : z ∈ endU T) : 0 < rho z :=
  lt_trans one_pos (one_lt_rho hT hz)

theorem norm_le_rho (z : C2) : ‖z‖ ≤ rho z := by
  unfold rho
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · apply Real.le_sqrt_of_sq_le
    rw [Complex.sq_norm]; unfold sqNorm; nlinarith [Complex.normSq_nonneg z.2]
  · apply Real.le_sqrt_of_sq_le
    rw [Complex.sq_norm]; unfold sqNorm; nlinarith [Complex.normSq_nonneg z.1]

section
variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `f` is a symbol of weight `w` on the end `{T < |z|²}` up to order `n`: `C^n` there and
`‖D^k f(z)‖ ≤ C |z|^{w-k}` for `k ≤ n`. -/
def SymB (n : ℕ) (T : ℝ) (w : ℤ) (f : C2 → F) : Prop :=
  ContDiffOn ℝ n f (endU T) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ endU T, ∀ k : ℕ, k ≤ n →
    ‖iteratedFDerivWithin ℝ k f (endU T) z‖ ≤ C * rho z ^ (w - (k : ℤ))

theorem SymB.mono_n {n m : ℕ} (hmn : m ≤ n) {T : ℝ} {w : ℤ} {f : C2 → F} (h : SymB n T w f) :
    SymB m T w f := by
  obtain ⟨h1, C, hC, h2⟩ := h
  exact ⟨h1.of_le (by exact_mod_cast hmn), C, hC, fun z hz k hk => h2 z hz k (hk.trans hmn)⟩

theorem SymB.mono_w {n : ℕ} {T : ℝ} (hT : 1 ≤ T) {w w' : ℤ} (hw : w ≤ w') {f : C2 → F}
    (h : SymB n T w f) : SymB n T w' f := by
  obtain ⟨h1, C, hC, h2⟩ := h
  refine ⟨h1, C, hC, fun z hz k hk => (h2 z hz k hk).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hC
  exact zpow_le_zpow_right₀ (one_lt_rho hT hz).le (by omega)

theorem SymB.const {n : ℕ} (T : ℝ) (c : F) : SymB n T 0 (fun _ => c) := by
  refine ⟨contDiffOn_const, ‖c‖, norm_nonneg _, fun z hz k hk => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rw [iteratedFDerivWithin_const_of_ne hk0.ne', Pi.zero_apply, norm_zero]
    exact mul_nonneg (norm_nonneg _) (zpow_nonneg (Real.sqrt_nonneg _) _)

theorem SymB.zero {n : ℕ} (T : ℝ) (w : ℤ) : SymB n T w (fun _ : C2 => (0 : F)) := by
  refine ⟨contDiffOn_const, 0, le_rfl, fun z hz k hk => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rw [iteratedFDerivWithin_const_of_ne hk0.ne', Pi.zero_apply, norm_zero]; simp

theorem SymB.add {n : ℕ} {T : ℝ} {w : ℤ} {f g : C2 → F} (hf : SymB n T w f) (hg : SymB n T w g) :
    SymB n T w (fun z => f z + g z) := by
  obtain ⟨h1, C1, hC1, h1'⟩ := hf
  obtain ⟨h2, C2, hC2, h2'⟩ := hg
  refine ⟨h1.add h2, C1 + C2, add_nonneg hC1 hC2, fun z hz k hk => ?_⟩
  have := iteratedFDerivWithin_add_apply (h1.contDiffWithinAt hz |>.of_le (by exact_mod_cast hk))
    (h2.contDiffWithinAt hz |>.of_le (by exact_mod_cast hk)) (endU_open T).uniqueDiffOn hz
  have e : (fun z => f z + g z) = f + g := rfl
  rw [e, this]
  refine (norm_add_le _ _).trans ?_
  nlinarith [h1' z hz k hk, h2' z hz k hk]

theorem SymB.bil {n : ℕ} {T : ℝ} (hT : 1 ≤ T) {w1 w2 : ℤ} (B : F →L[ℝ] G →L[ℝ] H) {f : C2 → F} {g : C2 → G}
    (hf : SymB n T w1 f) (hg : SymB n T w2 g) : SymB n T (w1 + w2) (fun z => B (f z) (g z)) := by
  obtain ⟨h1, C1, hC1, h1'⟩ := hf
  obtain ⟨h2, C2, hC2, h2'⟩ := hg
  refine ⟨?_, ‖B‖ * C1 * C2 * 2 ^ n, by positivity, fun z hz k hk => ?_⟩
  · exact B.isBoundedBilinearMap.contDiff.comp_contDiffOn (h1.prodMk h2) |>.congr (fun _ _ => rfl)
  have hb := B.norm_iteratedFDerivWithin_le_of_bilinear h1 h2 (endU_open T).uniqueDiffOn hz
    (n := k) (by exact_mod_cast hk)
  refine hb.trans ?_
  have hr := rho_pos hT hz
  have hterm : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f (endU T) z‖ *
      ‖iteratedFDerivWithin ℝ (k - i) g (endU T) z‖ ≤ (k.choose i : ℝ) * (C1 * C2 * rho z ^ (w1 + w2 - (k:ℤ))) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have a1 := h1' z hz i (hik.trans hk)
    have a2 := h2' z hz (k - i) (Nat.sub_le _ _ |>.trans hk)
    have e : rho z ^ (w1 - (i:ℤ)) * rho z ^ (w2 - ((k - i : ℕ) : ℤ)) = rho z ^ (w1 + w2 - (k:ℤ)) := by
      rw [← zpow_add₀ hr.ne']; congr 1; push_cast [Nat.cast_sub hik]; ring
    calc (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f (endU T) z‖ * ‖iteratedFDerivWithin ℝ (k - i) g (endU T) z‖
        ≤ (k.choose i : ℝ) * (C1 * rho z ^ (w1 - (i:ℤ))) * (C2 * rho z ^ (w2 - ((k - i : ℕ) : ℤ))) := by
          gcongr
      _ = (k.choose i : ℝ) * (C1 * C2 * rho z ^ (w1 + w2 - (k:ℤ))) := by rw [← e]; ring
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (norm_nonneg B)).trans ?_
  have hs : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = 2 ^ k := by exact_mod_cast Nat.sum_range_choose k
  rw [← Finset.sum_mul, hs]
  have h2k : (2:ℝ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hk
  have hp : 0 ≤ C1 * C2 * rho z ^ (w1 + w2 - (k:ℤ)) := by positivity
  calc ‖B‖ * ((2:ℝ) ^ k * (C1 * C2 * rho z ^ (w1 + w2 - (k:ℤ)))) ≤ ‖B‖ * (2 ^ n * (C1 * C2 * rho z ^ (w1 + w2 - (k:ℤ)))) := by
        gcongr
    _ = _ := by ring

theorem SymB.smul_const {n : ℕ} {T : ℝ} (hT : 1 ≤ T) {w : ℤ} {f : C2 → F} (c : ℝ) (hf : SymB n T w f) :
    SymB n T w (fun z => c • f z) := by
  have h := SymB.bil (n := n) hT (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) (SymB.const (n := n) T c) hf
  simpa using h

theorem SymB.neg {n : ℕ} {T : ℝ} (hT : 1 ≤ T) {w : ℤ} {f : C2 → F} (hf : SymB n T w f) :
    SymB n T w (fun z => -f z) := by
  simpa using hf.smul_const hT (-1)

theorem SymB.sub {n : ℕ} {T : ℝ} (hT : 1 ≤ T) {w : ℤ} {f g : C2 → F} (hf : SymB n T w f) (hg : SymB n T w g) :
    SymB n T w (fun z => f z - g z) := by
  simpa [sub_eq_add_neg] using hf.add (hg.neg hT)

theorem SymB.sum {n : ℕ} {T : ℝ} (hT : 1 ≤ T) {w : ℤ} {ι : Type*} (s : Finset ι) {f : ι → C2 → F}
    (h : ∀ i ∈ s, SymB n T w (f i)) : SymB n T w (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (SymB.zero (F := F) (n := n) T w)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem SymB.clm {n : ℕ} {T : ℝ} (hT : 1 ≤ T) (L : C2 →L[ℝ] F) : SymB n T 1 (fun z => L z) := by
  refine ⟨L.contDiff.contDiffOn, ‖L‖, norm_nonneg _, fun z hz k hk => ?_⟩
  have hU : UniqueDiffOn ℝ (endU T) := (endU_open T).uniqueDiffOn
  have hr := rho_pos hT hz
  have hder : Set.EqOn (fderivWithin ℝ (fun z => L z) (endU T)) (fun _ => L) (endU T) := fun x hx => by
    rw [fderivWithin_of_isOpen (endU_open T) hx]; exact L.fderiv
  match k with
  | 0 =>
    rw [norm_iteratedFDerivWithin_zero]
    simp only [Nat.cast_zero, sub_zero, zpow_one]
    exact (L.le_opNorm z).trans (mul_le_mul_of_nonneg_left (norm_le_rho z) (norm_nonneg _))
  | 1 =>
    rw [norm_iteratedFDerivWithin_one _ (hU z hz), hder hz]
    simp [hr.le]
  | j + 2 =>
    rw [← norm_iteratedFDerivWithin_fderivWithin hU hz,
      iteratedFDerivWithin_congr hder hz, iteratedFDerivWithin_const_of_ne (by omega)]
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg (norm_nonneg _) (zpow_nonneg hr.le _)

theorem SymB.fderivW {n : ℕ} {T : ℝ} {w : ℤ} {f : C2 → F} (hf : SymB (n + 1) T w f) :
    SymB n T (w - 1) (fderivWithin ℝ f (endU T)) := by
  obtain ⟨h1, C, hC, h2⟩ := hf
  have hU : UniqueDiffOn ℝ (endU T) := (endU_open T).uniqueDiffOn
  refine ⟨h1.fderivWithin hU le_rfl, C, hC, fun z hz k hk => ?_⟩
  rw [norm_iteratedFDerivWithin_fderivWithin hU hz]
  have := h2 z hz (k + 1) (by omega)
  convert this using 3
  push_cast; ring

theorem SymB.inv {n : ℕ} {T : ℝ} (hT : 1 ≤ T) {w : ℤ} {f : C2 → ℝ} (hf : SymB n T w f) (c : ℝ) (hc : 0 < c)
    (hlow : ∀ z ∈ endU T, c * rho z ^ w ≤ f z) : SymB n T (-w) (fun z => (f z)⁻¹) := by
  have hU : UniqueDiffOn ℝ (endU T) := (endU_open T).uniqueDiffOn
  have hpos : ∀ z ∈ endU T, 0 < f z := fun z hz =>
    lt_of_lt_of_le (mul_pos hc (zpow_pos (rho_pos hT hz) _)) (hlow z hz)
  have key : ∀ m : ℕ, m ≤ n → SymB m T (-w) (fun z => (f z)⁻¹) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨(hf.1.of_le (by simp)).inv (fun z hz => (hpos z hz).ne'), c⁻¹, inv_nonneg.2 hc.le, fun z hz k hk => ?_⟩
      have : k = 0 := by omega
      subst this
      rw [norm_iteratedFDerivWithin_zero]
      simp only [Nat.cast_zero, sub_zero]
      have hz0 := hpos z hz
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hz0), zpow_neg]
      have hr := zpow_pos (rho_pos hT hz) w
      rw [← mul_inv]
      exact inv_anti₀ (mul_pos hc hr) (hlow z hz)
    | succ m ih =>
      intro hm
      have hm' : m ≤ n := by omega
      have hg := ih hm'
      have hf1 : SymB (m + 1) T w f := hf.mono_n hm
      have hDf := hf1.fderivW
      have hgg := SymB.bil (n := m) hT (ContinuousLinearMap.mul ℝ ℝ) hg hg
      have hp := SymB.bil (n := m) hT (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (C2 →L[ℝ] ℝ) →L[ℝ] (C2 →L[ℝ] ℝ)) hgg hDf
      have hn := hp.neg hT
      have hw : -w + -w + (w - 1) = -w - 1 := by ring
      rw [hw] at hn
      obtain ⟨hc0, C0, hC0, h0⟩ := hg
      obtain ⟨hcn, C1, hC1, h1⟩ := hn
      have hder : Set.EqOn (fderivWithin ℝ (fun z => (f z)⁻¹) (endU T))
          (fun z => -(((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (C2 →L[ℝ] ℝ) →L[ℝ] (C2 →L[ℝ] ℝ))
            ((ContinuousLinearMap.mul ℝ ℝ) (f z)⁻¹ (f z)⁻¹)) (fderivWithin ℝ f (endU T) z))) (endU T) := by
        intro z hz
        have hfd : HasFDerivAt f (fderiv ℝ f z) z :=
          ((hf.1.contDiffAt ((endU_open T).mem_nhds hz)).differentiableAt (by norm_num; omega)).hasFDerivAt
        have h2 := (hasDerivAt_inv (hpos z hz).ne').comp_hasFDerivAt z hfd
        rw [fderivWithin_of_isOpen (endU_open T) hz (f := fun z => (f z)⁻¹)]
        show _ = -(((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (C2 →L[ℝ] ℝ) →L[ℝ] (C2 →L[ℝ] ℝ))
            ((ContinuousLinearMap.mul ℝ ℝ) (f z)⁻¹ (f z)⁻¹)) (fderivWithin ℝ f (endU T) z))
        rw [fderivWithin_of_isOpen (endU_open T) hz (f := f)]
        have := h2.fderiv
        simp only [Function.comp_def] at this
        rw [this]
        refine ContinuousLinearMap.ext fun v => ?_
        simp [sq]
      refine ⟨(hf.1.of_le (by exact_mod_cast hm)).inv (fun z hz => (hpos z hz).ne'), C0 + C1, add_nonneg hC0 hC1,
        fun z hz k hk => ?_⟩
      have hr := zpow_nonneg (rho_pos hT hz).le (-w - k)
      rcases Nat.lt_or_ge k (m + 1) with hlt | hge
      · have := h0 z hz k (by omega)
        nlinarith [mul_nonneg hC1 hr]
      · have hk' : k = m + 1 := by omega
        subst hk'
        rw [← norm_iteratedFDerivWithin_fderivWithin hU hz, iteratedFDerivWithin_congr hder hz]
        have := h1 z hz m le_rfl
        have e : -w - 1 - (m : ℤ) = -w - ((m + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [e] at this
        nlinarith [mul_nonneg hC0 hr]
  exact key n le_rfl

end
end EinsteinSmallDiameter.Construction.AHEndAux
