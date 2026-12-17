import EinsteinSmallDiameter.Construction.AtiyahHitchin
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAux
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxModel
import Mathlib.Geometry.Manifold.Riemannian.PathELength

/-!
# Distance growth in the end (helper file for `dist_le_of_end`)

Radial curves `τ ↦ endMap(τ z)` have length `≤ C (1 + |z|²)` by `metric_close` at order `0`.
-/

open Filter Set Bundle MeasureTheory
open scoped Manifold ContDiff Topology ENNReal ComplexConjugate

namespace EinsteinSmallDiameter.Construction.AHEndAux

open EinsteinSmallDiameter.Construction AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (AH : AtiyahHitchinData)

/-- Helper for `dist_le_of_end` (radial curves in the end). -/
theorem dist_le_of_curve (γ : ℝ → AH.Y) (a b B : ℝ) (hB0 : 0 ≤ B) (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₄ 1 γ (Icc a b))
    (hB : ∀ t ∈ Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘₄ γ t (1 : ℝ)‖ ≤ B) :
    dist (γ a) (γ b) ≤ B * (b - a) := by
  have h1 : edist (γ a) (γ b) ≤ Manifold.pathELength 𝓘₄ γ a b := by
    rw [IsRiemannianManifold.out (I := 𝓘₄)]
    exact Manifold.riemannianEDist_le_pathELength hγ rfl rfl hab
  have h2 : Manifold.pathELength 𝓘₄ γ a b ≤ ENNReal.ofReal B * ENNReal.ofReal (b - a) := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    calc ∫⁻ t in Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘₄ γ t (1 : ℝ)‖ₑ
        ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal B := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
          rw [← ofReal_norm_eq_enorm]
          exact ENNReal.ofReal_le_ofReal (hB t ht)
      _ = ENNReal.ofReal B * ENNReal.ofReal (b - a) := by
          rw [setLIntegral_const, Real.volume_Ioo]
  have h3 := h1.trans h2
  rw [← ENNReal.ofReal_mul' (by linarith)] at h3
  rw [edist_dist] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB0 (by linarith))).1 h3


/-- Helper for `dist_le_of_end` (radial curves in the end). -/
theorem C0_nonneg : 0 ≤ AH.C 0 := by
  obtain ⟨z, hz⟩ : ∃ z : C2, sqNorm z = AH.R₁ + 1 := by
    refine ⟨(((Real.sqrt (AH.R₁ + 1) : ℝ) : ℂ), 0), ?_⟩
    rw [sqNorm_ofReal, Real.sq_sqrt (by linarith [AH.two_lt_R₁])]
  have h := AH.metric_close 0 z (by rw [hz]; linarith)
  have h0 := norm_nonneg (iteratedFDeriv ℝ 0 (fun z ↦ pullMetric AH.endMap z - fun a b ↦ gTN z (basis a) (basis b)) z)
  have := h0.trans h
  exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)

/-- Helper for `dist_le_of_end` (radial curves in the end). -/
theorem pull_diag (p : C2) (hp : AH.R₁ < sqNorm p) (a : Fin 4) :
    ‖mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap p (basis a)‖ ^ 2 ≤ gTN p (basis a) (basis a) + AH.C 0 := by
  have h := AH.metric_close 0 p hp
  rw [norm_iteratedFDeriv_zero] at h
  have hexp : Real.exp (-AH.c * sqNorm p) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ sqNorm p := by rw [sqNorm_eq]; positivity
    nlinarith [AH.c_pos]
  have h1 : ‖(pullMetric AH.endMap p - fun a b ↦ gTN p (basis a) (basis b)) a a‖ ≤ AH.C 0 := by
    calc _ ≤ ‖(pullMetric AH.endMap p - fun a b ↦ gTN p (basis a) (basis b)) a‖ :=
          norm_le_pi_norm ((pullMetric AH.endMap p - fun a b ↦ gTN p (basis a) (basis b)) a) a
      _ ≤ ‖pullMetric AH.endMap p - fun a b ↦ gTN p (basis a) (basis b)‖ :=
          norm_le_pi_norm (pullMetric AH.endMap p - fun a b ↦ gTN p (basis a) (basis b)) a
      _ ≤ AH.C 0 * Real.exp (-AH.c * sqNorm p) := h
      _ ≤ AH.C 0 := mul_le_of_le_one_right (C0_nonneg AH) hexp
  have h2 := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ h1)
  simp only [Pi.sub_apply, pullMetric] at h2
  rw [real_inner_self_eq_norm_sq] at h2
  linarith


/-- real coordinates -/
def coord (z : C2) : Fin 4 → ℝ := ![z.1.re, z.1.im, z.2.re, z.2.im]

/-- Helper for `dist_le_of_end` (radial curves in the end). -/
theorem z_decomp (z : C2) : z = ∑ a, coord z a • basis a := by
  simp only [Fin.sum_univ_four, coord, basis]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp

/-- Helper for `dist_le_of_end` (radial curves in the end). -/
theorem coord_sq_le (z : C2) (a : Fin 4) : coord z a ^ 2 ≤ sqNorm z := by
  rw [sqNorm_eq]
  fin_cases a <;> simp [coord] <;> nlinarith [sq_nonneg z.1.re, sq_nonneg z.1.im, sq_nonneg z.2.re, sq_nonneg z.2.im]

/-- Helper for `dist_le_of_end` (radial curves in the end). -/
theorem norm_df_z_le (p z : C2) (hp : AH.R₁ < sqNorm p) (hp4 : 4 ≤ sqNorm p) (hpz : sqNorm p ≤ sqNorm z) :
    ‖mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap p z‖ ≤ 4 * Real.sqrt (12 + AH.C 0) * (1 + sqNorm z) := by
  have hC := C0_nonneg AH
  have hz0 : 0 ≤ sqNorm z := by rw [sqNorm_eq]; positivity
  have hb : ∀ a, |coord z a| * ‖mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap p (basis a)‖ ≤
      Real.sqrt (12 + AH.C 0) * (1 + sqNorm z) := by
    intro a
    have h1 := pull_diag AH p hp a
    have h2 := gTN_basis_le p hp4 a
    have hn : ‖mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap p (basis a)‖ ^ 2 ≤ 4 * sqNorm z + 8 + AH.C 0 := by linarith
    have hc := coord_sq_le z a
    have hsq : (|coord z a| * ‖mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap p (basis a)‖) ^ 2 ≤
        (Real.sqrt (12 + AH.C 0) * (1 + sqNorm z)) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by linarith)]
      have h3 : coord z a ^ 2 * ‖mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap p (basis a)‖ ^ 2 ≤
          sqNorm z * (4 * sqNorm z + 8 + AH.C 0) :=
        mul_le_mul hc hn (by positivity) hz0
      nlinarith [mul_nonneg hz0 hz0, mul_nonneg hz0 hC]
    exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2
  have hs := map_sum (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap p) (fun a => coord z a • basis a) Finset.univ
  have hz := congrArg (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap p) (z_decomp z)
  have hz2 : mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap p z = ∑ a, mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap p (coord z a • basis a) :=
    hz.trans hs
  rw [hz2]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a, ‖mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap p (coord z a • basis a)‖
      = ∑ a, |coord z a| * ‖mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap p (basis a)‖ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have := map_smul (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap p) (coord z a) (basis a)
        refine (congrArg norm this).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        rfl
    _ ≤ ∑ a : Fin 4, Real.sqrt (12 + AH.C 0) * (1 + sqNorm z) := Finset.sum_le_sum fun a _ => hb a
    _ = 4 * Real.sqrt (12 + AH.C 0) * (1 + sqNorm z) := by simp; ring


/-- Helper for `dist_le_of_end` (radial curves in the end). -/
theorem radial_dist (z : C2) (s₀ : ℝ) (hs₀ : 0 < s₀) (hs1 : s₀ ≤ 1) (h4 : 4 ≤ s₀ ^ 2 * sqNorm z)
    (hR : AH.R₁ < s₀ ^ 2 * sqNorm z) :
    dist (AH.endMap (s₀ • z)) (AH.endMap z) ≤ 4 * Real.sqrt (12 + AH.C 0) * (1 + sqNorm z) * (1 - s₀) := by
  have hz0 : 0 ≤ sqNorm z := by rw [sqNorm_eq]; positivity
  have hsq : ∀ t, s₀ ≤ t → t ≤ 1 → s₀ ^ 2 * sqNorm z ≤ sqNorm (t • z) ∧ sqNorm (t • z) ≤ sqNorm z := by
    intro t h1 h2
    rw [sqNorm_smul]
    constructor
    · exact mul_le_mul_of_nonneg_right (by nlinarith) hz0
    · exact (mul_le_of_le_one_left hz0 (by nlinarith))
  have hopen : IsOpen {w : C2 | AH.R₁ < sqNorm w} := isOpen_lt continuous_const sqNorm_cont
  have hLsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, C2) ∞ (fun t : ℝ => t • z) := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_id.smul contDiff_const
  have hmem : ∀ t, s₀ ≤ t → t ≤ 1 → AH.R₁ < sqNorm (t • z) := fun t h1 h2 =>
    lt_of_lt_of_le hR (hsq t h1 h2).1
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₄ 1 (fun t : ℝ => AH.endMap (t • z)) (Icc s₀ 1) := by
    have h1 : ContMDiffOn 𝓘(ℝ, C2) 𝓘₄ 1 AH.endMap {z | AH.R₁ < sqNorm z} :=
      AH.endMap_smooth.of_le (by simp)
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, C2) 1 (fun t : ℝ => t • z) (Icc s₀ 1) :=
      (hLsm.of_le (by simp)).contMDiffOn
    exact h1.comp h2 (fun t ht => hmem t ht.1 ht.2)
  have hd : ∀ t ∈ Ioo s₀ 1, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘₄ (fun t : ℝ => AH.endMap (t • z)) t (1 : ℝ)‖ ≤
      4 * Real.sqrt (12 + AH.C 0) * (1 + sqNorm z) := by
    intro t ht
    have hmd : MDifferentiableAt 𝓘(ℝ, C2) 𝓘₄ AH.endMap (t • z) :=
      ((AH.endMap_smooth.contMDiffAt (hopen.mem_nhds (hmem t ht.1.le ht.2.le))).mdifferentiableAt
        (by simp))
    have hLd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, C2) (fun t : ℝ => t • z) t :=
      (hLsm.contMDiffAt.mdifferentiableAt (by simp))
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, C2)) (I'' := 𝓘₄) t (g := AH.endMap)
      (f := fun t : ℝ => t • z) hmd hLd
    have hL1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, C2) (fun t : ℝ => t • z) t (1 : ℝ) = z := by
      have hH : HasFDerivAt (fun t : ℝ => t • z) ((ContinuousLinearMap.id ℝ ℝ).smulRight z) t :=
        (hasFDerivAt_id t).smul_const z
      have := (hasMFDerivAt_iff_hasFDerivAt.2 hH).mfderiv
      rw [this]
      exact (by simp : ((ContinuousLinearMap.id ℝ ℝ).smulRight z) (1 : ℝ) = z)
    have h4' := (hsq t ht.1.le ht.2.le)
    have := norm_df_z_le AH (t • z) z (hmem t ht.1.le ht.2.le) (by linarith [h4'.1]) h4'.2
    have e : mfderiv 𝓘(ℝ, ℝ) 𝓘₄ (fun t : ℝ => AH.endMap (t • z)) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap (t • z) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, C2) (fun t : ℝ => t • z) t (1 : ℝ)) := by
      have := congrArg (fun f => f (1 : ℝ)) hc
      exact this
    rw [e, hL1]
    exact this
  have := dist_le_of_curve AH (fun t : ℝ => AH.endMap (t • z)) s₀ 1 _ (by positivity) hs1 hγ hd
  simpa [mul_comm] using this


/-- `dist(y₀, y) ≤ C(1 + r)` (the statement of `dist_le_of_end`). -/
theorem dist_le_end : ∃ (y₀ : AH.Y) (Cd : ℝ), ∀ y, dist y₀ y ≤ Cd * (1 + AH.r y) := by
  set ρ : ℝ := max (AH.R₁ + 1) 4 with hρ
  have hρ4 : 4 ≤ ρ := le_max_right _ _
  have hρR : AH.R₁ < ρ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hK : IsCompact {y : AH.Y | AH.r y ≤ ρ} := by
    obtain ⟨K', hK', hK'2⟩ := (mem_cocompact.1 (AH.r_tendsto.eventually (eventually_gt_atTop ρ)))
    refine hK'.of_isClosed_subset (isClosed_le AH.r_continuous continuous_const) fun y hy => ?_
    by_contra hn
    have := hK'2 hn
    simp only [Set.mem_setOf_eq] at hy this
    linarith
  obtain ⟨z₀, hz₀⟩ : ∃ z : C2, sqNorm z = ρ := by
    refine ⟨(((Real.sqrt ρ : ℝ) : ℂ), 0), ?_⟩
    rw [sqNorm_ofReal, Real.sq_sqrt (by linarith)]
  set y₀ := AH.endMap z₀ with hy₀
  obtain ⟨D, hD⟩ := (hK.image (continuous_const.dist continuous_id : Continuous fun y => dist y₀ y)).bddAbove
  have hD' : ∀ y, AH.r y ≤ ρ → dist y₀ y ≤ D := fun y hy => hD ⟨y, hy, rfl⟩
  have hy₀r : AH.r y₀ = ρ := by rw [hy₀, AH.r_endMap z₀ (by rw [hz₀]; exact hρR), hz₀]
  have hD0 : 0 ≤ D := by simpa using hD' y₀ hy₀r.le
  have hB0 : 0 ≤ 4 * Real.sqrt (12 + AH.C 0) := by positivity
  refine ⟨y₀, D + 4 * Real.sqrt (12 + AH.C 0), fun y => ?_⟩
  have hr0 : 0 ≤ AH.r y := AH.r_nonneg y
  by_cases hy : AH.r y ≤ ρ
  · calc dist y₀ y ≤ D := hD' y hy
      _ ≤ (D + 4 * Real.sqrt (12 + AH.C 0)) * (1 + AH.r y) := by nlinarith
  · push Not at hy
    obtain ⟨z, hz, rfl⟩ := AH.endMap_surj y (by linarith)
    rw [AH.r_endMap z hz] at hy ⊢
    set t := sqNorm z with ht
    have ht0 : 0 < t := by linarith
    set s₀ := Real.sqrt (ρ / t) with hs₀
    have hs0 : 0 < s₀ := Real.sqrt_pos.2 (by positivity)
    have hs2 : s₀ ^ 2 = ρ / t := Real.sq_sqrt (by positivity)
    have hs1 : s₀ ≤ 1 := by
      have : ρ / t ≤ 1 := (div_le_one ht0).2 hy.le
      by_contra h; push Not at h
      nlinarith
    have hst : s₀ ^ 2 * t = ρ := by rw [hs2]; field_simp
    have hrad := radial_dist AH z s₀ hs0 hs1 (by rw [hst]; exact hρ4) (by rw [hst]; exact hρR)
    have hmid : dist y₀ (AH.endMap (s₀ • z)) ≤ D := by
      apply hD'
      rw [AH.r_endMap _ (by rw [sqNorm_smul, hst]; exact hρR), sqNorm_smul, hst]
    calc dist y₀ (AH.endMap z) ≤ dist y₀ (AH.endMap (s₀ • z)) + dist (AH.endMap (s₀ • z)) (AH.endMap z) :=
          dist_triangle _ _ _
      _ ≤ D + 4 * Real.sqrt (12 + AH.C 0) * (1 + t) * (1 - s₀) := add_le_add hmid hrad
      _ ≤ (D + 4 * Real.sqrt (12 + AH.C 0)) * (1 + t) := by
          have : 4 * Real.sqrt (12 + AH.C 0) * (1 + t) * (1 - s₀) ≤ 4 * Real.sqrt (12 + AH.C 0) * (1 + t) :=
            mul_le_of_le_one_right (by positivity) (by linarith)
          nlinarith

end EinsteinSmallDiameter.Construction.AHEndAux
