import EinsteinSmallDiameter.Construction.AtiyahHitchin

/-!
# Helper facts for the end of the Atiyah–Hitchin package

Elementary facts on `sqNorm` and the annuli of `ℂ²`.
-/

namespace EinsteinSmallDiameter.Construction.AHEndAux

open EinsteinSmallDiameter.Construction AHEndModel

/-- `|z|²` is continuous. -/
theorem sqNorm_cont : Continuous sqNorm := by
  unfold sqNorm
  fun_prop

/-- `|z|² > 0` off the origin. -/
theorem sqNorm_pos {z : C2} (h : z ≠ 0) : 0 < sqNorm z := by
  unfold sqNorm
  rcases z with ⟨a, b⟩
  by_contra hc
  push Not at hc
  have h1 := Complex.normSq_nonneg a
  have h2 := Complex.normSq_nonneg b
  have : Complex.normSq a = 0 := by linarith
  have h3 : Complex.normSq b = 0 := by simp only at hc; linarith
  apply h
  simp_all

/-- `|sz|² = s²|z|²`. -/
theorem sqNorm_smul (s : ℝ) (z : C2) : sqNorm (s • z) = s ^ 2 * sqNorm z := by
  unfold sqNorm
  simp [Complex.normSq_apply]
  ring

/-- The annulus `{a < |z|² < b}` of `ℂ²` is connected. -/
theorem annulus_connected (a b : ℝ) (hab : a < b) (ha : 0 < a) :
    IsConnected {z : C2 | a < sqNorm z ∧ sqNorm z < b} := by
  have hS : IsConnected ({0}ᶜ : Set C2) :=
    isConnected_compl_singleton_of_one_lt_rank (by
      have : Module.rank ℝ C2 = 4 := by
        rw [rank_prod]; simp [Complex.rank_real_complex]; norm_num
      rw [this]; norm_num) 0
  have hI : IsConnected (Set.Ioo a b) := isConnected_Ioo hab
  have hP := hS.prod hI
  have hcont : ContinuousOn (fun p : C2 × ℝ => (Real.sqrt p.2 / Real.sqrt (sqNorm p.1)) • p.1)
      (({0}ᶜ : Set C2) ×ˢ Set.Ioo a b) := by
    refine ContinuousOn.smul (f := fun p : C2 × ℝ => Real.sqrt p.2 / Real.sqrt (sqNorm p.1)) ?_ continuousOn_fst
    apply ContinuousOn.div
    · exact (Real.continuous_sqrt.comp continuous_snd).continuousOn
    · exact (Real.continuous_sqrt.comp (sqNorm_cont.comp continuous_fst)).continuousOn
    · intro p hp
      exact (Real.sqrt_pos.2 (sqNorm_pos hp.1)).ne'
  convert hP.image _ hcont using 1
  ext w
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    have hw : w ≠ 0 := by
      rintro rfl
      have : sqNorm (0 : C2) = 0 := by simp [sqNorm]
      linarith
    refine ⟨(w, sqNorm w), ⟨hw, h1, h2⟩, ?_⟩
    have : Real.sqrt (sqNorm w) / Real.sqrt (sqNorm w) = 1 :=
      div_self (Real.sqrt_pos.2 (sqNorm_pos hw)).ne'
    simp [this]
  · rintro ⟨⟨z, s⟩, ⟨hz, h1, h2⟩, rfl⟩
    have hz0 : z ≠ 0 := hz
    simp only
    rw [sqNorm_smul, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (sqNorm_pos hz0).le,
      div_mul_cancel₀ _ (sqNorm_pos hz0).ne']
    exact ⟨h1, h2⟩


/-- `|(x, 0)|² = x²`. -/
theorem sqNorm_ofReal (x : ℝ) : sqNorm ((x : ℂ), (0 : ℂ)) = x ^ 2 := by
  simp [sqNorm, Complex.normSq_ofReal, sq]


end EinsteinSmallDiameter.Construction.AHEndAux
