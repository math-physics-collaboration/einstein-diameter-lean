import EinsteinSmallDiameter.AHL2.Defs

/-!
# Lemmas GE7 (`norm_gen_le`) and GE8 (`norm_mfderiv_r_le`)

The earlier lemmas GE2, GE3, GE4, GE5, GE6 of `GeomLeaves.lean` are explicit hypotheses.
-/

open scoped ContDiff Manifold ComplexConjugate
open Bundle

namespace EinsteinSmallDiameter.AHL2.GeomLeavesGE7Aux1

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem four_gt_pi : Real.pi < 4 := Real.pi_lt_four

theorem le_of_sq_le {a b C : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ C * b ^ 2) :
    |a| ≤ Real.sqrt (max C 0) * b := by
  have h0 : 0 ≤ Real.sqrt (max C 0) * b := mul_nonneg (Real.sqrt_nonneg _) hb
  have : |a| ^ 2 ≤ (Real.sqrt (max C 0) * b) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (le_max_right _ _)]
    nlinarith [le_max_left C 0, sq_nonneg b]
  exact (pow_le_pow_iff_left₀ (abs_nonneg a) h0 (by norm_num)).1 this

theorem norm_gen_le (G : AtiyahHitchinGeometry)
    (inner_dparam : ∀ {z : C2}, Real.pi < sqNorm z → ∀ v w : C2,
      @inner ℝ (TangentSpace 𝓘₄ (G.param z)) _ (mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z v)
        (mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z w) = gT z v w)
    (gen_param : ∀ {z : C2}, Real.pi < sqNorm z → ∀ j : Fin 3,
      gen G j (G.param z) = mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z (Xgen j z))
    (gT_Xgen_le : ∃ C : ℝ, ∀ (j : Fin 3) (z : C2), 4 ≤ sqNorm z →
      gT z (Xgen j z) (Xgen j z) ≤ C * sqNorm z ^ 2) :
    ∃ C : ℝ, ∀ (j : Fin 3) (y : G.Y), 4 ≤ G.r y → ‖gen G j y‖ ≤ C * G.r y := by
  obtain ⟨C5, h5⟩ := gT_Xgen_le
  refine ⟨Real.sqrt (max C5 0), fun j y hy ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := G.param_surj y (lt_of_lt_of_le four_gt_pi hy)
  have hr := G.r_param z hz
  rw [hr] at hy ⊢
  have hn : ‖gen G j (G.param z)‖ ^ 2 ≤ C5 * sqNorm z ^ 2 := by
    rw [gen_param hz j, ← real_inner_self_eq_norm_sq, inner_dparam hz]
    exact h5 j z hy
  have := le_of_sq_le (le_trans (by norm_num) hy) hn
  rwa [abs_of_nonneg (norm_nonneg _)] at this

theorem norm_mfderiv_r_le (G : AtiyahHitchinGeometry)
    (inner_dparam : ∀ {z : C2}, Real.pi < sqNorm z → ∀ v w : C2,
      @inner ℝ (TangentSpace 𝓘₄ (G.param z)) _ (mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z v)
        (mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z w) = gT z v w)
    (r_smooth : ∀ {y : G.Y}, Real.pi < G.r y → ContMDiffAt 𝓘₄ 𝓘(ℝ, ℝ) ∞ G.r y ∧
      ∀ z, Real.pi < sqNorm z → G.param z = y → ∀ v : C2,
        mfderiv 𝓘₄ 𝓘(ℝ, ℝ) G.r y (mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z v) = dtF z v)
    (dtF_sq_le : ∃ C : ℝ, ∀ z : C2, 4 ≤ sqNorm z → ∀ v : C2, dtF z v ^ 2 ≤ C * gT z v v) :
    ∃ C : ℝ, ∀ y : G.Y, 4 ≤ G.r y → ∀ v : TangentSpace 𝓘₄ y,
      |(show ℝ from mfderiv 𝓘₄ 𝓘(ℝ, ℝ) G.r y v)| ≤ C * ‖v‖ := by
  obtain ⟨C6, h6⟩ := dtF_sq_le
  refine ⟨Real.sqrt (max C6 0), fun y hy v ↦ ?_⟩
  have hpy := lt_of_lt_of_le four_gt_pi hy
  obtain ⟨z, hz, hzy⟩ := G.param_surj y hpy
  subst hzy
  have hz4 : 4 ≤ sqNorm z := by rw [← G.r_param z hz]; exact hy
  let e := (G.param_localDiffeo ⟨z, hz⟩).mfderivToContinuousLinearEquiv (by simp)
  have he : ∀ w, e w = mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z w := fun w ↦ rfl
  obtain ⟨w, hw⟩ := e.surjective v
  rw [he] at hw
  subst hw
  have hn : ‖mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z w‖ ^ 2 = gT z w w := by
    rw [← real_inner_self_eq_norm_sq]
    exact inner_dparam hz w w
  have := le_of_sq_le (norm_nonneg (mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z w))
    (a := dtF z w) (C := C6) (by rw [hn]; exact h6 z hz4 w)
  rw [(r_smooth hpy).2 z hz rfl w]
  exact this
end EinsteinSmallDiameter.AHL2.GeomLeavesGE7Aux1
