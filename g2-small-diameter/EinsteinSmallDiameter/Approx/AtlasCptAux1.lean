import EinsteinSmallDiameter.Approx.AtlasFamilyDefs
import EinsteinSmallDiameter.Approx.PointRefChartsBase

/-!
# Core compact chart family: squash lemmas, smoothness

Helper lemmas (prefix `acpt_`) for `coreCptPsi_smooth'`, `coreCptKp_compact'` in `AtlasFamilyLeavesCpt.lean`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem acpt_sqBall_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℝ) :
    ContDiff ℝ ∞ (fun v : E => sqBall r v) := by
  unfold sqBall
  exact (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))).smul contDiff_id

theorem acpt_sqBall_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r) {v : E}
    (hv : ‖v‖ ≤ r) : sqBall r v = v := by
  unfold sqBall
  have : 1 ≤ 2 - ‖v‖ ^ 2 / r ^ 2 := by
    have : ‖v‖ ^ 2 / r ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hv 2
    linarith
  rw [Real.smoothTransition.one_of_one_le this, one_smul]

theorem acpt_sqBall_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r)
    (v : E) : ‖sqBall r v‖ ≤ 3 / 2 * r := by
  unfold sqBall
  by_cases h : 2 ≤ ‖v‖ ^ 2 / r ^ 2
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, norm_zero]; positivity
  · push Not at h
    have h1 : ‖v‖ ^ 2 < 2 * r ^ 2 := by
      rw [div_lt_iff₀ (by positivity)] at h; exact h
    have h2 : ‖v‖ ≤ 3 / 2 * r := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith [sq_nonneg r]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc _ ≤ 1 * ‖v‖ := by gcongr; exact Real.smoothTransition.le_one _
      _ ≤ _ := by linarith

theorem acpt_sqIcc_contDiff (a b : ℝ) : ContDiff ℝ ∞ (sqIcc a b) := by
  unfold sqIcc
  exact contDiff_const.add ((acpt_sqBall_contDiff _).comp (contDiff_id.sub contDiff_const))

theorem acpt_sqIcc_eq {a b s : ℝ} (hab : a < b) (hs : s ∈ Set.Icc a b) : sqIcc a b s = s := by
  unfold sqIcc
  rw [acpt_sqBall_eq (by linarith)]
  · ring
  · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hs.1, hs.2]

theorem acpt_sqIcc_bounds {a b : ℝ} (hab : a < b) (s : ℝ) :
    (a + b) / 2 - 3 / 4 * (b - a) ≤ sqIcc a b s ∧ sqIcc a b s ≤ (a + b) / 2 + 3 / 4 * (b - a) := by
  unfold sqIcc
  have := acpt_sqBall_norm_le (r := (b - a) / 2) (by linarith) (s - (a + b) / 2)
  rw [Real.norm_eq_abs, abs_le] at this
  constructor <;> linarith [this.1, this.2]

theorem acpt_contDiff_q37 : ContDiff ℝ ∞ q37 := by
  unfold q37
  exact (contDiff_piLp 2).2 fun i => (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1 + 3, by omega⟩ : Fin 8)).contDiff

theorem acpt_contDiff_q03 : ContDiff ℝ ∞ q03 := by
  unfold q03
  rw [contDiff_piLp]
  intro i
  exact (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castLE (by omega) i : Fin 8)).contDiff

theorem acpt_contDiff_v37 : ContDiff ℝ ∞ v37 := by
  unfold v37
  exact (contDiff_piLp 2).2 fun i => (E7.coord ⟨i.1 + 3, by omega⟩).contDiff

theorem acpt_contDiff_v03 : ContDiff ℝ ∞ v03 := by
  unfold v03
  rw [contDiff_piLp]
  intro i
  exact (E7.coord (Fin.castLE (by omega) i)).contDiff

theorem acpt_norm_q37_le (q : E8) : ‖q37 q‖ ≤ ‖q‖ := by
  unfold q37
  show ‖(WithLp.toLp 2 (fun a : Fin 4 ↦ q ⟨a.1 + 3, by omega⟩) : EuclideanSpace ℝ (Fin 4))‖ ≤ ‖q‖
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four, Fin.sum_univ_eight]
  show q 3 ^ 2 + q 4 ^ 2 + q 5 ^ 2 + q 6 ^ 2 ≤ q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 + q 4 ^ 2 + q 5 ^ 2 + q 6 ^ 2 + q 7 ^ 2
  nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 7)]

theorem acpt_norm_v37_le (v : E7) : ‖v37 v‖ ≤ ‖v‖ := by
  unfold v37
  show ‖(WithLp.toLp 2 (fun a : Fin 4 ↦ E7.coord ⟨a.1 + 3, by omega⟩ v) : EuclideanSpace ℝ (Fin 4))‖ ≤
    ‖(show EuclideanSpace ℝ (Fin 7) from v)‖
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four, Fin.sum_univ_seven]
  set w : EuclideanSpace ℝ (Fin 7) := v with hw
  show w 3 ^ 2 + w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2 ≤ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 + w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2
  nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]

theorem acpt_contDiff_nMul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a b : X → E3}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ fun x => nMul (a x) (b x) := by
  have ha' := fun i => ((contDiff_piLp 2).1 ha) i
  have hb' := fun i => ((contDiff_piLp 2).1 hb) i
  unfold nMul
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    exact ((ha' 0).add (hb' 0)).add ((ha' 1).mul (hb' 2))
  · exact (ha' 1).add (hb' 1)
  · exact (ha' 2).add (hb' 2)

theorem acpt_contDiff_nScale {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (P : Params) {s : X → ℝ}
    {u : X → E3} (hs : ContDiff ℝ ∞ s) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ fun x => nScale P (s x) (u x) := by
  have hu' := fun i => ((contDiff_piLp 2).1 hu) i
  unfold nScale
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · exact (hs.mul (hu' 0)).div_const _
  · exact (hs.mul (hu' 1)).div_const _
  · exact (hs.mul (hu' 2)).div_const _

theorem acpt_z_mem (I : ConstructionInput) {c₀ Cy : ℝ} {B : CoreCptPiece I} (hB : CoreCptPieceOK0 I c₀ Cy B)
    (hs : B.s₁ < B.s₂) (q : E8) (v : E7) :
    ‖sqBall B.δz (q37 q) + (sqIcc B.s₁ B.s₂ (q 7) / I.P.gs) • v37 (sqBall c₀ v)‖ ≤
      2 * B.δz + 4 * c₀ * B.s₂ / I.P.gs := by
  obtain ⟨hc, hδn, hδz, hs1, hs12, hs2, -⟩ := hB
  have hg := I.P.gs_pos
  obtain ⟨hl, hu⟩ := acpt_sqIcc_bounds hs (q 7)
  set s := sqIcc B.s₁ B.s₂ (q 7)
  have hs0 : 0 < s := by linarith
  have h1 := acpt_sqBall_norm_le hδz (q37 q)
  have h2 := acpt_sqBall_norm_le hc v
  have h3 := acpt_norm_v37_le (sqBall c₀ v)
  calc _ ≤ ‖sqBall B.δz (q37 q)‖ + ‖(s / I.P.gs) • v37 (sqBall c₀ v)‖ := norm_add_le _ _
    _ ≤ 3 / 2 * B.δz + (s / I.P.gs) * (3 / 2 * c₀) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        gcongr
        exact h3.trans h2
    _ ≤ _ := by
        have : s / I.P.gs * (3 / 2 * c₀) ≤ 4 * c₀ * B.s₂ / I.P.gs + 1 / 2 * B.δz := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hg]
          have : s * (3 / 2 * c₀) ≤ 4 * c₀ * B.s₂ := by nlinarith
          have h5 : 4 * c₀ * B.s₂ / I.P.gs * I.P.gs = 4 * c₀ * B.s₂ := by field_simp
          nlinarith [mul_pos hδz hg]
        linarith

/-- The `E4`-argument of the chart `cptChartY` in `coreCptPsi`. -/
noncomputable def acptZ (I : ConstructionInput) (c₀ : ℝ) (B : CoreCptPiece I) (p : E8 × E7) : E4 :=
  sqBall B.δz (q37 p.1) + (sqIcc B.s₁ B.s₂ (p.1 7) / I.P.gs) • v37 (sqBall c₀ p.2)

/-- The `N`-argument of `coreCptPsi`. -/
noncomputable def acptN (I : ConstructionInput) (c₀ : ℝ) (B : CoreCptPiece I) (p : E8 × E7) : E3 :=
  nMul (B.nc + sqBall B.δn (q03 p.1)) (nScale I.P (sqIcc B.s₁ B.s₂ (p.1 7)) (v03 (sqBall c₀ p.2)))

theorem acpt_contDiff_Z (I : ConstructionInput) (c₀ : ℝ) (B : CoreCptPiece I) :
    ContDiff ℝ ∞ (acptZ I c₀ B) := by
  unfold acptZ
  have hq : ContDiff ℝ ∞ (fun p : E8 × E7 => p.1) := contDiff_fst
  have h7 : ContDiff ℝ ∞ (fun p : E8 × E7 => p.1 7) := (EuclideanSpace.proj (𝕜 := ℝ) (7 : Fin 8)).contDiff.comp contDiff_fst
  exact ((acpt_sqBall_contDiff _).comp (acpt_contDiff_q37.comp hq)).add
    ((((acpt_sqIcc_contDiff _ _).comp h7).div_const _).smul
      (acpt_contDiff_v37.comp ((acpt_sqBall_contDiff _).comp contDiff_snd)))

theorem acpt_contDiff_N (I : ConstructionInput) (c₀ : ℝ) (B : CoreCptPiece I) :
    ContDiff ℝ ∞ (acptN I c₀ B) := by
  unfold acptN
  have h7 : ContDiff ℝ ∞ (fun p : E8 × E7 => p.1 7) := (EuclideanSpace.proj (𝕜 := ℝ) (7 : Fin 8)).contDiff.comp contDiff_fst
  exact acpt_contDiff_nMul (contDiff_const.add ((acpt_sqBall_contDiff _).comp (acpt_contDiff_q03.comp contDiff_fst)))
    (acpt_contDiff_nScale _ ((acpt_sqIcc_contDiff _ _).comp h7)
      (acpt_contDiff_v03.comp ((acpt_sqBall_contDiff _).comp contDiff_snd)))

/-- **`coreCptPsi_smooth'`**: smoothness of the core compact family, for valid pieces with `s₁ < s₂` of an input with
`r_c ≤ r₁`. -/
theorem coreCptPsi_smooth' (I : ConstructionInput) (c₀ Cy : ℝ) (B : CoreCptPiece I)
    (hB : CoreCptPieceOK0 I c₀ Cy B) (hr : Scales.rc I.P ≤ I.P.r1) (hs : B.s₁ < B.s₂) :
    ContMDiff 𝓘(ℝ, E8 × E7) 𝓘₇ ∞ (fun qv : E8 × E7 ↦ coreCptPsi I c₀ B qv.1 qv.2) := by
  have hok := hB
  obtain ⟨-, -, -, -, -, -, hz⟩ := hB
  have hmem : ∀ p : E8 × E7, B.zc + B.A (acptZ I c₀ B p) ∈ (extChartAt 𝓘₄ B.yc).target ∧
      I.P.gs * I.AH.r (cptChartY I B (acptZ I c₀ B p)) < Scales.rc I.P := fun p =>
    ⟨(hz _ (mem_closedBall_zero_iff.2 (acpt_z_mem I hok hs p.1 p.2))).1,
      (hz _ (mem_closedBall_zero_iff.2 (acpt_z_mem I hok hs p.1 p.2))).2.1⟩
  have hκ : ContMDiff 𝓘(ℝ, E8 × E7) 𝓘₄ ∞ (fun p => cptChartY I B (acptZ I c₀ B p)) := by
    have hg : ContMDiff 𝓘(ℝ, E8 × E7) 𝓘₄ ∞ (fun p => B.zc + B.A (acptZ I c₀ B p)) :=
      (contDiff_const.add (B.A.contDiff.comp (acpt_contDiff_Z I c₀ B))).contMDiff
    exact (contMDiffOn_extChartAt_symm B.yc).comp_contMDiff hg (fun p => (hmem p).1)
  have hy : ContMDiff 𝓘(ℝ, E8 × E7) 𝓘₇ ∞
      (fun p => (acptN I c₀ B p, cptChartY I B (acptZ I c₀ B p)) : E8 × E7 → E3 × I.AH.Y) := by
    intro x
    rw [core_contMDiffAt_iff']
    exact (acpt_contDiff_N I c₀ B).contMDiff.contMDiffAt.prodMk (hκ x)
  have hin : ∀ p : E8 × E7, (acptN I c₀ B p, cptChartY I B (acptZ I c₀ B p)) ∈ coreCoverOpens I.P I.AH :=
    fun p => lt_of_lt_of_le (hmem p).2 hr
  let f : E8 × E7 → CoreCover I.P I.AH := fun p => ⟨_, hin p⟩
  have hf : ContMDiff 𝓘(ℝ, E8 × E7) 𝓘₇ ∞ f :=
    (ContMDiff.subtypeVal_comp_iff (coreCoverOpens I.P I.AH) f).1 hy
  have : (fun qv : E8 × E7 ↦ coreCptPsi I c₀ B qv.1 qv.2) = coreMap I B.F ∘ f := by
    funext p
    simp only [Function.comp, coreCptPsi, toCoreCover]
    congr 1
    exact dif_pos (hin p)
  rw [this]
  exact (coreMap_smooth I B.F).comp hf

theorem acpt_continuous_rhoI (I : ConstructionInput) : Continuous (rhoI I) := by
  unfold rhoI
  exact (I.rM.continuous.max continuous_const).min continuous_const

theorem acpt_norm_le_parts (q : E8) : ‖q‖ ≤ ‖q03 q‖ + ‖q37 q‖ + |q 7| := by
  have h3 : ‖q03 q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
    unfold q03
    show ‖(WithLp.toLp 2 (fun a : Fin 3 ↦ q (Fin.castLE (by omega) a)) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = _
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    rfl
  have h4 : ‖q37 q‖ ^ 2 = q 3 ^ 2 + q 4 ^ 2 + q 5 ^ 2 + q 6 ^ 2 := by
    unfold q37
    show ‖(WithLp.toLp 2 (fun a : Fin 4 ↦ q ⟨a.1 + 3, by omega⟩) : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = _
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four]
    rfl
  have h8 : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 + q 4 ^ 2 + q 5 ^ 2 + q 6 ^ 2 + q 7 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_eight]
  apply le_of_sq_le_sq _ (by positivity)
  have := abs_nonneg (q 7)
  nlinarith [norm_nonneg (q03 q), norm_nonneg (q37 q), sq_abs (q 7), mul_nonneg (norm_nonneg (q03 q)) (norm_nonneg (q37 q)),
    mul_nonneg (norm_nonneg (q03 q)) this, mul_nonneg (norm_nonneg (q37 q)) this]

/-- **`coreCptKp_compact'`**: compactness of the parameter set (same extra hypotheses as `coreCptPsi_smooth'`). -/
theorem coreCptKp_compact' (I : ConstructionInput) (c₀ Cy : ℝ) (B : CoreCptPiece I)
    (hB : CoreCptPieceOK0 I c₀ Cy B) (hr : Scales.rc I.P ≤ I.P.r1) (hs : B.s₁ < B.s₂) :
    IsCompact (coreCptKp I c₀ B) := by
  have hsm := coreCptPsi_smooth' I c₀ Cy B hB hr hs
  have hz : ContMDiff 𝓘(ℝ, E8) 𝓘(ℝ, E8 × E7) ∞ (fun q : E8 => (q, (0 : E7))) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hcont : Continuous (fun q : E8 => coreCptPsi I c₀ B q 0) :=
    (hsm.comp hz).continuous
  have hq7 : Continuous (fun q : E8 => q 7) := (EuclideanSpace.proj (𝕜 := ℝ) (7 : Fin 8)).continuous
  have h1 : Continuous (fun q : E8 => ‖q03 q‖) := (acpt_contDiff_q03.continuous).norm
  have h2 : Continuous (fun q : E8 => ‖q37 q‖) := (acpt_contDiff_q37.continuous).norm
  have heq : coreCptKp I c₀ B = {q : E8 | ‖q03 q‖ ≤ B.δn} ∩ ({q : E8 | ‖q37 q‖ ≤ B.δz} ∩
      (((fun q : E8 => q 7) ⁻¹' Set.Icc B.s₁ B.s₂) ∩
        {q : E8 | q 7 = rhoI I (coreCptPsi I c₀ B q 0)})) := by
    ext q; simp only [coreCptKp, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
  have hclosed : IsClosed (coreCptKp I c₀ B) := by
    rw [heq]
    exact (isClosed_le h1 continuous_const).inter ((isClosed_le h2 continuous_const).inter
      ((isClosed_Icc.preimage hq7).inter (isClosed_eq hq7 ((acpt_continuous_rhoI I).comp hcont))))
  obtain ⟨hc, hδn, hδz, hs1, hs12, hs2, -⟩ := hB
  refine Metric.isCompact_of_isClosed_isBounded hclosed ((Metric.isBounded_closedBall (x := (0 : E8))
    (r := B.δn + B.δz + B.s₂)).subset fun q hq => ?_)
  obtain ⟨a, b, c, -⟩ := hq
  rw [mem_closedBall_zero_iff]
  have := acpt_norm_le_parts q
  have h7 : |q 7| ≤ B.s₂ := by rw [abs_le]; constructor <;> linarith [c.1, c.2]
  linarith

end Approx
end EinsteinSmallDiameter
