import EinsteinSmallDiameter.Approx.AtlasCptAux1
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux3
import EinsteinSmallDiameter.Approx.PointRefChartsAux1

/-!
# Core end chart family: smoothness and compactness

Helper lemmas (prefix `aend_`) for `coreEndPsi_smooth'`, `coreEndKp_compact'` (`AtlasFamilyLeavesEnd.lean`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem aend_contDiff_q36 : ContDiff ℝ ∞ q36 := by
  unfold q36
  exact (contDiff_piLp 2).2 fun i => (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1 + 3, by omega⟩ : Fin 8)).contDiff

/-- The scale of the chart: squashed `q₇`. -/
noncomputable def aendS {I : ConstructionInput} (B : CoreEndPiece I) (p : E8 × E7) : ℝ := sqIcc B.s₁ B.s₂ (p.1 7)

/-- The `x`-argument of `ghZ` in `coreEndPsi`. -/
noncomputable def aendX (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) (p : E8 × E7) : E3 :=
  B.xc + sqBall B.δx (q36 p.1) + ghκ I.P (aendS B p) • ghX3 (wProj (sqBall c₀ p.2))

/-- The angle argument of `ghZ` in `coreEndPsi`. -/
noncomputable def aendΨ (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) (p : E8 × E7) : ℝ :=
  sqIcc 0 (2 * Real.pi) (p.1 6) + ghκ I.P (aendS B p) * (wProj (sqBall c₀ p.2)).ofLp 0

/-- The `N`-argument of `coreEndPsi`. -/
noncomputable def aendN (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) (p : E8 × E7) : E3 :=
  (B.nc + sqBall B.δn (q03 p.1)) + chartT I.P (B.nc + sqBall B.δn (q03 p.1)) (aendS B p) (sqBall c₀ p.2)

theorem aend_eq (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) (p : E8 × E7) :
    coreEndPsi I c₀ B p.1 p.2 = coreMap I B.F (toCoreCover I B.d
      (aendN I c₀ B p, I.AH.endMap (ghZ B.north (aendX I c₀ B p) (aendΨ I c₀ B p)))) := rfl

theorem aend_contDiff_q7 : ContDiff ℝ ∞ (fun p : E8 × E7 => p.1 7) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (7 : Fin 8)).contDiff.comp contDiff_fst

theorem aend_contDiff_q6 : ContDiff ℝ ∞ (fun p : E8 × E7 => p.1 6) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (6 : Fin 8)).contDiff.comp contDiff_fst

theorem aend_contDiff_S {I : ConstructionInput} (B : CoreEndPiece I) : ContDiff ℝ ∞ (aendS B) :=
  (acpt_sqIcc_contDiff _ _).comp aend_contDiff_q7

theorem aend_contDiff_kappa (P : Params) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : X → ℝ}
    (hs : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ (fun x => ghκ P (s x)) := by
  unfold ghκ; exact hs.div_const _

theorem aend_contDiff_wv (c₀ : ℝ) : ContDiff ℝ ∞ (fun p : E8 × E7 => wProj (sqBall c₀ p.2)) :=
  wProj.contDiff.comp ((acpt_sqBall_contDiff _).comp contDiff_snd)

theorem aend_contDiff_X (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) :
    ContDiff ℝ ∞ (aendX I c₀ B) := by
  unfold aendX
  exact (contDiff_const.add ((acpt_sqBall_contDiff _).comp (aend_contDiff_q36.comp contDiff_fst))).add
    ((aend_contDiff_kappa I.P (aend_contDiff_S B)).smul (ghX3.contDiff.comp (aend_contDiff_wv c₀)))

theorem aend_contDiff_Ψ (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) :
    ContDiff ℝ ∞ (aendΨ I c₀ B) := by
  unfold aendΨ
  exact ((acpt_sqIcc_contDiff _ _).comp aend_contDiff_q6).add
    ((aend_contDiff_kappa I.P (aend_contDiff_S B)).mul
      ((u1_contDiff_coord4 0).comp (aend_contDiff_wv c₀)))

theorem aend_contDiff_N (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) :
    ContDiff ℝ ∞ (aendN I c₀ B) := by
  have ha : ContDiff ℝ ∞ (fun p : E8 × E7 => B.nc + sqBall B.δn (q03 p.1)) :=
    contDiff_const.add ((acpt_sqBall_contDiff _).comp (acpt_contDiff_q03.comp contDiff_fst))
  have hs := aend_contDiff_S B
  have hv : ContDiff ℝ ∞ (fun p : E8 × E7 => sqBall c₀ p.2) := (acpt_sqBall_contDiff _).comp contDiff_snd
  have ha' := fun i => ((contDiff_piLp 2).1 ha) i
  have ht := fun i : Fin 3 => ((contDiff_piLp 2).1 (tProj.contDiff.comp hv)) i
  unfold aendN
  refine ha.add ?_
  have e : ∀ p : E8 × E7, chartT I.P (B.nc + sqBall B.δn (q03 p.1)) (aendS B p) (sqBall c₀ p.2) =
      WithLp.toLp 2 ![aendS B p / I.P.LT * (tProj (sqBall c₀ p.2)) 0 +
        (B.nc + sqBall B.δn (q03 p.1)) 1 * (aendS B p / I.P.L3 * (tProj (sqBall c₀ p.2)) 2),
        aendS B p / I.P.L2 * (tProj (sqBall c₀ p.2)) 1, aendS B p / I.P.L3 * (tProj (sqBall c₀ p.2)) 2] := by
    intro p
    ext i; fin_cases i <;> simp [chartT, nMulL, lamScale] <;> ring
  simp_rw [e]
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    exact ((hs.div_const _).mul (ht 0)).add ((ha' 1).mul ((hs.div_const _).mul (ht 2)))
  · exact (hs.div_const _).mul (ht 1)
  · exact (hs.div_const _).mul (ht 2)

theorem aend_S_bounds {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) (p : E8 × E7) :
    3 / 4 * B.s₁ ≤ aendS B p ∧ aendS B p ≤ 9 / 8 * B.s₂ := by
  obtain ⟨-, -, -, hs1, hlt, hs12, -⟩ := hB
  obtain ⟨hl, hu⟩ := acpt_sqIcc_bounds hlt (p.1 7)
  unfold aendS
  constructor <;> linarith

theorem aend_X_mem {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) (p : E8 × E7) :
    aendX I c₀ B p ∈ B.xBall c₀ := by
  have hB' := hB
  obtain ⟨hc, hδn, hδx, hs1, hlt, hs12, -⟩ := hB'
  have hg := I.P.gs_pos
  obtain ⟨hl, hu⟩ := aend_S_bounds hB p
  have hS0 : 0 < aendS B p := by linarith
  have h1 := acpt_sqBall_norm_le hδx (q36 p.1)
  have h2 := acpt_sqBall_norm_le hc p.2
  have h3 : ‖ghX3 (wProj (sqBall c₀ p.2))‖ ≤ 3 / 2 * c₀ :=
    (norm_ghX3_le_X1 _).trans ((prc_wProj_norm_le _).trans h2)
  have hκ0 : 0 ≤ ghκ I.P (aendS B p) := by unfold ghκ; positivity
  have hκ : ghκ I.P (aendS B p) * (3 / 2 * c₀) ≤ c₀ * B.s₂ / I.P.gs := by
    unfold ghκ
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : c₀ * B.s₂ / I.P.gs * (8 * I.P.gs) = 8 * c₀ * B.s₂ := by field_simp
    rw [this]; nlinarith
  rw [CoreEndPiece.xBall, mem_closedBall, dist_eq_norm]
  have e : aendX I c₀ B p - B.xc = sqBall B.δx (q36 p.1) + ghκ I.P (aendS B p) • ghX3 (wProj (sqBall c₀ p.2)) := by
    unfold aendX; abel
  rw [e]
  calc _ ≤ ‖sqBall B.δx (q36 p.1)‖ + ‖ghκ I.P (aendS B p) • ghX3 (wProj (sqBall c₀ p.2))‖ := norm_add_le _ _
    _ ≤ 3 / 2 * B.δx + ghκ I.P (aendS B p) * (3 / 2 * c₀) := by
        rw [norm_smul, Real.norm_of_nonneg hκ0]
        gcongr
    _ ≤ _ := by linarith

/-- The `E3 × Y`-point of `coreEndPsi` (before `toCoreCover`). -/
noncomputable def aendP (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) (p : E8 × E7) : E3 × I.AH.Y :=
  (aendN I c₀ B p, I.AH.endMap (ghZ B.north (aendX I c₀ B p) (aendΨ I c₀ B p)))

theorem aend_dirac {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) (p : E8 × E7) :
    (if B.north then 0 < ‖aendX I c₀ B p‖ + aendX I c₀ B p 2
      else 0 < ‖aendX I c₀ B p‖ - aendX I c₀ B p 2) := by
  have hR1 := I.AH.two_lt_R₁
  have hB' := hB
  obtain ⟨-, -, -, -, -, -, -, hx, -⟩ := hB'
  obtain ⟨h1, -, h3⟩ := hx _ (aend_X_mem hB p)
  split_ifs at h3 ⊢ <;> linarith

theorem aend_sqNorm {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) (p : E8 × E7) :
    sqNorm (ghZ B.north (aendX I c₀ B p) (aendΨ I c₀ B p)) = ‖aendX I c₀ B p‖ :=
  (u1_ghZ_spec B.north _ _ (aend_dirac hB p)).1

theorem aend_R1 {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) (p : E8 × E7) :
    I.AH.R₁ < sqNorm (ghZ B.north (aendX I c₀ B p) (aendΨ I c₀ B p)) := by
  rw [aend_sqNorm hB]
  have hB' := hB
  obtain ⟨-, -, -, -, -, -, -, hx, -⟩ := hB'
  exact (hx _ (aend_X_mem hB p)).1

theorem aend_radius {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) (p : E8 × E7) :
    I.AH.r (aendP I c₀ B p).2 = ‖aendX I c₀ B p‖ := by
  unfold aendP
  rw [I.AH.r_endMap _ (aend_R1 hB p), aend_sqNorm hB]

theorem aend_in_cover {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) (p : E8 × E7) :
    aendP I c₀ B p ∈ coreCoverOpens I.P I.AH := by
  have hrc : 0 < Scales.rc I.P := by unfold Scales.rc; exact div_pos I.P.LT_pos (by norm_num)
  have hB' := hB
  obtain ⟨-, -, -, -, -, -, hr, -, hreg⟩ := hB'
  show I.P.gs * I.AH.r (aendP I c₀ B p).2 < I.P.r1
  rw [aend_radius hB]
  rcases hreg with h | h
  · linarith [h _ (aend_X_mem hB p)]
  · linarith [(h _ (aend_X_mem hB p)).2]

/-- The core-cover valued map of the family (`coreEndPsi = coreMap ∘ aendF`). -/
noncomputable def aendF (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) (p : E8 × E7) :
    CoreCover I.P I.AH := toCoreCover I B.d (aendP I c₀ B p)

theorem aend_psi_eq (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) (p : E8 × E7) :
    coreEndPsi I c₀ B p.1 p.2 = coreMap I B.F (aendF I c₀ B p) := rfl

theorem aendF_val {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) (p : E8 × E7) :
    (aendF I c₀ B p).1 = aendP I c₀ B p := by
  unfold aendF toCoreCover
  rw [dif_pos (aend_in_cover hB p)]

theorem aendF_smooth {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) :
    ContMDiff 𝓘(ℝ, E8 × E7) 𝓘₇ ∞ (aendF I c₀ B) := by
  have hdir := aend_dirac hB
  have hz := aend_R1 hB
  have hG : ∀ p, ContDiffAt ℝ ∞ (fun p => ghZ B.north (aendX I c₀ B p) (aendΨ I c₀ B p)) p := fun p =>
    ghZ_contDiffAt_X1 B.north _ _ p (aend_contDiff_X I c₀ B).contDiffAt (aend_contDiff_Ψ I c₀ B).contDiffAt (hdir p)
  have hY : ContMDiff 𝓘(ℝ, E8 × E7) 𝓘₄ ∞
      (fun p => I.AH.endMap (ghZ B.north (aendX I c₀ B p) (aendΨ I c₀ B p))) := fun p =>
    (endMap_contMDiffAt' I.AH (hz p)).comp p (hG p).contMDiffAt
  have hy : ContMDiff 𝓘(ℝ, E8 × E7) 𝓘₇ ∞ (aendP I c₀ B) := by
    intro x
    unfold aendP
    rw [core_contMDiffAt_iff']
    exact (aend_contDiff_N I c₀ B).contMDiff.contMDiffAt.prodMk (hY x)
  have hf : ContMDiff 𝓘(ℝ, E8 × E7) 𝓘₇ ∞ (fun p => (⟨aendP I c₀ B p, aend_in_cover hB p⟩ : CoreCover I.P I.AH)) :=
    (ContMDiff.subtypeVal_comp_iff (coreCoverOpens I.P I.AH) _).1 hy
  have : aendF I c₀ B = fun p => (⟨aendP I c₀ B p, aend_in_cover hB p⟩ : CoreCover I.P I.AH) := by
    funext p
    exact Subtype.ext (aendF_val hB p)
  rw [this]
  exact hf

/-- **`coreEndPsi_smooth'`**: smoothness of the core end family on valid pieces. -/
theorem coreEndPsi_smooth' (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) (hB : CoreEndPieceOK I c₀ B) :
    ContMDiff 𝓘(ℝ, E8 × E7) 𝓘₇ ∞ (fun qv : E8 × E7 ↦ coreEndPsi I c₀ B qv.1 qv.2) :=
  (coreMap_smooth I B.F).comp (aendF_smooth hB)

theorem aend_norm_le_parts (q : E8) : ‖q‖ ≤ ‖q03 q‖ + ‖q36 q‖ + |q 6| + |q 7| := by
  have h3 : ‖q03 q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
    unfold q03
    show ‖(WithLp.toLp 2 (fun a : Fin 3 ↦ q (Fin.castLE (by omega) a)) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = _
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    rfl
  have h4 : ‖q36 q‖ ^ 2 = q 3 ^ 2 + q 4 ^ 2 + q 5 ^ 2 := by
    unfold q36
    show ‖(WithLp.toLp 2 (fun a : Fin 3 ↦ q ⟨a.1 + 3, by omega⟩) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = _
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    rfl
  have h8 : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 + q 4 ^ 2 + q 5 ^ 2 + q 6 ^ 2 + q 7 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_eight]
  apply le_of_sq_le_sq _ (by positivity)
  have a6 := abs_nonneg (q 6)
  have a7 := abs_nonneg (q 7)
  have n3 := norm_nonneg (q03 q)
  have n4 := norm_nonneg (q36 q)
  nlinarith [sq_abs (q 6), sq_abs (q 7), mul_nonneg n3 n4, mul_nonneg n3 a6, mul_nonneg n3 a7,
    mul_nonneg n4 a6, mul_nonneg n4 a7, mul_nonneg a6 a7]

/-- **`coreEndKp_compact'`**: compactness of the parameter set. -/
theorem coreEndKp_compact' (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) (hB : CoreEndPieceOK I c₀ B) :
    IsCompact (coreEndKp I c₀ B) := by
  have hsm := coreEndPsi_smooth' I c₀ B hB
  have hz : ContMDiff 𝓘(ℝ, E8) 𝓘(ℝ, E8 × E7) ∞ (fun q : E8 => (q, (0 : E7))) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hcont : Continuous (fun q : E8 => coreEndPsi I c₀ B q 0) :=
    (hsm.comp hz).continuous
  have hq7 : Continuous (fun q : E8 => q 7) := (EuclideanSpace.proj (𝕜 := ℝ) (7 : Fin 8)).continuous
  have h1 : Continuous (fun q : E8 => ‖q03 q‖) := (acpt_contDiff_q03.continuous).norm
  have h2 : Continuous (fun q : E8 => ‖q36 q‖) := (aend_contDiff_q36.continuous).norm
  have hq6 : Continuous (fun q : E8 => q 6) := (EuclideanSpace.proj (𝕜 := ℝ) (6 : Fin 8)).continuous
  have heq : coreEndKp I c₀ B = {q : E8 | ‖q03 q‖ ≤ B.δn} ∩ ({q : E8 | ‖q36 q‖ ≤ B.δx} ∩
      (((fun q : E8 => q 6) ⁻¹' Set.Icc 0 (2 * Real.pi)) ∩ (((fun q : E8 => q 7) ⁻¹' Set.Icc B.s₁ B.s₂) ∩
        {q : E8 | q 7 = rhoI I (coreEndPsi I c₀ B q 0)}))) := by
    ext q; simp only [coreEndKp, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, and_assoc]
  have hclosed : IsClosed (coreEndKp I c₀ B) := by
    rw [heq]
    exact (isClosed_le h1 continuous_const).inter ((isClosed_le h2 continuous_const).inter
      ((isClosed_Icc.preimage hq6).inter ((isClosed_Icc.preimage hq7).inter
        (isClosed_eq hq7 ((acpt_continuous_rhoI I).comp hcont)))))
  obtain ⟨hc, hδn, hδx, hs1, hlt, hs12, -⟩ := hB
  refine Metric.isCompact_of_isClosed_isBounded hclosed ((Metric.isBounded_closedBall (x := (0 : E8))
    (r := B.δn + B.δx + 2 * Real.pi + B.s₂)).subset fun q hq => ?_)
  obtain ⟨a, b, c, d, -⟩ := hq
  rw [mem_closedBall_zero_iff]
  have := aend_norm_le_parts q
  have h6 : |q 6| ≤ 2 * Real.pi := by rw [abs_le]; constructor <;> linarith [c.1, c.2, Real.pi_pos]
  have h7 : |q 7| ≤ B.s₂ := by rw [abs_le]; constructor <;> linarith [d.1, d.2]
  linarith

end Approx
end EinsteinSmallDiameter
