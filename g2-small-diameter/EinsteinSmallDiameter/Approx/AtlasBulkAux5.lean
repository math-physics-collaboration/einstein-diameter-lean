import EinsteinSmallDiameter.Approx.AtlasBulkAux2
import EinsteinSmallDiameter.Approx.AtlasBulkAux3
import EinsteinSmallDiameter.Approx.AtlasBulkAux4
import EinsteinSmallDiameter.Approx.AtlasCptAux1
import TauCeti.Geometry.Manifold.Flow.Basic

/-!
# Bulk atlas, auxiliary 5: the horizontal flow, `bulkPsi_smooth`, `bulkKp_compact`

`abx_flowDomain`: if `r_min(π p) > R + 2|w|` and `m̃|w| ≤ 1/10`, the maximal integral curve of the horizontal field
`hLift w` through `p` is defined on `[0, 1]`. Proof: the maximal interval `J` is open and an interval; if `1 ∉ J`, the
trajectory stays in the compact set `{r ≥ r_min(π p) − 2|w|, |toE6 π| ≤ ρ}` on `J ∩ [0, 1)` (Grönwall for the coordinates, the
`2`-Lipschitz estimate of `r_min` by continuous induction), contradicting the escape theorem of Tau Ceti.
Then: the two flows of `bulkPsi` exist for every parameter of `E8 × E7` (margin of `BulkPieceOK`), `abx_bulkPsi_smooth`,
`abx_bulkKp_compact`.
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The horizontal vector field `hLift w` on the bulk cover, for fixed `w`. -/
noncomputable def hVec (I : ConstructionInput) (w : E6) : (q : BulkCover I.D) → TangentSpace 𝓘₇ q :=
  fun q => hLift I w q

theorem abx_hVec_smooth (I : ConstructionInput) (w : E6) :
    ContMDiff 𝓘₇ (𝓘₇).tangent ∞
      (fun q : BulkCover I.D => (⟨q, hVec I w q⟩ : TangentBundle 𝓘₇ (BulkCover I.D))) :=
  (abx_hLift_smooth I).comp (contMDiff_const.prodMk contMDiff_id)

theorem abx_hVec_smooth1 (I : ConstructionInput) (w : E6) :
    ContMDiff 𝓘₇ (𝓘₇).tangent 1
      (fun q : BulkCover I.D => (⟨q, hVec I w q⟩ : TangentBundle 𝓘₇ (BulkCover I.D))) :=
  (abx_hVec_smooth I w).of_le (by simp)

theorem abx_u_contDiffAt (I : ConstructionInput) (w : E6) (p : BulkCover I.D) {t : ℝ}
    (ht : (t, p) ∈ TauCeti.flowDomain (hVec I w)) :
    ContDiffAt ℝ ∞ (fun s => toE6 (bulkProj I.D (TauCeti.flowOf (hVec I w) s p))) t := by
  have hv := abx_hVec_smooth I w
  have hdom : TauCeti.flowDomain (hVec I w) ∈ 𝓝 (t, p) :=
    (TauCeti.isOpen_flowDomain (abx_hVec_smooth1 I w)).mem_nhds ht
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇ ∞
      (fun q : ℝ × BulkCover I.D => TauCeti.flowOf (hVec I w) q.1 q.2) (t, p) :=
    (TauCeti.contMDiffOn_flowOf (n := ⊤) le_top hv).contMDiffAt hdom
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘₇) ∞ (fun s : ℝ => (s, p)) t :=
    contMDiffAt_id.prodMk contMDiffAt_const
  have h3 : ContMDiff 𝓘₇ 𝓘(ℝ, E6) ∞ (fun q : BulkCover I.D => toE6 (bulkProj I.D q)) :=
    contMDiff_toE6.comp (BulkTorsion.bt_bulkProj_smooth I.D)
  have h4 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘₇ ∞ (fun s : ℝ => TauCeti.flowOf (hVec I w) s p) t :=
    ContMDiffAt.comp (f := fun s : ℝ => (s, p)) t h1 h2
  exact (contMDiffAt_iff_contDiffAt).1
    (ContMDiffAt.comp (g := fun q : BulkCover I.D => toE6 (bulkProj I.D q))
      (f := fun s : ℝ => TauCeti.flowOf (hVec I w) s p) t (h3 _) h4)

/-- **`r_min` along the horizontal flow.** If the flow through `p` is defined at time `t₀ ≥ 0` and `m̃|w| ≤ 1/10`, then
`r_min(π(flow_t p)) ≥ r_min(π p) − 2|w| t` for `t ∈ [0, t₀]` (continuous induction with the `2`-Lipschitz estimate). -/
theorem abx_rmin_along (I : ConstructionInput) (w : E6) (p : BulkCover I.D)
    (hmt : Scales.mt I.P * ‖w‖ ≤ 1 / 10) {t₀ : ℝ} (ht₀ : (t₀, p) ∈ TauCeti.flowDomain (hVec I w))
    (ht₀0 : 0 ≤ t₀) : ∀ t ∈ Icc (0 : ℝ) t₀,
      rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) - 2 * ‖w‖ * t ≤
        rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (TauCeti.flowOf (hVec I w) t p)) := by
  have hv1 := abx_hVec_smooth1 I w
  have hw := norm_nonneg w
  set Jt : Set ℝ := {t | (t, p) ∈ TauCeti.flowDomain (hVec I w)} with hJt
  have hJo : IsOpen Jt :=
    (TauCeti.isOpen_flowDomain hv1).preimage (continuous_id.prodMk continuous_const)
  have hJc : Jt.OrdConnected := TauCeti.ordConnected_setOf_mem_flowDomain (hVec I w) p
  have h0 : (0 : ℝ) ∈ Jt := TauCeti.mem_flowDomain_zero hv1 p
  set γ : ℝ → BulkCover I.D := fun s => TauCeti.flowOf (hVec I w) s p with hγdef
  have hγ : IsMIntegralCurveOn (I := 𝓘₇) γ (hVec I w) Jt := TauCeti.isMIntegralCurveOn_flowOf hv1 p
  set u : ℝ → E6 := fun s => toE6 (bulkProj I.D (γ s)) with hudef
  have hd : ∀ t ∈ Jt, HasDerivAt u (abxF I.P w (u t)) t := by
    intro t ht
    have := abx_u_hasDerivAt I w hJo hγ ht
    simpa [abxF, hudef] using this
  have hu0 : u 0 = toE6 (bulkProj I.D p) := by simp [hudef, hγdef]
  set φ : ℝ → ℝ := fun t => rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm (u t)) with hφdef
  have hφ0 : φ 0 = rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) := by simp [hφdef, hu0]
  have hφt : ∀ t, φ t = rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (TauCeti.flowOf (hVec I w) t p)) := by
    intro t; simp [hφdef, hudef, hγdef]
  have hcont : ∀ t ∈ Jt, ContinuousAt u t := fun t ht => (hd t ht).continuousAt
  have hφc : ∀ t ∈ Jt, ContinuousAt φ t := by
    intro t ht
    exact ((continuous_rmin I.P.L2_pos I.P.L3_pos I.P.LT_pos).comp
      continuous_toE6_symm).continuousAt.comp (hcont t ht)
  have hmt0 : 0 ≤ Scales.mt I.P := by
    have := I.P.LT_pos; have := I.P.L2_pos; have := I.P.L3_pos
    unfold Scales.mt; positivity
  have hsub : Icc (0 : ℝ) t₀ ⊆ Jt := hJc.out h0 ht₀
  have key : Icc (0 : ℝ) t₀ ⊆ {t | φ 0 - 2 * ‖w‖ * t ≤ φ t} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt (s := {t | φ 0 - 2 * ‖w‖ * t ≤ φ t}) ?_ ?_ ?_
    · have hcon : ContinuousOn (fun t => φ t + 2 * ‖w‖ * t - φ 0) (Icc 0 t₀) := fun t ht =>
        (((hφc t (hsub ht)).add (continuousAt_id.const_mul _)).sub continuousAt_const).continuousWithinAt
      have := hcon.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
      rw [inter_comm]
      convert this using 2
      ext t
      simp only [mem_setOf_eq, mem_preimage, mem_Ici]
      constructor <;> intro h <;> linarith
    · simp
    · intro x hx y hy
      have hxJ : x ∈ Jt := hsub ⟨hx.2.1, hx.2.2.le⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJo x hxJ
      set lam : ℝ := min (min (y - x) 1) (ε / 2) with hlam
      have hlam0 : 0 < lam := lt_min (lt_min (by simpa using hy) one_pos) (half_pos hε)
      have hl1 : lam ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      have hly : lam ≤ y - x := (min_le_left _ _).trans (min_le_left _ _)
      have hle : lam ≤ ε / 2 := min_le_right _ _
      have hIcc : Icc (x - lam / 4) (x + 5 / 4 * lam) ⊆ Jt := by
        intro t ht
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> nlinarith [ht.1, ht.2]
      have hmt' : Scales.mt I.P * (lam * ‖w‖) ≤ 1 / 10 := by
        calc Scales.mt I.P * (lam * ‖w‖) ≤ Scales.mt I.P * (1 * ‖w‖) := by
              gcongr
          _ ≤ 1 / 10 := by simpa using hmt
      have hstep := abx_rmin_step I.P w u x lam hlam0
        (fun t ht => abx_u_contDiffAt I w p (hIcc ht)) (fun t ht => hd t (hIcc ht)) hmt'
      have hstep' : φ x - 2 * (lam * ‖w‖) ≤ φ (x + lam) := by
        have := (abs_le.1 hstep).1
        simp only [hφdef]
        linarith
      refine ⟨x + lam, ?_, by linarith, by linarith⟩
      show φ 0 - 2 * ‖w‖ * (x + lam) ≤ φ (x + lam)
      have hx' : φ 0 - 2 * ‖w‖ * x ≤ φ x := hx.1
      nlinarith
  intro t ht
  have := key ht
  rw [← hφt, ← hφ0]
  exact this

theorem abx_flowDomain (I : ConstructionInput) (w : E6) (p : BulkCover I.D)
    (hm : I.P.R + 2 * ‖w‖ < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p))
    (hmt : Scales.mt I.P * ‖w‖ ≤ 1 / 10) :
    ((1 : ℝ), p) ∈ TauCeti.flowDomain (hVec I w) := by
  have hv1 := abx_hVec_smooth1 I w
  have hw := norm_nonneg w
  set Jt : Set ℝ := {t | (t, p) ∈ TauCeti.flowDomain (hVec I w)} with hJt
  have hJo : IsOpen Jt :=
    (TauCeti.isOpen_flowDomain hv1).preimage (continuous_id.prodMk continuous_const)
  have hJc : Jt.OrdConnected := TauCeti.ordConnected_setOf_mem_flowDomain (hVec I w) p
  have h0 : (0 : ℝ) ∈ Jt := TauCeti.mem_flowDomain_zero hv1 p
  by_contra h1
  have hlt : ∀ t ∈ Jt, t < 1 := fun t ht => by
    by_contra hge
    push_neg at hge
    exact h1 (hJc.out h0 ht ⟨zero_le_one, hge⟩)
  have hne : Jt.Nonempty := ⟨0, h0⟩
  have hbdd : BddAbove Jt := ⟨1, fun t ht => (hlt t ht).le⟩
  set b := sSup Jt with hbdef
  have hb : IsLUB Jt b := isLUB_csSup hne hbdd
  have hb0 : 0 < b := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJo 0 h0
    have : ε / 2 ∈ Jt := hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)
    exact lt_of_lt_of_le (half_pos hε) (hb.1 this)
  set γ : ℝ → BulkCover I.D := fun s => TauCeti.flowOf (hVec I w) s p with hγdef
  have hγ : IsMIntegralCurveOn (I := 𝓘₇) γ (hVec I w) Jt := TauCeti.isMIntegralCurveOn_flowOf hv1 p
  set u : ℝ → E6 := fun s => toE6 (bulkProj I.D (γ s)) with hudef
  have hd : ∀ t ∈ Jt, HasDerivAt u (abxF I.P w (u t)) t := by
    intro t ht
    have := abx_u_hasDerivAt I w hJo hγ ht
    simpa [abxF, hudef] using this
  have hu0 : u 0 = toE6 (bulkProj I.D p) := by simp [hudef, hγdef]
  set c : ℝ := rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) - 2 * ‖w‖ with hc
  have hcR : I.P.R < c := by rw [hc]; linarith
  set ρ : ℝ := (‖toE6 (bulkProj I.D p)‖ + 1) *
    Real.exp (12 * ‖w‖ * (I.P.LT⁻¹ + I.P.L2⁻¹ + I.P.L3⁻¹) + 1) with hρ
  have hK := abx_compact I hcR ρ
  have hprior : ∀ t ∈ Jt, 0 ≤ t → TauCeti.flowOf (hVec I w) t p ∈
      {q : BulkCover I.D | c ≤ rTot I.D q ∧ ‖toE6 (bulkProj I.D q)‖ ≤ ρ} := by
    intro t ht ht0
    have hsub : Icc (0 : ℝ) t ⊆ Jt := hJc.out h0 ht
    constructor
    · have h2 := abx_rmin_along I w p hmt ht ht0 t ⟨ht0, le_rfl⟩
      have h1t := hlt t ht
      show c ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (TauCeti.flowOf (hVec I w) t p))
      rw [hc]
      nlinarith
    · have := abx_gronwall I.P w u t ht0 (hlt t ht).le (fun s hs => hd s (hsub hs)) t ⟨ht0, le_rfl⟩
      rw [hu0] at this
      exact this
  have hesc := TauCeti.eventually_flowOf_notMem hv1 hb hK
  obtain ⟨t, ht1, ht2⟩ := (hesc.and (Ioo_mem_nhdsLT hb0)).exists
  obtain ⟨t', ht', htt'⟩ := exists_lt_of_lt_csSup hne ht2.2
  have htJ : t ∈ Jt := hJc.out h0 ht' ⟨ht2.1.le, htt'.le⟩
  exact ht1 (hprior t htJ ht2.1.le)


theorem abx_hFlow_eq (I : ConstructionInput) (w : E6) (p : BulkCover I.D) :
    hFlow I w p = TauCeti.flowOf (hVec I w) 1 p := by
  unfold hFlow
  have := TauCeti.flowOf_verticalField (J := 𝓘(ℝ, E6)) (v := fun w => hVec I w) (a := w)
    (abx_hVec_smooth1 I w) 1 p
  exact congrArg Prod.snd this

theorem abx_hFlow_smoothAt (I : ConstructionInput) (w₀ : E6) (p₀ : BulkCover I.D)
    (hdom : ((1 : ℝ), p₀) ∈ TauCeti.flowDomain (hVec I w₀)) :
    ContMDiffAt (𝓘(ℝ, E6).prod 𝓘₇) 𝓘₇ ∞ (fun z : E6 × BulkCover I.D => hFlow I z.1 z.2) (w₀, p₀) := by
  have h := TauCeti.contMDiffAt_flowOf_param (J := 𝓘(ℝ, E6)) (v := fun w => hVec I w) (n := ⊤)
    le_top (abx_hLift_smooth I) hdom
  have h2 : ContMDiffAt (𝓘(ℝ, E6).prod 𝓘₇) (𝓘(ℝ, E6).prod (𝓘(ℝ, ℝ).prod 𝓘₇)) ∞
      (fun z : E6 × BulkCover I.D => (z.1, (1 : ℝ), z.2)) (w₀, p₀) :=
    contMDiffAt_fst.prodMk (contMDiffAt_const.prodMk contMDiffAt_snd)
  have h3 : ContMDiffAt (𝓘(ℝ, E6).prod 𝓘₇) 𝓘₇ ∞
      (fun z : E6 × BulkCover I.D => TauCeti.flowOf (hVec I z.1) 1 z.2) (w₀, p₀) := h.comp (w₀, p₀) h2
  exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => abx_hFlow_eq I z.1 z.2)

theorem abx_rotB_smooth (I : ConstructionInput) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇ ∞ (fun z : ℝ × BulkCover I.D => rotB I z.1 z.2) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇ ∞
      (fun z : ℝ × BulkCover I.D => ((rotB I z.1 z.2 : BulkCover I.D) : I.D.P)) :=
    I.D.rot_smooth_joint.comp (contMDiff_fst.prodMk (contMDiff_subtypeVal.comp contMDiff_snd))
  exact (ContMDiff.subtypeVal_comp_iff (bulkCoverOpens I.D) _).1 h

theorem abx_proj_rotB (I : ConstructionInput) (t : ℝ) (p : BulkCover I.D) :
    bulkProj I.D (rotB I t p) = bulkProj I.D p := by
  show ((I.D.proj (I.D.rot t p.1) : HcircOpens) : H) = ((I.D.proj p.1 : HcircOpens) : H)
  rw [I.D.proj_rot]

theorem abx_v16_norm (v : E7) : ‖v16 v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have h1 : ‖v16 v‖ ^ 2 = ∑ a : Fin 6, (E7.coord a.succ v) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v16, Real.norm_eq_abs]
  have h2 : ‖v‖ ^ 2 = ∑ i : Fin 7, (E7.coord i v) ^ 2 := by
    rw [E7.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]
  exact (le_add_of_nonneg_left (sq_nonneg (E7.coord 0 v))).trans_eq
    (Fin.sum_univ_succ (fun i : Fin 7 => (E7.coord i v) ^ 2)).symm

theorem abx_q06_contDiff : ContDiff ℝ ∞ q06 := by
  unfold q06
  rw [contDiff_piLp]
  intro i
  exact (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castLE (by omega) i : Fin 8)).contDiff


theorem abx_R_lt_rc (P : Params) : P.R < Scales.rc P := by
  unfold Scales.rc
  have := P.R_lt_LT
  have := P.R_pos
  linarith

theorem abx_mt_nonneg (P : Params) : 0 ≤ Scales.mt P := by
  have := P.LT_pos; have := P.L2_pos; have := P.L3_pos
  unfold Scales.mt; positivity

/-- The first flow of `bulkPsi` exists for time `1`, and loses at most `3δ` of `r_min`. -/
theorem abx_bulk_margin_first (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B)
    (q : E8) :
    ((1 : ℝ), B.p₀) ∈ TauCeti.flowDomain (hVec I (sqBall B.δ (q06 q))) ∧
      rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D B.p₀) - 3 * B.δ ≤
        rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (hFlow I (sqBall B.δ (q06 q)) B.p₀)) := by
  obtain ⟨hc0, hδ, hs1, hs12, hs2, hmar⟩ := hB
  set w := sqBall B.δ (q06 q) with hw
  have hwn : ‖w‖ ≤ 3 / 2 * B.δ := acpt_sqBall_norm_le hδ _
  set r0 := rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D B.p₀) with hr0
  have hmt0 := abx_mt_nonneg I.P
  have hrc := abx_R_lt_rc I.P
  have hcs : 0 < c₀ * B.s₂ := mul_pos hc0 (by linarith)
  have hrc0 : 0 ≤ Scales.rc I.P := by unfold Scales.rc; have := I.P.LT_pos; positivity
  have h8 : 8 * B.δ ≤ r0 := by nlinarith
  have hmr : Scales.mt I.P * r0 ≤ 9 / 32 := rml_mt_rmin_le I.P _
  have hmt : Scales.mt I.P * ‖w‖ ≤ 1 / 10 := by
    have : ‖w‖ ≤ 3 / 16 * r0 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hmt0]
  have hm : I.P.R + 2 * ‖w‖ < r0 := by nlinarith
  have hdom := abx_flowDomain I w B.p₀ hm hmt
  refine ⟨hdom, ?_⟩
  have h2 := abx_rmin_along I w B.p₀ hmt hdom zero_le_one 1 ⟨zero_le_one, le_rfl⟩
  rw [abx_hFlow_eq]
  nlinarith

/-- The second flow of `bulkPsi` exists for time `1`. -/
theorem abx_bulk_margin_second (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B)
    (q : E8) (v : E7) :
    ((1 : ℝ), bulkCentre I B q) ∈
      TauCeti.flowDomain (hVec I (sqIcc B.s₁ B.s₂ (q 7) • v16 (sqBall c₀ v))) := by
  have hB' := hB
  obtain ⟨hc0, hδ, hs1, hs12, hs2, hmar⟩ := hB'
  obtain ⟨-, hrm⟩ := abx_bulk_margin_first I c₀ B hB q
  set w := sqIcc B.s₁ B.s₂ (q 7) • v16 (sqBall c₀ v) with hw
  set r0 := rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D B.p₀) with hr0
  have hs : 0 < B.s₂ - B.s₁ := by linarith
  have hsb := acpt_sqIcc_bounds hB.2.2.2.1 (q 7)
  have hsq : |sqIcc B.s₁ B.s₂ (q 7)| ≤ 5 / 4 * B.s₂ := by
    rw [abs_le]
    constructor <;> nlinarith [hsb.1, hsb.2]
  have hvn : ‖v16 (sqBall c₀ v)‖ ≤ 3 / 2 * c₀ :=
    (abx_v16_norm _).trans (acpt_sqBall_norm_le hc0 v)
  have hwn : ‖w‖ ≤ 2 * (c₀ * B.s₂) := by
    rw [hw, norm_smul, Real.norm_eq_abs]
    calc |sqIcc B.s₁ B.s₂ (q 7)| * ‖v16 (sqBall c₀ v)‖ ≤ (5 / 4 * B.s₂) * (3 / 2 * c₀) :=
          mul_le_mul hsq hvn (norm_nonneg _) (by linarith)
      _ ≤ 2 * (c₀ * B.s₂) := by nlinarith [mul_pos hc0 (by linarith : 0 < B.s₂)]
  have hcs : 0 < c₀ * B.s₂ := mul_pos hc0 (by linarith)
  have hmt0 := abx_mt_nonneg I.P
  have hrc := abx_R_lt_rc I.P
  have hrc0 : 0 ≤ Scales.rc I.P := by unfold Scales.rc; have := I.P.LT_pos; positivity
  have hmr : Scales.mt I.P * r0 ≤ 9 / 32 := rml_mt_rmin_le I.P _
  have h8 : 16 * (c₀ * B.s₂) ≤ r0 := by nlinarith [hB.2.1]
  have hmt : Scales.mt I.P * ‖w‖ ≤ 1 / 10 := by
    have : ‖w‖ ≤ 1 / 8 * r0 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hmt0]
  have hcen : bulkProj I.D (bulkCentre I B q) = bulkProj I.D (hFlow I (sqBall B.δ (q06 q)) B.p₀) :=
    abx_proj_rotB I _ _
  have hm : I.P.R + 2 * ‖w‖ < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (bulkCentre I B q)) := by
    rw [hcen]
    nlinarith [hB.2.1]
  exact abx_flowDomain I w _ hm hmt

theorem abx_v16_contDiff : ContDiff ℝ ∞ v16 := by
  unfold v16
  rw [contDiff_piLp]
  intro a
  exact (E7.coord a.succ).contDiff

/-- **`bulkPsi_smooth`**: the bulk family of a valid piece is smooth on `E8 × E7`. -/
theorem abx_bulkPsi_smooth (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B) :
    ContMDiff 𝓘(ℝ, E8 × E7) 𝓘₇ ∞ (fun qv : E8 × E7 ↦ bulkPsi I c₀ B qv.1 qv.2) := by
  intro z₀
  have hcen : ContMDiffAt 𝓘(ℝ, E8 × E7) 𝓘₇ ∞ (fun z : E8 × E7 => bulkCentre I B z.1) z₀ := by
    have hw : ContDiff ℝ ∞ (fun z : E8 × E7 => sqBall B.δ (q06 z.1)) :=
      (acpt_sqBall_contDiff _).comp (abx_q06_contDiff.comp contDiff_fst)
    have h1 : ContMDiffAt 𝓘(ℝ, E8 × E7) (𝓘(ℝ, E6).prod 𝓘₇) ∞
        (fun z : E8 × E7 => (sqBall B.δ (q06 z.1), B.p₀)) z₀ :=
      hw.contMDiff.contMDiffAt.prodMk contMDiffAt_const
    have h2 := (abx_hFlow_smoothAt I _ _ (abx_bulk_margin_first I c₀ B hB z₀.1).1).comp z₀ h1
    have hq6 : ContDiff ℝ ∞ (fun z : E8 × E7 => z.1 6) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (6 : Fin 8)).contDiff.comp contDiff_fst
    have h3 : ContMDiffAt 𝓘(ℝ, E8 × E7) 𝓘(ℝ, ℝ) ∞
        (fun z : E8 × E7 => sqIcc 0 (2 * Real.pi) (z.1 6)) z₀ :=
      ((acpt_sqIcc_contDiff _ _).comp hq6).contMDiff.contMDiffAt
    exact (abx_rotB_smooth I).contMDiffAt.comp z₀ (h3.prodMk h2)
  have hq7 : ContDiff ℝ ∞ (fun z : E8 × E7 => z.1 7) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (7 : Fin 8)).contDiff.comp contDiff_fst
  have hw2 : ContDiff ℝ ∞ (fun z : E8 × E7 =>
      sqIcc B.s₁ B.s₂ (z.1 7) • v16 (sqBall c₀ z.2)) := by
    refine ContDiff.smul ((acpt_sqIcc_contDiff _ _).comp hq7)
      (abx_v16_contDiff.comp ((acpt_sqBall_contDiff _).comp contDiff_snd))
  have h1 : ContMDiffAt 𝓘(ℝ, E8 × E7) (𝓘(ℝ, E6).prod 𝓘₇) ∞
      (fun z : E8 × E7 => (sqIcc B.s₁ B.s₂ (z.1 7) • v16 (sqBall c₀ z.2), bulkCentre I B z.1)) z₀ :=
    hw2.contMDiff.contMDiffAt.prodMk hcen
  have h2 := (abx_hFlow_smoothAt I _ _ (abx_bulk_margin_second I c₀ B hB z₀.1 z₀.2)).comp z₀ h1
  have h3 : ContMDiffAt 𝓘(ℝ, E8 × E7) 𝓘(ℝ, ℝ) ∞
      (fun z : E8 × E7 => sqIcc B.s₁ B.s₂ (z.1 7) * E7.coord 0 (sqBall c₀ z.2) / I.P.gs) z₀ := by
    refine (ContDiff.div_const (ContDiff.mul ?_ ?_) _).contMDiff.contMDiffAt
    · exact (acpt_sqIcc_contDiff _ _).comp hq7
    · exact (E7.coord 0).contDiff.comp ((acpt_sqBall_contDiff _).comp contDiff_snd)
  exact (bulkMap_smooth I).contMDiffAt.comp z₀ ((abx_rotB_smooth I).contMDiffAt.comp z₀ (h3.prodMk h2))


theorem abx_E8_norm_sq (q : E8) :
    ‖q‖ ^ 2 = ‖q06 q‖ ^ 2 + q 6 ^ 2 + q 7 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have : ∀ a : Fin 6, (q06 q) a = q (Fin.castLE (by omega) a) := fun a => rfl
  simp only [this]
  have e1 : ∀ a : Fin 6, Fin.castLE (by omega : 6 ≤ 8) a = Fin.castSucc (Fin.castSucc a) := fun a => rfl
  simp only [e1]
  rfl

/-- **`bulkKp_compact`**: the parameter set of a valid bulk piece is compact. -/
theorem abx_bulkKp_compact (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B) :
    IsCompact (bulkKp I c₀ B) := by
  have hcont : Continuous (fun qv : E8 × E7 => bulkPsi I c₀ B qv.1 qv.2) :=
    (abx_bulkPsi_smooth I c₀ B hB).continuous
  have hc : Continuous (fun q : E8 => bulkPsi I c₀ B q 0) :=
    Continuous.comp (g := fun qv : E8 × E7 => bulkPsi I c₀ B qv.1 qv.2) (f := fun q : E8 => (q, (0 : E7)))
      hcont (continuous_id.prodMk continuous_const)
  have hρ : Continuous (fun q : E8 => rhoI I (bulkPsi I c₀ B q 0)) := by
    unfold rhoI
    exact ((I.rM.continuous.comp hc).max continuous_const).min continuous_const
  have h6 : Continuous (fun q : E8 => q 6) := (EuclideanSpace.proj (𝕜 := ℝ) (6 : Fin 8)).continuous
  have h7 : Continuous (fun q : E8 => q 7) := (EuclideanSpace.proj (𝕜 := ℝ) (7 : Fin 8)).continuous
  have hclosed : IsClosed (bulkKp I c₀ B) := by
    have e : bulkKp I c₀ B = {q : E8 | ‖q06 q‖ ≤ B.δ} ∩ ({q : E8 | q 6 ∈ Icc 0 (2 * Real.pi)} ∩
        ({q : E8 | q 7 ∈ Icc B.s₁ B.s₂} ∩ {q : E8 | q 7 = rhoI I (bulkPsi I c₀ B q 0)})) := by
      ext q; simp [bulkKp]
    rw [e]
    refine (isClosed_le abx_q06_contDiff.continuous.norm continuous_const).inter
      ((isClosed_Icc.preimage h6).inter ((isClosed_Icc.preimage h7).inter (isClosed_eq h7 hρ)))
  have hbdd : Bornology.IsBounded (bulkKp I c₀ B) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : E8)]
    refine ⟨B.δ + 2 * Real.pi + B.s₂, fun q hq => ?_⟩
    obtain ⟨h1, h2, h3, -⟩ := hq
    rw [mem_closedBall_zero_iff]
    have hδ : 0 ≤ B.δ := (norm_nonneg _).trans h1
    have hs2 : 0 ≤ B.s₂ := by linarith [hB.2.2.1, hB.2.2.2.1]
    apply le_of_sq_le_sq _ (by positivity)
    rw [abx_E8_norm_sq]
    have a1 : ‖q06 q‖ ^ 2 ≤ B.δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have a2 : q 6 ^ 2 ≤ (2 * Real.pi) ^ 2 := by nlinarith [h2.1, h2.2, Real.pi_pos]
    have a3 : q 7 ^ 2 ≤ B.s₂ ^ 2 := by nlinarith [h3.1, h3.2, hB.2.2.1, hs2]
    nlinarith [Real.pi_pos]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

end Approx
end EinsteinSmallDiameter
