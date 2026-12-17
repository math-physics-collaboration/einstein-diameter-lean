import EinsteinSmallDiameter.Approx.AtlasBulkRawAux1
import EinsteinSmallDiameter.Approx.AtlasBulkKernelAux5

/-!
# Bulk raw chart, auxiliary 4: the UPPER bound of `r_min` along the chart

`abr_rmin_along_up` is `abx_rmin_along` with the other half of the two-sided step `abx_rmin_step`:
`r_min(π flow_t p) ≤ r_min(π p) + 2|w| t`. Needed for `ρ(raw p) ≤ 2ρ(x)` (`RawChart.rho`).
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem abr_rmin_along_up (I : ConstructionInput) (w : E6) (p : BulkCover I.D)
    (hmt : Scales.mt I.P * ‖w‖ ≤ 1 / 10) {t₀ : ℝ} (ht₀ : (t₀, p) ∈ TauCeti.flowDomain (hVec I w))
    (ht₀0 : 0 ≤ t₀) : ∀ t ∈ Icc (0 : ℝ) t₀,
      rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (TauCeti.flowOf (hVec I w) t p)) ≤
        rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) + 2 * ‖w‖ * t := by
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
  have key : Icc (0 : ℝ) t₀ ⊆ {t | φ t ≤ φ 0 + 2 * ‖w‖ * t} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt (s := {t | φ t ≤ φ 0 + 2 * ‖w‖ * t}) ?_ ?_ ?_
    · have hcon : ContinuousOn (fun t => φ 0 + 2 * ‖w‖ * t - φ t) (Icc 0 t₀) := fun t ht =>
        ((continuousAt_const.add (continuousAt_id.const_mul _)).sub (hφc t (hsub ht))).continuousWithinAt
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
      have hstep' : φ (x + lam) ≤ φ x + 2 * (lam * ‖w‖) := by
        have := (abs_le.1 hstep).2
        simp only [hφdef]
        linarith
      refine ⟨x + lam, ?_, by linarith, by linarith⟩
      show φ (x + lam) ≤ φ 0 + 2 * ‖w‖ * (x + lam)
      have hx' : φ x ≤ φ 0 + 2 * ‖w‖ * x := hx.1
      nlinarith
  intro t ht
  have := key ht
  rw [← hφt, ← hφ0]
  exact this


/-- `r_min` along the chart (upper bound), relative to the centre. -/
theorem abr_rmin_chart_up (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B)
    (q : E8) (s : ℝ) (hs : |s| ≤ 5 / 4 * B.s₂) (v : E7) (hv : ‖v16 v‖ ≤ 2 * c₀) :
    rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (bulkChartUp I (bulkCentre I B q) s v)) ≤
      rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (bulkCentre I B q)) + 2 * (|s| * ‖v16 v‖) := by
  have hdom := abx_hdom_gen I c₀ B hB q s v hs hv
  have hB' := hB
  obtain ⟨hc0, hδ, hs1, hs12, hs2, hmar⟩ := hB'
  set w := s • v16 v with hw
  set r0 := rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D B.p₀) with hr0
  have hcs : 0 < c₀ * B.s₂ := mul_pos hc0 (by linarith)
  have hwn : ‖w‖ ≤ 5 / 2 * (c₀ * B.s₂) := by
    rw [hw, norm_smul, Real.norm_eq_abs]
    calc |s| * ‖v16 v‖ ≤ (5 / 4 * B.s₂) * (2 * c₀) :=
          mul_le_mul hs hv (norm_nonneg _) (by linarith)
      _ = 5 / 2 * (c₀ * B.s₂) := by ring
  have hmt0 := abx_mt_nonneg I.P
  have hmr : Scales.mt I.P * r0 ≤ 9 / 32 := rml_mt_rmin_le I.P _
  have hrc0 : 0 ≤ Scales.rc I.P := by unfold Scales.rc; have := I.P.LT_pos; positivity
  have h8 : 16 * (c₀ * B.s₂) ≤ r0 := by nlinarith
  have hmt : Scales.mt I.P * ‖w‖ ≤ 1 / 10 := by
    have : ‖w‖ ≤ 1 / 6 * r0 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hmt0]
  have h2 := abr_rmin_along_up I w (bulkCentre I B q) hmt hdom zero_le_one 1 ⟨zero_le_one, le_rfl⟩
  have hch : bulkProj I.D (bulkChartUp I (bulkCentre I B q) s v) =
      bulkProj I.D (TauCeti.flowOf (hVec I w) 1 (bulkCentre I B q)) := by
    unfold bulkChartUp
    rw [abx_proj_rotB, abx_hFlow_eq]
  rw [hch]
  have : ‖w‖ = |s| * ‖v16 v‖ := by rw [hw, norm_smul, Real.norm_eq_abs]
  rw [this] at h2
  linarith

end Approx
end EinsteinSmallDiameter
