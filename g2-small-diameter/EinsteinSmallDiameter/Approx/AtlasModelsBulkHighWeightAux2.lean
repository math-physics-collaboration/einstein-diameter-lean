import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighWeightAux1
import EinsteinSmallDiameter.Approx.AtlasBulkAux5
import EinsteinSmallDiameter.Approx.AtlasBulkAux7
import EinsteinSmallDiameter.Approx.AtlasBulkRawAux3
import EinsteinSmallDiameter.Approx.AtlasCptAux1

/-!
# Helpers for `AtlasModelsBulkHighWeight.lean`, part 2: the chart on the base

* `whx_flowDomain`: the horizontal flow through `p` exists up to time `1` as soon as the closed-form base curve stays at
  `rmin ≥ c > R` (copy of `abx_flowDomain` with the `2|w|`-Lipschitz prior estimate replaced by the closed form);
* `whx_lift`: points of `H` with `rmin > R` lift to the bulk cover;
* `whx_centre`, `whx_chart_base`: base coordinates of the centre `c_v` and of `Ψ_v p` are `Lᵢ yⁱ + s pⁱ` exactly;
* `whx_rho_chart`: `ρ(Ψ_v p)` is within `L_T + g_s` of `min(s·dist(p, L), L_b)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip Models

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem whx_flowDomain (I : ConstructionInput) (w : E6) (p : BulkCover I.D) (c : ℝ) (hcR : I.P.R < c)
    (hcf : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm (abxCFt I.P w (toE6 (bulkProj I.D p)) t))) :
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
  set ρ : ℝ := (‖toE6 (bulkProj I.D p)‖ + 1) *
    Real.exp (12 * ‖w‖ * (I.P.LT⁻¹ + I.P.L2⁻¹ + I.P.L3⁻¹) + 1) with hρ
  have hK := abx_compact I hcR ρ
  have hprior : ∀ t ∈ Jt, 0 ≤ t → TauCeti.flowOf (hVec I w) t p ∈
      {q : BulkCover I.D | c ≤ rTot I.D q ∧ ‖toE6 (bulkProj I.D q)‖ ≤ ρ} := by
    intro t ht ht0
    have hsub : Icc (0 : ℝ) t ⊆ Jt := hJc.out h0 ht
    constructor
    · have h1t := hlt t ht
      show c ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (TauCeti.flowOf (hVec I w) t p))
      have hcfq := abx_flow_base_cf I w p ht
      have e : bulkProj I.D (TauCeti.flowOf (hVec I w) t p) =
          toE6.symm (abxCFt I.P w (toE6 (bulkProj I.D p)) t) := by
        rw [← hcfq]; simp
      rw [e]; exact hcf t ⟨ht0, h1t.le⟩
    · have := abx_gronwall I.P w u t ht0 (hlt t ht).le (fun s hs => hd s (hsub hs)) t ⟨ht0, le_rfl⟩
      rw [hu0] at this
      exact this
  have hesc := TauCeti.eventually_flowOf_notMem hv1 hb hK
  obtain ⟨t, ht1, ht2⟩ := (hesc.and (Ioo_mem_nhdsLT hb0)).exists
  obtain ⟨t', ht', htt'⟩ := exists_lt_of_lt_csSup hne ht2.2
  have htJ : t ∈ Jt := hJc.out h0 ht' ⟨ht2.1.le, htt'.le⟩
  exact ht1 (hprior t htJ ht2.1.le)




theorem whx_lift (I : ConstructionInput) (y : H) (hy : I.P.R < rmin I.P.L2 I.P.L3 I.P.LT y) :
    ∃ c : BulkCover I.D, bulkProj I.D c = y := by
  have hyH : y ∈ Hcirc := by
    intro hmem
    rw [planeSet_eq_iUnion, Set.mem_iUnion] at hmem
    obtain ⟨pl, hpl⟩ := hmem
    have h0 := (rPlane_eq_zero_iff I.P.L2_pos I.P.L3_pos I.P.LT_pos pl y).2 hpl
    have := rmin_le_rPlane I.P.L2 I.P.L3 I.P.LT pl y
    linarith [I.P.R_pos]
  obtain ⟨p, hp⟩ := I.D.proj_surjective (⟨y, hyH⟩ : HcircOpens)
  refine ⟨⟨p, ?_⟩, ?_⟩
  · show I.P.R < rTot I.D p
    unfold rTot; rw [hp]; exact hy
  · show ((I.D.proj p : HcircOpens) : H) = y
    rw [hp]

theorem whx_abxCFt_base (P : Params) (y0 : H) (w : E6) (t : ℝ) :
    (toE6.symm (abxCFt P w (toE6 y0) t)).y2 = y0.y2 + t * w 1 / P.L2 ∧
    (toE6.symm (abxCFt P w (toE6 y0) t)).y3 = y0.y3 + t * w 2 / P.L3 ∧
    (toE6.symm (abxCFt P w (toE6 y0) t)).y4 = y0.y4 + t * w 3 / P.L2 ∧
    (toE6.symm (abxCFt P w (toE6 y0) t)).y5 = y0.y5 + t * w 4 / P.L3 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem whx_hExpAt_base (P : Params) (y0 : H) (s : ℝ) (v : E7) :
    WhBase P y0 (hExpAt P y0 (s • v16 v)) s v := by
  obtain ⟨h2, h3, h4, h5⟩ := whx_abxCFt_base P y0 (s • v16 v) 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold hExpAt; rw [h2]; simp [v16]
  · unfold hExpAt; rw [h3]; simp [v16]
  · unfold hExpAt; rw [h4]; simp [v16]
  · unfold hExpAt; rw [h5]; simp [v16]

theorem whx_centre (I : ConstructionInput) (p₀ : BulkCover I.D) (s : ℝ) (hs : 0 < s) (v : E7)
    (hv : I.P.R < s * infDist v (whL I.P (bulkProj I.D p₀) s)) :
    WhBase I.P (bulkProj I.D p₀) (bulkProj I.D (mdlCentre I p₀ s v)) s v := by
  by_cases hv0 : v = 0
  · subst hv0
    simp only [mdlCentre, if_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  · unfold mdlCentre
    rw [if_neg hv0, abx_proj_rotB]
    have hbase := whx_hExpAt_base I.P (bulkProj I.D p₀) s v
    have hex : ∃ c : BulkCover I.D, bulkProj I.D c = hExpAt I.P (bulkProj I.D p₀) (s • v16 v) :=
      whx_lift I _ (lt_of_lt_of_le hv (whx_lower I.P _ _ s hs v hbase))
    unfold bulkLift
    rw [dif_pos hex, hex.choose_spec]
    exact hbase


theorem whx_curve_base (P : Params) (y0 yc : H) (s : ℝ) (hs : 0 < s) (v p : E7) (hc : WhBase P y0 yc s v) (t : ℝ) :
    WhBase P y0 (toE6.symm (abxCFt P (s • v16 (p - v)) (toE6 yc) t)) s (v + t • (p - v)) := by
  obtain ⟨h2, h3, h4, h5⟩ := whx_abxCFt_base P yc (s • v16 (p - v)) t
  obtain ⟨c2, c3, c4, c5⟩ := hc
  have l2 := P.L2_pos.ne'
  have l3 := P.L3_pos.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h2, c2]; simp [v16]; field_simp; ring
  · rw [h3, c3]; simp [v16]; field_simp; ring
  · rw [h4, c4]; simp [v16]; field_simp; ring
  · rw [h5, c5]; simp [v16]; field_simp; ring

/-- **The chart on the base.** If the straight segment from `v` to `p` stays at `s · dist(·, L) ≥ c > R`, the flow of the chart
`Ψ_v` through the centre exists, and the base coordinates of `bulkChartUp c_v s (p − v)` are `Lᵢ yⁱ + s pⁱ` exactly. -/
theorem whx_chart_base (I : ConstructionInput) (p₀ : BulkCover I.D) (s : ℝ) (hs : 0 < s) (v p : E7) (c : ℝ)
    (hcR : I.P.R < c)
    (hmar : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ s * infDist (v + t • (p - v)) (whL I.P (bulkProj I.D p₀) s)) :
    ((1 : ℝ), mdlCentre I p₀ s v) ∈ TauCeti.flowDomain (hVec I (s • v16 (p - v))) ∧
      WhBase I.P (bulkProj I.D p₀) (bulkProj I.D (bulkChartUp I (mdlCentre I p₀ s v) s (p - v))) s p := by
  have hc : WhBase I.P (bulkProj I.D p₀) (bulkProj I.D (mdlCentre I p₀ s v)) s v := by
    refine whx_centre I p₀ s hs v (lt_of_lt_of_le hcR ?_)
    simpa using hmar 0 ⟨le_rfl, zero_le_one⟩
  have hdom : ((1 : ℝ), mdlCentre I p₀ s v) ∈ TauCeti.flowDomain (hVec I (s • v16 (p - v))) := by
    refine whx_flowDomain I _ _ c hcR (fun t ht => ?_)
    exact (hmar t ht).trans (whx_lower I.P _ _ s hs _ (whx_curve_base I.P _ _ s hs v p hc t))
  refine ⟨hdom, ?_⟩
  have e : bulkProj I.D (bulkChartUp I (mdlCentre I p₀ s v) s (p - v)) =
      toE6.symm (abxCFt I.P (s • v16 (p - v)) (toE6 (bulkProj I.D (mdlCentre I p₀ s v))) 1) := by
    have := abx_chartUp_base I (mdlCentre I p₀ s v) s (p - v) hdom
    apply toE6.injective
    rw [this, Equiv.apply_symm_apply]; rfl
  rw [e]
  have := whx_curve_base I.P _ _ s hs v p hc 1
  simpa using this

theorem whx_minmax (r a gs LT Lb : ℝ) (ha : 0 ≤ a) (hgs : 0 ≤ gs) (h1 : a ≤ r) (h2 : r ≤ a + LT) :
    |min (max r gs) Lb - min a Lb| ≤ LT + gs := by
  have hA : a ≤ max r gs := h1.trans (le_max_left _ _)
  have hA2 : max r gs ≤ a + LT + gs := max_le (by linarith) (by linarith [ha])
  have hle : min a Lb ≤ min (max r gs) Lb := min_le_min_right _ hA
  have hle2 : min (max r gs) Lb ≤ min a Lb + (LT + gs) := by
    rcases le_total a Lb with h | h
    · rw [min_eq_left h]
      calc min (max r gs) Lb ≤ max r gs := min_le_left _ _
        _ ≤ a + (LT + gs) := by linarith
    · rw [min_eq_right h]
      have : Lb ≤ Lb + (LT + gs) := by
        have : 0 ≤ LT := by linarith [h2, h1, ha]
        linarith
      exact (min_le_right _ _).trans this
  rw [abs_le]; constructor <;> linarith

/-- **The weight of the chart point.** `|ρ(bulkMap q) − min(s · dist(p, L), L_b)| ≤ L_T + g_s`, `q = bulkChartUp c_v s (p − v)`. -/
theorem whx_rho (I : ConstructionInput) (p₀ : BulkCover I.D) (s : ℝ) (hs : 0 < s) (v p : E7) (c : ℝ)
    (hcR : I.P.R < c)
    (hmar : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ s * infDist (v + t • (p - v)) (whL I.P (bulkProj I.D p₀) s)) :
    |min (max (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (bulkChartUp I (mdlCentre I p₀ s v) s (p - v)))) I.P.gs) (Scales.Lb I.P) -
        min (s * infDist p (whL I.P (bulkProj I.D p₀) s)) (Scales.Lb I.P)| ≤ I.P.LT + I.P.gs := by
  obtain ⟨-, hb⟩ := whx_chart_base I p₀ s hs v p c hcR hmar
  have h1 := whx_lower I.P _ _ s hs p hb
  have h2 := whx_upper I.P _ _ s hs p hb
  exact whx_minmax _ _ _ _ _ (mul_nonneg hs.le infDist_nonneg) I.P.gs_pos.le h1 h2

end Approx
end EinsteinSmallDiameter
