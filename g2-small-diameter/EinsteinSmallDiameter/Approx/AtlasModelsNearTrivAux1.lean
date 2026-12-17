import EinsteinSmallDiameter.Approx.AtlasModelsDefsNearModels
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighGoodAux1

/-!
# Trivial model (lemmas T1, T2, T4–T7): easy parts.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

theorem ntv_abs_coord_le (i : Fin 7) (x : E7) : |E7.coord i x| ≤ ‖x‖ := by
  have h : E7.coord i x * E7.coord i x ≤ ‖x‖ ^ 2 := by
    rw [E7.norm_sq_eq]
    exact Finset.single_le_sum (f := fun k => E7.coord k x * E7.coord k x) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq (by nlinarith) (norm_nonneg _)

theorem ntv_mem_L (p : E7) : p ∈ mdlTriv.L ↔ E7.coord 4 p = 1 ∧ E7.coord 5 p = 0 := by
  show p ∈ (⋃ Q ∈ ({trivQ} : Set (AffineSubspace ℝ E7)), (Q : Set E7)) ↔ _
  simp [trivQ, cylPlane]
  rfl

theorem ntv_L_nonempty : (mdlTriv.L).Nonempty := by
  refine ⟨E7.e 4, (ntv_mem_L _).2 ⟨?_, ?_⟩⟩ <;> simp

/-- `dist(p, L) ≥ |1 − p⁴|` (so `≥ 1` at `0`). -/
theorem ntv_infDist_ge (p : E7) : |1 - E7.coord 4 p| ≤ infDist p mdlTriv.L := by
  rw [le_infDist ntv_L_nonempty]
  intro y hy
  have h4 := ((ntv_mem_L y).1 hy).1
  rw [dist_eq_norm]
  have := ntv_abs_coord_le 4 (p - y)
  rw [map_sub, h4] at this
  rwa [abs_sub_comm] at this

theorem ntv_infDist_le (p : E7) : infDist p mdlTriv.L ≤ ‖p‖ + 1 := by
  have h := infDist_le_dist_of_mem (x := p) ((ntv_mem_L (E7.e 4)).2 ⟨by simp, by simp⟩)
  refine h.trans ?_
  rw [dist_eq_norm]
  refine (norm_sub_le _ _).trans ?_
  rw [GoodAux.e_norm]

theorem ntv_adm_zero {Rm : ℝ} (hR : 2 ≤ Rm) : (0 : E7) ∈ mdlTriv.Adm Rm := by
  refine ⟨by simp; linarith, ?_⟩
  have h := ntv_infDist_ge (0 : E7)
  simp at h
  have : 1 / Rm ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

theorem ntv_dInf (p : E7) : mdlTriv.dInf p = infDist p mdlTriv.L := rfl

theorem ntv_trivMaps_toFun (g : AllowedMap) (hg : g ∈ mdlTriv.allowed) (p : E7) : g.toFun p = p := by
  have : g ∈ trivMaps := hg
  simp [AllowedMap.toFun, this.1, this.2]

theorem ntv_allowed_id : ∀ g ∈ mdlTriv.allowed, g.toFun = id := fun g hg => funext (ntv_trivMaps_toFun g hg)

theorem ntv_rad_le (v : E7) : mdlTriv.rad v ≤ 1 := min_le_left _ _

theorem ntv_rad_pos {Rm : ℝ} (hR : 2 ≤ Rm) (v : E7) (hv : v ∈ mdlTriv.Adm Rm) : 0 < mdlTriv.rad v := by
  have h := hv.2
  have : 0 < 1 / Rm := by positivity
  exact lt_min one_pos (by linarith)

/-- A zero function has zero `holderENormOn`. -/
theorem ntv_holder_zero (k : ℕ) (α : ℝ≥0) (s : Set E7) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    holderENormOn k α s (fun _ : E7 => (0 : F)) = 0 := by
  unfold holderENormOn
  have h1 : ∀ j, (⨆ x ∈ s, ‖iteratedFDeriv ℝ j (fun _ : E7 => (0 : F)) x‖ₑ) = 0 := by
    intro j
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply]
    exact le_antisymm (iSup₂_le fun i _ => by rw [← ofReal_norm, norm_zero]; simp) bot_le
  simp only [h1, Finset.sum_const_zero, zero_add]
  have : (s.domRestrict (iteratedFDeriv ℝ k (fun _ : E7 => (0 : F)))) = 0 := by
    funext x; simp
  rw [this]
  exact eHolderNorm_zero _ _

theorem ntv_holder_zero' (k : ℕ) (α : ℝ≥0) (s : Set E7) (f : E7 → E7) (hf : ∀ x, f x = 0) :
    holderENormOn k α s f = 0 := by
  have : f = fun _ => 0 := funext hf
  subst this
  exact ntv_holder_zero k α s

open Classical in
/-- The function `p' ↦ (update id p q p') - p'` has `‖D^j‖ = 0` for `j = 1, 2`. -/
theorem ntv_fderiv_junk (p q : E7) : fderiv ℝ (fun p' : E7 => Function.update id p q p' - p') = fun _ => 0 := by
  funext x
  set u : E7 → E7 := fun p' => Function.update id p q p' - p' with hu
  by_cases hx : x = p
  · subst hx
    by_cases hq : q = x
    · have : u = fun _ => 0 := by
        funext y
        by_cases hy : y = x
        · subst hy; simp [hu, hq]
        · simp [hu, Function.update_of_ne hy]
      rw [this]; simp
    · apply fderiv_zero_of_not_differentiableAt
      intro hd
      have hc : ContinuousAt u x := hd.continuousAt
      have h0 : Filter.Tendsto u (𝓝[≠] x) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp [hu, Function.update_of_ne hy]
      have h1 : Filter.Tendsto u (𝓝[≠] x) (𝓝 (u x)) := hc.tendsto.mono_left nhdsWithin_le_nhds
      haveI : Nontrivial E7 := ⟨⟨0, E7.e 0, fun h => by simpa using congrArg (E7.coord 0) h⟩⟩
      haveI : (𝓝[≠] x).NeBot := inferInstance
      have := tendsto_nhds_unique h1 h0
      apply hq
      simp [hu] at this
      exact sub_eq_zero.mp this
  · have : u =ᶠ[𝓝 x] fun _ => (0 : E7) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      simp [hu, Function.update_of_ne hy]
    rw [this.fderiv_eq]; simp

open Classical in
theorem ntv_holder_junk (p q : E7) (s : Set E7) (E : ℝ) (hE : ‖q - p‖ ≤ E) :
    holderENormOn 2 0 s (fun p' : E7 => Function.update id p q p' - p') ≤ ENNReal.ofReal E := by
  set u : E7 → E7 := fun p' => Function.update id p q p' - p' with hu
  have hd := ntv_fderiv_junk p q
  rw [← hu] at hd
  have h1 : ∀ x, ‖iteratedFDeriv ℝ 1 u x‖ₑ = 0 := by
    intro x; rw [← ofReal_norm, norm_iteratedFDeriv_one, hd]; simp
  have h3 : iteratedFDeriv ℝ 2 u = fun _ => 0 := by
    funext x
    apply norm_eq_zero.mp
    rw [← norm_iteratedFDeriv_fderiv, hd]
    simp
  have h2 : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ₑ = 0 := by
    intro x; rw [h3, ← ofReal_norm, norm_zero]; simp
  unfold holderENormOn
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have e1 : (⨆ x ∈ s, ‖iteratedFDeriv ℝ 1 u x‖ₑ) = 0 := by simp [h1]
  have e2 : (⨆ x ∈ s, ‖iteratedFDeriv ℝ 2 u x‖ₑ) = 0 := by simp [h2]
  have e3 : eHolderNorm 0 (s.domRestrict (iteratedFDeriv ℝ 2 u)) = 0 := by
    rw [h3]
    have : (s.domRestrict fun _ : E7 => (0 : E7 [×2]→L[ℝ] E7)) = 0 := by funext x; simp
    rw [this]; exact eHolderNorm_zero _ _
  rw [e1, e2, e3]
  have e0 : (⨆ x ∈ s, ‖iteratedFDeriv ℝ 0 u x‖ₑ) ≤ ENNReal.ofReal E := by
    refine iSup₂_le (fun x _ => ?_)
    rw [← ofReal_norm, norm_iteratedFDeriv_zero]
    apply ENNReal.ofReal_le_ofReal
    by_cases hx : x = p
    · subst hx; simpa [hu] using hE
    · simp [hu, Function.update_of_ne hx]; linarith [norm_nonneg (q - p)]
  simpa using e0

theorem ntv_smooth : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ Smax : ℝ, 2 ≤ Smax →
    ∀ (D : G2Datum) {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α₀),
      (∀ y, ∃ raw, RawChart D c₀ A₀ y (At.chart y) raw) → ∀ (x : D.M) (Rm : ℝ), 2 ≤ Rm → Rm ≤ Smax →
        ∀ v, ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ((trivPsi At x (trivLam c₀ Smax)) v) := by
  intro c₀ hc hc1 A₀ hA Smax hS D C₀ At hraw x Rm hR1 hR2 v
  exact (At.smooth x).comp (contDiff_const_smul (trivLam c₀ Smax)).contMDiff

theorem ntv_base : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ Smax : ℝ, 2 ≤ Smax →
    ∀ (D : G2Datum) {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α₀),
      (∀ y, ∃ raw, RawChart D c₀ A₀ y (At.chart y) raw) → ∀ (x : D.M) (Rm : ℝ), 2 ≤ Rm → Rm ≤ Smax →
        (0 : E7) ∈ mdlTriv.Adm Rm ∧ (trivPsi At x (trivLam c₀ Smax)) 0 0 = x := by
  intro c₀ hc hc1 A₀ hA Smax hS D C₀ At hraw x Rm hR1 hR2
  refine ⟨ntv_adm_zero hR1, ?_⟩
  show At.chart x (trivLam c₀ Smax • (0 : E7)) = x
  simp [At.chart_zero]

theorem ntv_realize : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ Smax : ℝ, 2 ≤ Smax →
    ∃ Eb : ℝ, ∀ (D : G2Datum) {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α₀),
      (∀ y, ∃ raw, RawChart D c₀ A₀ y (At.chart y) raw) → ∀ (x : D.M) (Rm : ℝ), 2 ≤ Rm → Rm ≤ Smax →
        ∀ E : ℝ, Eb ≤ E →
        ∀ v ∈ mdlTriv.Adm Rm, ∀ g ∈ mdlTriv.allowed, g.toFun v ∈ mdlTriv.Adm Rm → ‖g.toFun v - v‖ ≤ Rm →
          ∃ τ : E7 → E7, (∀ p' ∈ ball v (mdlTriv.rad v / 2), (trivPsi At x (trivLam c₀ Smax)) (g.toFun v) (τ p') = (trivPsi At x (trivLam c₀ Smax)) v p') ∧
            holderENormOn 2 0 (ball v (mdlTriv.rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal E ∧
            ContDiffOn ℝ 2 τ (ball v (mdlTriv.rad v / 2)) := by
  intro c₀ hc hc1 A₀ hA Smax hS
  refine ⟨0, ?_⟩
  intro D C₀ At hraw x Rm hR1 hR2 E hE v hv g hg _ _
  have hz : ∀ y, id y - g.toFun y = 0 := fun (y : E7) => by simp [ntv_trivMaps_toFun g hg]
  exact ⟨id, fun p' _ => rfl, ((ntv_holder_zero' 2 0 _ (fun p' => id p' - g.toFun p') hz).trans_le bot_le),
    contDiffOn_id⟩

theorem ntv_compat : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ Smax : ℝ, 2 ≤ Smax →
    ∃ Eb : ℝ, ∀ (D : G2Datum) {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α₀),
      (∀ y, ∃ raw, RawChart D c₀ A₀ y (At.chart y) raw) → ∀ (x : D.M) (Rm : ℝ), 2 ≤ Rm → Rm ≤ Smax →
        ∀ E : ℝ, Eb ≤ E →
        ChartCompat (trivPsi At x (trivLam c₀ Smax)) mdlTriv Rm E := by
  intro c₀ hc hc1 A₀ hA Smax hS
  refine ⟨0, ?_⟩
  intro D C₀ At hraw x Rm hR1 hR2 E hE v hv w hw p hp
  have hz : ∀ y : E7, id y - y = 0 := fun y => by simp
  exact ⟨id, fun p' _ => rfl, ((ntv_holder_zero' 2 0 _ (fun p' => id p' - p') hz).trans_le bot_le),
    contDiffOn_id⟩

theorem ntv_good : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ Smax : ℝ, 2 ≤ Smax →
    ∀ (D : G2Datum) {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α₀),
      (∀ y, ∃ raw, RawChart D c₀ A₀ y (At.chart y) raw) → ∀ (x : D.M) (Rm : ℝ), 2 ≤ Rm → Rm ≤ Smax →
        FlatGood typeVGroupStd 1 0 1 mdlTriv := by
  intro c₀ hc hc1 A₀ hA Smax hS D C₀ At hraw x Rm hR1 hR2
  refine ⟨le_rfl, fun d hd => absurd hd (by simp [mdlTriv]), fun _ T hT => ?_⟩
  refine ⟨-(T • E7.e 4), ?_, ?_⟩
  · rw [norm_neg, norm_smul, GoodAux.e_norm, Real.norm_eq_abs, abs_of_nonneg hT]; linarith
  · refine le_trans ?_ (ntv_infDist_ge _)
    have : E7.coord 4 (-(T • E7.e 4)) = -T := by simp
    rw [this]
    have : |1 - -T| = 1 + T := by rw [abs_of_nonneg (by linarith)]; ring
    rw [this]; linarith

theorem ntv_coinc : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ Smax : ℝ, 2 ≤ Smax →
    ∃ Eb : ℝ, ∀ (D : G2Datum) {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α₀),
      (∀ y, ∃ raw, RawChart D c₀ A₀ y (At.chart y) raw) → ∀ (x : D.M) (Rm : ℝ), 2 ≤ Rm → Rm ≤ Smax →
        ∀ E : ℝ, Eb ≤ E →
        ∀ v ∈ mdlTriv.Adm Rm, ∀ w ∈ mdlTriv.Adm Rm, ∀ p ∈ ball v (mdlTriv.rad v / 2),
          ∀ q ∈ ball w (mdlTriv.rad w / 2), (trivPsi At x (trivLam c₀ Smax)) v p = (trivPsi At x (trivLam c₀ Smax)) w q →
          ∃ g ∈ mdlTriv.allowed, ∃ τ : E7 → E7, τ p = q ∧
            (∀ p' ∈ ball p (min (mdlTriv.rad v) (mdlTriv.rad w) / 4), (trivPsi At x (trivLam c₀ Smax)) w (τ p') = (trivPsi At x (trivLam c₀ Smax)) v p') ∧
            holderENormOn 2 0 (ball p (min (mdlTriv.rad v) (mdlTriv.rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal E := by
  intro c₀ hc hc1 A₀ hA Smax hS
  refine ⟨2 * Smax + 1, ?_⟩
  intro D C₀ At hraw x Rm hR1 hR2 E hE v hv w hw p hp q hq h
  obtain ⟨g, hg, -, -⟩ := trivMaps_transl 0 (Submodule.zero_mem _)
  have hg' : g ∈ mdlTriv.allowed := hg
  classical
  have hp' : ‖p‖ ≤ Smax + 1 / 2 := by
    have h1 := hp; rw [mem_ball, dist_eq_norm] at h1
    have := ntv_rad_le v
    have h2 : ‖p‖ ≤ ‖p - v‖ + ‖v‖ := by simpa using norm_add_le (p - v) v
    linarith [hv.1]
  have hq' : ‖q‖ ≤ Smax + 1 / 2 := by
    have h1 := hq; rw [mem_ball, dist_eq_norm] at h1
    have := ntv_rad_le w
    have h2 : ‖q‖ ≤ ‖q - w‖ + ‖w‖ := by simpa using norm_add_le (q - w) w
    linarith [hw.1]
  refine ⟨g, hg', Function.update id p q, by simp, ?_, ?_⟩
  · intro p' _
    by_cases hne : p' = p
    · subst hne; rw [Function.update_self]; exact h.symm
    · rw [Function.update_of_ne hne]; rfl
  · have : (fun p' => Function.update id p q p' - g.toFun p') = fun p' => Function.update id p q p' - p' := by
      funext y; rw [ntv_trivMaps_toFun g hg']
    rw [this]
    refine ntv_holder_junk p q _ E ?_
    have := norm_sub_le q p
    linarith

end Approx
end EinsteinSmallDiameter
