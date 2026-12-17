import EinsteinSmallDiameter.AHL2.GeomLeaves

namespace EinsteinSmallDiameter.AHL2.CutoffLeavesCU2Aux1

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction

variable (G : AtiyahHitchinGeometry)

theorem cutoff_props' {R : ℝ} (hR : 4 ≤ R) :
    (∀ y, 0 ≤ cutoff G R y ∧ cutoff G R y ≤ 1) ∧ (∀ y, G.r y ≤ R → cutoff G R y = 1) ∧
      (∀ y, 2 * R ≤ G.r y → cutoff G R y = 0) ∧ HasCompactSupport (cutoff G R) := by
  have hR0 : 0 < R := by linarith
  refine ⟨fun y => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_, ?_⟩
  · intro y hy
    apply Real.smoothTransition.one_of_one_le
    have : G.r y / R ≤ 1 := (div_le_one hR0).2 hy
    linarith
  · intro y hy
    apply Real.smoothTransition.zero_of_nonpos
    have : 2 ≤ G.r y / R := (le_div_iff₀ hR0).2 (by linarith)
    linarith
  · have hc : IsCompact {y : G.Y | G.r y ≤ 2 * R} := by
      have h := G.r_tendsto.eventually (Filter.eventually_gt_atTop (2 * R))
      obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.1 h
      refine hK.of_isClosed_subset (isClosed_le G.r_continuous continuous_const) ?_
      intro y hy
      by_contra hyK
      have := hKs hyK
      simp only [Set.mem_ofPred_eq] at this hy
      linarith
    refine HasCompactSupport.intro hc ?_
    intro y hy
    apply Real.smoothTransition.zero_of_nonpos
    have hy' : 2 * R < G.r y := by simpa using hy
    have : 2 ≤ G.r y / R := (le_div_iff₀ hR0).2 (by linarith)
    linarith

theorem cutoff_mono' {R R' : ℝ} (hR : 4 ≤ R) (hRR' : R ≤ R') (y : G.Y) :
    cutoff G R y ≤ cutoff G R' y := by
  have hR0 : 0 < R := by linarith
  apply Real.smoothTransition.monotone
  have : G.r y / R' ≤ G.r y / R := div_le_div_of_nonneg_left (G.r_nonneg y) hR0 hRR'
  linarith

end EinsteinSmallDiameter.AHL2.CutoffLeavesCU2Aux1
