import EinsteinSmallDiameter.Approx.AtlasBulkAux8

/-!
# Bulk atlas, auxiliary 9: the finite cover of one member

`abx_member_cover`: for a construction input with `g_s ≤ r_c` and `c₀ ≤ 1/192`, finitely many valid bulk pieces cover all points
of `M` with `r ≥ 3r_c/2`. Reduction modulo `Π̂` to the compact set `{r ≥ 3r_c/2, ‖toE6 π‖ ≤ 24}`, finite subcover of the
neighbourhoods of `abx_point_piece`.
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion

theorem abx_box_norm (y : H) (hy : y ∈ volBoxG) : ‖toE6 y‖ ≤ 24 := by
  obtain ⟨a1, a2, b1, b2, c1, c2, d1, d2, e1, e2, f1, f2⟩ := hy
  apply le_of_sq_le_sq _ (by norm_num)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Real.norm_eq_abs, sq_abs]
  simp [Fin.succ]
  nlinarith

theorem abx_reduce (I : ConstructionInput) (x : I.sevenManifold.M)
    (hx : 3 * Scales.rc I.P / 2 ≤ I.rM x) :
    ∃ p' : BulkCover I.D, bulkMap I p' = x ∧ 3 * Scales.rc I.P / 2 ≤ rTot I.D p' ∧
      ‖toE6 (bulkProj I.D p')‖ ≤ 24 := by
  have hrc0 : 0 < Scales.rc I.P := by unfold Scales.rc; have := I.P.LT_pos; positivity
  have hR : I.P.R < I.rM x := by
    have := abx_R_lt_rc I.P
    linarith
  obtain ⟨p, hp⟩ := bulkMap_onto I x hR
  obtain ⟨σ, hσ, hbox⟩ := vb_box_cover' (bulkProj I.D p)
  let p' : BulkCover I.D := (⟨σ, hσ⟩ : Pihat) • p
  refine ⟨p', ?_, ?_, ?_⟩
  · rw [bulkMap_invariant, hp]
  · have h1 : rTot I.D p' = rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) := by
      show rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p') = _
      rw [abx_bulkProj_smul]
      exact rmin_Pihat hσ _
    rw [h1, ← bulkMap_radius, hp]
    exact hx
  · rw [abx_bulkProj_smul]
    exact abx_box_norm _ hbox

theorem abx_member_cover (I : ConstructionInput) (hgs : I.P.gs ≤ Scales.rc I.P) {c₀ : ℝ}
    (hc₀ : c₀ ∈ Ioc (0 : ℝ) (1 / 192)) :
    ∃ (m : ℕ) (B : Fin m → BulkPiece I), (∀ j, BulkPieceOK I c₀ (B j)) ∧
      ∀ x : I.sevenManifold.M, 3 * Scales.rc I.P / 2 ≤ I.rM x →
        ∃ j, ∃ q ∈ bulkKp I c₀ (B j), bulkPsi I c₀ (B j) q 0 = x := by
  classical
  have hrc0 : 0 < Scales.rc I.P := by unfold Scales.rc; have := I.P.LT_pos; positivity
  set K : Set (BulkCover I.D) :=
    {p | 3 * Scales.rc I.P / 2 ≤ rTot I.D p ∧ ‖toE6 (bulkProj I.D p)‖ ≤ 24} with hK
  have hKc : IsCompact K :=
    abx_compact I (c := 3 * Scales.rc I.P / 2) (by have := abx_R_lt_rc I.P; linarith) 24
  have hpt : ∀ p ∈ K, ∃ B : BulkPiece I, BulkPieceOK I c₀ B ∧ ∃ U ∈ 𝓝 p, ∀ p' ∈ U,
      ∃ q ∈ bulkKp I c₀ B, bulkPsi I c₀ B q 0 = bulkMap I p' :=
    fun p hp => abx_point_piece I hgs hc₀ p hp.1
  by_cases hne : K.Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    obtain ⟨B0, -⟩ := hpt p0 hp0
    have : Nonempty (BulkPiece I) := ⟨B0⟩
    choose! B hBok U hU hUP using hpt
    obtain ⟨t, htK, htc⟩ := hKc.elim_nhds_subcover U (fun p hp => hU p hp)
    refine ⟨t.card, fun j => B (t.equivFin.symm j : BulkCover I.D),
      fun j => hBok _ (htK _ (t.equivFin.symm j).2), fun x hx => ?_⟩
    obtain ⟨p', hp'x, hp'1, hp'2⟩ := abx_reduce I x hx
    have hp'K : p' ∈ K := ⟨hp'1, hp'2⟩
    have := htc hp'K
    simp only [mem_iUnion] at this
    obtain ⟨pj, hpj, hpU⟩ := this
    obtain ⟨q, hq, hqx⟩ := hUP pj (htK _ hpj) p' hpU
    refine ⟨t.equivFin ⟨pj, hpj⟩, q, ?_, ?_⟩
    · simpa using hq
    · simpa [hp'x] using hqx
  · refine ⟨0, Fin.elim0, fun j => j.elim0, fun x hx => ?_⟩
    obtain ⟨p', -, h1, h2⟩ := abx_reduce I x hx
    exact absurd ⟨p', h1, h2⟩ hne

theorem abx_gs_le_rc (I : ConstructionInput)
    (hgs : I.P.gs = 5 * Scales.mt I.P * I.P.LT ^ 2 / Real.pi) : I.P.gs ≤ Scales.rc I.P := by
  have hT := I.P.LT_pos
  have h2 := I.P.L2_ge
  have h3 := I.P.L3_ge
  have hL2 := I.P.L2_pos
  have hL3 := I.P.L3_pos
  have hmt : Scales.mt I.P ≤ 1 / (32 * I.P.LT) := by
    unfold Scales.mt
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul h2 h3 (by positivity) hL2.le]
  have hpi := Real.pi_gt_three
  rw [hgs]
  unfold Scales.rc
  rw [div_le_iff₀ (by positivity)]
  have : 5 * Scales.mt I.P * I.P.LT ^ 2 ≤ 5 * I.P.LT / 32 := by
    have := mul_le_mul_of_nonneg_left hmt (show (0 : ℝ) ≤ 5 * I.P.LT ^ 2 by positivity)
    calc 5 * Scales.mt I.P * I.P.LT ^ 2 = 5 * I.P.LT ^ 2 * Scales.mt I.P := by ring
      _ ≤ 5 * I.P.LT ^ 2 * (1 / (32 * I.P.LT)) := this
      _ = 5 * I.P.LT / 32 := by field_simp
  nlinarith

variable {Is : ℕ → ConstructionInput}

/-- **`bulk_pieces_cover`** (lemma B6), with `cP = 1/192`. -/
theorem abx_pieces_cover (hI : FamilyScales Is) (Sf : SolFamily Is) :
    ∃ cP > 0, ∀ c₀ ∈ Set.Ioc (0 : ℝ) cP, ∀ k : ℕ,
    ∃ (m : ℕ) (B : Fin m → BulkPiece (Is (k + Sf.N₀))), (∀ j, BulkPieceOK (Is (k + Sf.N₀)) c₀ (B j)) ∧
      ∀ x : (Sf.datum hI k).M, 3 * Scales.rc (Is (k + Sf.N₀)).P / 2 ≤ (Sf.datum hI k).r x →
        ∃ j, ∃ q ∈ bulkKp (Is (k + Sf.N₀)) c₀ (B j), bulkPsi (Is (k + Sf.N₀)) c₀ (B j) q 0 = x := by
  refine ⟨1 / 192, by norm_num, fun c₀ hc₀ k => ?_⟩
  obtain ⟨m, B, hB, hcov⟩ := abx_member_cover (Is (k + Sf.N₀))
    (abx_gs_le_rc _ (hI.gs_eq _)) hc₀
  exact ⟨m, B, hB, fun x hx => hcov x hx⟩

end Approx
end EinsteinSmallDiameter
