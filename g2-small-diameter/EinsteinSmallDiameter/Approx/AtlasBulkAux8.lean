import EinsteinSmallDiameter.Approx.AtlasBulkAux7
import EinsteinSmallDiameter.Approx.AtlasCptAux11
import EinsteinSmallDiameter.Approx.VolumeBaseAux1

/-!
# Bulk atlas, auxiliary 8: `bulk_pieces_cover` for one member

Per point `p₀` with `r_min ≥ 3r_c/2`: the piece `(p₀, r₀/48, 9ρ₀/10, 9ρ₀/5)` is valid for every `c₀ ≤ 1/192` and its parameters
cover a neighbourhood of `p₀` (`abx_local_cover`); the points of the cover with `r_min ≥ 3r_c/2` reduce modulo `Π̂` to the
compact set `{r ≥ 3r_c/2, ‖toE6 π‖ ≤ 24}` (`vb_box_cover'`, `abx_compact`), where a finite subcover is extracted.
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem abx_rhoI_pos (I : ConstructionInput) (x : I.sevenManifold.M) : 0 < rhoI I x := by
  unfold rhoI
  have h1 := I.P.gs_pos
  have h2 : 0 < Scales.Lb I.P := by
    unfold Scales.Lb
    have := I.P.L2_pos; have := I.P.L3_pos
    positivity
  exact lt_min (lt_max_of_lt_right h1) h2

theorem abx_rhoI_bulk_le (I : ConstructionInput) (hgs : I.P.gs ≤ Scales.rc I.P) (p : BulkCover I.D)
    (hr : Scales.rc I.P ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p)) :
    rhoI I (bulkMap I p) ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) := by
  unfold rhoI
  rw [bulkMap_radius]
  exact (min_le_left _ _).trans (max_le le_rfl (hgs.trans hr))

theorem abx_rhoI_bulk_cont (I : ConstructionInput) :
    Continuous (fun p : BulkCover I.D => rhoI I (bulkMap I p)) := by
  unfold rhoI
  exact ((I.rM.continuous.comp (bulkMap_smooth I).continuous).max continuous_const).min continuous_const

theorem abx_bulkProj_smul (I : ConstructionInput) (g : Pihat) (p : BulkCover I.D) :
    bulkProj I.D (g • p) = (g.1 : H → H) (bulkProj I.D p) := by
  show ((I.D.proj (I.D.lift g p.1) : HcircOpens) : H) = _
  rw [I.D.proj_lift]
  rfl

theorem abx_E8_ext {q q' : E8} (h : ∀ i, q i = q' i) : q = q' := by
  ext i; exact h i

/-- The parameter `(X, ψ, s) ∈ E8`. -/
noncomputable def abxQ (X : E6) (ψ s : ℝ) : E8 :=
  WithLp.toLp 2 (fun i : Fin 8 => if h : i.val < 6 then X ⟨i.val, h⟩ else if i.val = 6 then ψ else s)

theorem abxQ_q06 (X : E6) (ψ s : ℝ) : q06 (abxQ X ψ s) = X := by
  ext a
  simp [q06, abxQ]

theorem abxQ_6 (X : E6) (ψ s : ℝ) : abxQ X ψ s 6 = ψ := by
  simp [abxQ]

theorem abxQ_7 (X : E6) (ψ s : ℝ) : abxQ X ψ s 7 = s := by
  simp [abxQ]

theorem abx_bulkPsi_zero (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (q : E8) :
    bulkPsi I c₀ B q 0 = bulkMap I (bulkCentre I B q) := by
  unfold bulkPsi bulkChartUp
  rw [acpt_sqBall_zero]
  have h1 : v16 (0 : E7) = 0 := by
    ext a; simp [v16]
  rw [h1, smul_zero, abx_hFlow_zero]
  have h2 : (sqIcc B.s₁ B.s₂ (q 7) * E7.coord 0 (0 : E7) / I.P.gs) = 0 := by simp
  rw [h2]
  have : rotB I 0 (bulkCentre I B q) = bulkCentre I B q := Subtype.ext (I.D.rot_zero _)
  rw [this]

/-- One point: a valid piece centred at `p₀` whose parameters cover a neighbourhood of `p₀`. -/
theorem abx_point_piece (I : ConstructionInput) (hgs : I.P.gs ≤ Scales.rc I.P) {c₀ : ℝ}
    (hc₀ : c₀ ∈ Ioc (0 : ℝ) (1 / 192)) (p : BulkCover I.D)
    (hr : 3 * Scales.rc I.P / 2 ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p)) :
    ∃ B : BulkPiece I, BulkPieceOK I c₀ B ∧ ∃ U ∈ 𝓝 p, ∀ p' ∈ U,
      ∃ q ∈ bulkKp I c₀ B, bulkPsi I c₀ B q 0 = bulkMap I p' := by
  set r₀ := rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) with hr₀
  have hrc0 : 0 < Scales.rc I.P := by unfold Scales.rc; have := I.P.LT_pos; positivity
  have hR : I.P.R < r₀ := by
    have := abx_R_lt_rc I.P
    linarith
  have hr0 : 0 < r₀ := by linarith
  set ρ₀ := rhoI I (bulkMap I p) with hρ₀
  have hρpos := abx_rhoI_pos I (bulkMap I p)
  have hρle : ρ₀ ≤ r₀ := abx_rhoI_bulk_le I hgs p (by linarith)
  let B : BulkPiece I := ⟨p, r₀ / 48, 9 / 10 * ρ₀, 9 / 5 * ρ₀⟩
  have hBok : BulkPieceOK I c₀ B := by
    refine ⟨hc₀.1, by simp only [B]; positivity, by simp only [B]; positivity,
      by simp only [B]; nlinarith, by simp only [B]; nlinarith, ?_⟩
    simp only [B]
    have := hc₀.2
    nlinarith [mul_le_mul_of_nonneg_right this hρpos.le]
  refine ⟨B, hBok, ?_⟩
  obtain ⟨U1, hU1, hU1p⟩ := abx_local_cover I p hR (δ := r₀ / 48) (by positivity)
  have hU2 : {p' : BulkCover I.D | 9 / 10 * ρ₀ < rhoI I (bulkMap I p') ∧
      rhoI I (bulkMap I p') < 9 / 5 * ρ₀} ∈ 𝓝 p := by
    have h := (abx_rhoI_bulk_cont I).continuousAt (x := p)
    exact h.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  refine ⟨U1 ∩ {p' : BulkCover I.D | 9 / 10 * ρ₀ < rhoI I (bulkMap I p') ∧
      rhoI I (bulkMap I p') < 9 / 5 * ρ₀}, inter_mem hU1 hU2, fun p' hp' => ?_⟩
  obtain ⟨X, hX, ψ, hψ, hpe⟩ := hU1p p' hp'.1
  have hρ' := hp'.2
  have hcen : bulkCentre I B (abxQ X ψ (rhoI I (bulkMap I p'))) = p' := by
    unfold bulkCentre
    rw [abxQ_q06, abxQ_6, acpt_sqBall_eq (show 0 < B.δ by simp only [B]; positivity)
      (show ‖X‖ ≤ B.δ from hX.le),
      acpt_sqIcc_eq (show (0 : ℝ) < 2 * Real.pi by positivity) hψ, hpe]
  refine ⟨abxQ X ψ (rhoI I (bulkMap I p')), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [abxQ_q06]; exact hX.le
  · rw [abxQ_6]; exact hψ
  · rw [abxQ_7]; exact ⟨by simp only [B]; linarith [hρ'.1], by simp only [B]; linarith [hρ'.2]⟩
  · rw [abxQ_7, abx_bulkPsi_zero, hcen]
  · rw [abx_bulkPsi_zero, hcen]

end Approx
end EinsteinSmallDiameter
