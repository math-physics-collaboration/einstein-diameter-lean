import EinsteinSmallDiameter.Approx.AtlasEndCoverAux2
import EinsteinSmallDiameter.Approx.AtlasParts

/-!
# Core end pieces: the finite cover, part 3: one member and the lemma `coreEnd_pieces_cover'`
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models

theorem aec_member_cover (I : ConstructionInput) (hr1 : I.P.r1 = I.P.LT / 4) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc : c₀ ≤ 1 / 32) :
    ∃ (ι : Type) (_ : Fintype ι) (B : ι → CoreEndPiece I), (∀ j, CoreEndPieceOK I c₀ (B j)) ∧
      ∀ x : I.sevenManifold.M, 3 * I.P.R / 2 ≤ I.rM x → I.rM x ≤ 3 * Scales.rc I.P / 2 →
        ∃ j, ∃ q ∈ coreEndKp I c₀ (B j), coreEndPsi I c₀ (B j) q 0 = x := by
  classical
  by_cases hne : ∃ x₀ : I.sevenManifold.M, 3 * I.P.R / 2 ≤ I.rM x₀ ∧ I.rM x₀ ≤ 3 * Scales.rc I.P / 2
  swap
  · exact ⟨Fin 0, inferInstance, fun j => j.elim0, fun j => j.elim0, fun x h1 h2 => absurd ⟨x, h1, h2⟩ hne⟩
  obtain ⟨x₀, h01, h02⟩ := hne
  obtain ⟨F₀, d, -⟩ := aec_decomp I hr1 x₀ h01 h02
  have hgs := I.P.gs_pos
  have hLT := I.P.LT_pos
  have hrc : Scales.rc I.P = I.P.LT / 8 := rfl
  have hδ := aecδ_pos I
  have hcover : ∀ b : Bool, ∃ t : Set E3, t ⊆ aecK I b ∧ t.Finite ∧ aecK I b ⊆ ⋃ y ∈ t, ball y (aecδ I) :=
    fun b => finite_cover_balls_of_compact (aecK_compact I b) hδ
  choose T hTsub hTfin hTcov using hcover
  obtain ⟨S, hS⟩ := acpt_box_net
  let Bf : Fin 4 × S × (Σ b : Bool, (hTfin b).toFinset) → CoreEndPiece I := fun idx =>
    aecPiece I (acptFam idx.1) idx.2.2.1 idx.2.1.1 idx.2.2.2.1 d
  refine ⟨Fin 4 × S × (Σ b : Bool, (hTfin b).toFinset), inferInstance, Bf, ?_, ?_⟩
  · rintro ⟨a, c, b, y⟩
    exact aec_ok I hr1 hc₀ hc b _ _ _ d (hTsub b ((hTfin b).mem_toFinset.1 y.2))
  · intro x h1 h2
    obtain ⟨F, q', b, x', ψ, hq', hn', hψ, he, hrad, hsgn⟩ := aec_decomp I hr1 x h1 h2
    obtain ⟨c, hcS, hnc⟩ := hS _ hn'
    have hx'K : x' ∈ aecK I b := by
      refine ⟨by rw [hrad]; exact h1, by rw [hrad]; exact h2, ?_⟩
      cases b <;> simp at hsgn ⊢ <;> linarith
    have hcv := hTcov b hx'K
    simp only [Set.mem_iUnion] at hcv
    obtain ⟨y, hyT, hxy⟩ := hcv
    obtain ⟨a, ha⟩ := acptFam_surj F
    have hyS : y ∈ (hTfin b).toFinset := (hTfin b).mem_toFinset.2 hyT
    let idx : Fin 4 × S × (Σ b : Bool, (hTfin b).toFinset) := (a, ⟨c, hcS⟩, ⟨b, ⟨y, hyS⟩⟩)
    let q : E8 := aecMk (q'.1.1 - c) (x' - y) ψ (I.rM x)
    have hq03 : ‖q03 q‖ ≤ 1 := by
      show ‖q03 (aecMk (q'.1.1 - c) (x' - y) ψ (I.rM x))‖ ≤ 1
      rw [aecMk_q03]; exact hnc
    have hxyn : ‖x' - y‖ ≤ aecδ I := by
      rw [← dist_eq_norm]; exact (mem_ball.1 hxy).le
    have hq36 : ‖q36 q‖ ≤ aecδ I := by
      show ‖q36 (aecMk (q'.1.1 - c) (x' - y) ψ (I.rM x))‖ ≤ aecδ I
      rw [aecMk_q36]; exact hxyn
    have hq6 : q 6 ∈ Set.Icc 0 (2 * Real.pi) := by
      show aecMk (q'.1.1 - c) (x' - y) ψ (I.rM x) 6 ∈ _
      rw [aecMk_6]; exact hψ
    have hq7 : q 7 = I.rM x := aecMk_7 _ _ _ _
    have hΨ : coreEndPsi I c₀ (Bf idx) q 0 = x := by
      rw [aec_psi_zero I c₀ (Bf idx) one_pos hδ q hq03 hq36 hq6]
      have hP : ((Bf idx).nc + q03 q, I.AH.endMap (ghZ (Bf idx).north ((Bf idx).xc + q36 q) (q 6))) = q'.1 := by
        refine Prod.ext ?_ ?_
        · show c + q03 (aecMk (q'.1.1 - c) (x' - y) ψ (I.rM x)) = q'.1.1
          rw [aecMk_q03]; abel
        · show I.AH.endMap (ghZ b (y + q36 (aecMk (q'.1.1 - c) (x' - y) ψ (I.rM x)))
            (aecMk (q'.1.1 - c) (x' - y) ψ (I.rM x) 6)) = q'.1.2
          rw [aecMk_q36, aecMk_6]
          simpa using he
      rw [hP]
      have : toCoreCover I (Bf idx).d q'.1 = q' := by
        unfold toCoreCover
        rw [dif_pos q'.2]
      rw [this]
      show coreMap I (acptFam a) q' = x
      rw [ha]; exact hq'
    refine ⟨idx, q, ⟨hq03, hq36, hq6, ?_, ?_⟩, hΨ⟩
    · -- scale in the interval
      have h3 : |‖x'‖ - ‖y‖| ≤ aecδ I := (abs_norm_sub_norm_le x' y).trans hxyn
      rw [abs_le] at h3
      rw [hq7, ← hrad]
      show I.P.gs * (‖y‖ - aecδ I) ≤ _ ∧ _ ≤ I.P.gs * (‖y‖ + aecδ I)
      constructor <;> nlinarith [h3.1, h3.2]
    · rw [hΨ, hq7]
      show I.rM x = min (max (I.rM x) I.P.gs) (Scales.Lb I.P)
      have hL : 4 * I.P.LT ≤ Scales.Lb I.P := by
        show 4 * I.P.LT ≤ Real.sqrt (I.P.L2 * I.P.L3)
        apply Real.le_sqrt_of_sq_le
        nlinarith [I.P.L2_ge, I.P.L3_ge]
      have h2gs := rfm_two_gs_lt_R I
      have hg : I.P.gs ≤ I.rM x := by linarith
      rw [max_eq_left hg, min_eq_left]
      rw [hrc] at h2
      linarith

variable {Is : ℕ → ConstructionInput}

/-- **`coreEnd_pieces_cover'`**: the lemma `coreEnd_pieces_cover` (`AtlasFamilyLeavesEnd.lean`), same statement. -/
theorem coreEnd_pieces_cover' (hI : FamilyScales Is) (Sf : SolFamily Is) :
    ∃ cP > 0, ∀ c₀ ∈ Set.Ioc (0 : ℝ) cP, ∀ k : ℕ, ∃ (m : ℕ) (B : Fin m → CoreEndPiece (Is (k + Sf.N₀))),
      (∀ j, CoreEndPieceOK (Is (k + Sf.N₀)) c₀ (B j)) ∧
      ∀ x : (Sf.datum hI k).M, 3 * (Is (k + Sf.N₀)).P.R / 2 ≤ (Sf.datum hI k).r x →
        (Sf.datum hI k).r x ≤ 3 * Scales.rc (Is (k + Sf.N₀)).P / 2 →
        ∃ j, ∃ q ∈ coreEndKp (Is (k + Sf.N₀)) c₀ (B j), coreEndPsi (Is (k + Sf.N₀)) c₀ (B j) q 0 = x ∧
          3 * (Is (k + Sf.N₀)).P.R / 2 ≤ (Sf.datum hI k).r (coreEndPsi (Is (k + Sf.N₀)) c₀ (B j) q 0) := by
  refine ⟨1 / 32, by norm_num, fun c₀ hc₀ k => ?_⟩
  obtain ⟨ι, hι, B, hB, hcov⟩ := aec_member_cover (Is (k + Sf.N₀)) (hI.r1_eq _) hc₀.1 hc₀.2
  refine ⟨Fintype.card ι, fun j => B ((Fintype.equivFin ι).symm j), fun j => hB _, fun x h1 h2 => ?_⟩
  obtain ⟨j, q, hq, hqx⟩ := hcov x h1 h2
  refine ⟨Fintype.equivFin ι j, q, ?_, ?_, ?_⟩
  · simpa using hq
  · simpa using hqx
  · simpa [hqx] using h1

end Approx
end EinsteinSmallDiameter
