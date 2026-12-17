import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN3i
import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN3f

/-!
# Near-plane coframe, file j: the jets of the end coframe `s'⁻¹ cofrMap Λ` (assembly of the seven rows)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear
namespace N3

open Construction Existence Nil Models AHEndModel EndDefs PcbPlus ExtX4 Phi1RR2 ShellReduceAux BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- `GHPt` implies `GHPtG`. -/
theorem n3_ghptG_of (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) : GHPtG P AH north x₀ s hi := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hR := AH.two_lt_R₁
  refine ⟨h1, by linarith, h3, h4, ?_⟩
  have hx : 0 ≤ ‖x₀‖ := norm_nonneg _
  cases north
  · simp only [Bool.false_eq_true, ite_false] at h5 ⊢; linarith
  · simp only [ite_true] at h5 ⊢; linarith

theorem n3_end_theta_row (I : ConstructionInput) (Fm : Fam) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s' : ℝ)
    (Φ : E7 → CoreCover I.P I.AH) (Λ : E7 → BulkCover I.D)
    (hG : GHPtG I.P I.AH north x₀ s' (2 * Scales.rc I.P))
    (hΦe : ∀ w ∈ ball (0 : E7) 1, (Φ w).1 = endChartU I.P I.AH n₀ north x₀ ψ₀ s' w)
    (hΛ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Λ (ball 0 1))
    (hΛl : ∀ w ∈ ball (0 : E7) 1, (Λ w).1 = I.N.lift Fm (ghChartW I.P n₀ north x₀ ψ₀ s' w))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : EndReadU I.P n₀ north x₀ ψ₀ s' (k := 1) (aekThetaFo I Fm) 3 C) :
    JB 3 (ball (0 : E7) 1) (fun w => s'⁻¹ • chartReading Λ (thetaCover I.D).val w) C := by
  have h1 := ShellReduceAux7.jb_of_holder_gen hC0 hC.1 hC.2
  refine h1.congr isOpen_ball (fun v hv => ?_)
  have hr := n3_reading_theta_local I Fm (ghChartW I.P n₀ north x₀ ψ₀ s') (v := v)
    (n3_ghChartW_contDiffAt I.P I.AH n₀ north x₀ ψ₀ s' _ hG hv)
    (n3_tube I.P I.AH north x₀ ψ₀ s' _ n₀ hG Φ hΦe hv) Λ
    ((hΛ v hv).contMDiffAt (isOpen_ball.mem_nhds hv))
    (by filter_upwards [isOpen_ball.mem_nhds hv] with u hu using hΛl u hu)
  unfold ghReadW
  rw [hr, pow_one]

/-- The jets of the end coframe (first two conjuncts of `N3End`). -/
theorem n3_end_jets (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (B : ℝ) (N₀ : ℕ), 1 ≤ B ∧ ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s' : ℝ)
    (Φ : E7 → CoreCover (Is N).P (Is N).AH) (Λ : E7 → BulkCover (Is N).D),
    GHPtG (Is N).P (Is N).AH north x₀ s' (2 * Scales.rc (Is N).P) →
    (∀ w ∈ ball (0 : E7) 1, (Φ w).1 = endChartU (Is N).P (Is N).AH n₀ north x₀ ψ₀ s' w) →
    ContMDiffOn 𝓘₇ 𝓘₇ ∞ Λ (ball 0 1) →
    (∀ w ∈ ball (0 : E7) 1, (Λ w).1 = (Is N).N.lift Fm (ghChartW (Is N).P n₀ north x₀ ψ₀ s' w)) →
    ContDiffOn ℝ 3 (fun w => s'⁻¹ • cofrMap (Is N) Λ w) (ball 0 1) ∧
    (∀ w ∈ ball (0 : E7) 1, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun w => s'⁻¹ • cofrMap (Is N) Λ w) w‖ ≤ B) := by
  obtain ⟨Cθ, N₀, hCθ0, hθ⟩ := n3_readU_theta hI hF
  obtain ⟨Ce, hCe0, hCe⟩ := n3_readU_coframe
  refine ⟨max 1 (Cθ + 6 * Ce), N₀, le_max_left _ _, fun N hN Fm n₀ north x₀ ψ₀ s' Φ Λ hG hΦe hΛ hΛl => ?_⟩
  have htube : ∀ v ∈ ball (0 : E7) 1, ghChartW (Is N).P n₀ north x₀ ψ₀ s' v ∈ tubeDom (Is N).P := fun v hv =>
    n3_tube (Is N).P (Is N).AH north x₀ ψ₀ s' _ n₀ hG Φ hΦe hv
  have hrow0 := n3_end_theta_row (Is N) Fm n₀ north x₀ ψ₀ s' Φ Λ hG hΦe hΛ hΛl hCθ0
    (hθ N hN Fm n₀ north x₀ ψ₀ s' hG htube)
  have hrowe := fun i => n3_end_erow (Is N) Fm n₀ north x₀ ψ₀ s' Φ Λ hG hΦe hΛ hΛl hCe0
    (fun i => hCe (Is N) Fm i n₀ north x₀ ψ₀ s' hG) i
  set R' : Fin 7 → E7 → Alt 1 := fun k z => s'⁻¹ • chartReading Λ (n3_row (Is N) k) z with hR'
  set b : Fin 7 → ℝ := Fin.cases Cθ (fun _ => Ce) with hb
  have hb0 : ∀ k, 0 ≤ b k := fun k => by
    refine Fin.cases ?_ (fun j => ?_) k <;> simp [hb] <;> assumption
  have hrows : ∀ k, JB 3 (ball (0 : E7) 1) (R' k) (b k) := by
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa [hb, hR', n3_row] using hrow0
    · simpa [hb, hR', n3_row] using hrowe j
  have hJN := n3_mat_jb isOpen_ball hb0 hrows
  have hsum : ∑ k, b k = Cθ + 6 * Ce := by
    simp [hb, Fin.sum_univ_succ]
  rw [hsum] at hJN
  have hNeq : ∀ z, s'⁻¹ • cofrMap (Is N) Λ z = n3_mat (fun k => R' k z) := by
    intro z
    simp only [hR']
    rw [n3_mat_smul, n3_cofrMap_rows]
  have hJN' : JB 3 (ball (0 : E7) 1) (fun w => s'⁻¹ • cofrMap (Is N) Λ w) (Cθ + 6 * Ce) :=
    hJN.congr isOpen_ball (fun z _ => (hNeq z).symm)
  refine ⟨hJN'.1, fun w hw j hj => (hJN'.2 j hj w hw).trans (le_max_right _ _)⟩

end N3
end ArrNear
end Approx
end EinsteinSmallDiameter
