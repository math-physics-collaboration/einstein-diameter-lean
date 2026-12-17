import EinsteinSmallDiameter.Approx.ReducedFarSkel
import EinsteinSmallDiameter.Approx.ReducedFarMid

/-!
# `kd_mid`, part 1: the cut-off as a differentiable function

`rmid_cutoff_pt`: at `p` with `2R ≤ r_min(π p)`, the function `q ↦ cutoff(r_min(π q)/2R)` is differentiable at `p`, and its
differential is `s ∘ cofr_p` with `‖s‖ ≤ K R⁻¹ · 1_{r_min ≤ 4R}` (no derivative where `r_min > 4R`, the cut-off being locally
constant there).  `kdm_cutoff_frame` does not state differentiability; this adds it and the support information.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion RminLip Curv

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Differentiability of the cut-off function at `p` with `2R ≤ r_min`, plus the frame form of its differential. -/
theorem rmid_cutoff_pt (I : ConstructionInput) (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ t, |deriv cutoff t| ≤ K)
    (p : BulkCover I.D) (h2 : 2 * I.P.R ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p)) :
    MDifferentiableAt 𝓘₇ 𝓘(ℝ, ℝ) (fun q : BulkCover I.D => cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) /
      (2 * I.P.R))) p ∧
    ∃ s : E7 →L[ℝ] ℝ,
      (mfderiv 𝓘₇ 𝓘(ℝ, ℝ) (fun q : BulkCover I.D => cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) /
        (2 * I.P.R))) p : E7 →L[ℝ] ℝ) = s.comp (cofr I p) ∧
      ‖s‖ ≤ K * (if rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) ≤ 4 * I.P.R then I.P.R⁻¹ else 0) := by
  have hR := I.P.R_pos
  have hcont : Continuous (fun q : BulkCover I.D => rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q)) :=
    (continuous_rmin I.P.L2_pos I.P.L3_pos I.P.LT_pos).comp (bt_bulkProj_smooth I.D).continuous
  by_cases h4 : rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) ≤ 4 * I.P.R
  · rw [if_pos h4]
    obtain ⟨s, hs1, hs2⟩ := rml_cutoff_frame_pt I K hK0 hK p
    refine ⟨?_, s, hs1, by rwa [← div_eq_mul_inv]⟩
    have hlt : rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) < I.P.LT / 4 := by have := I.P.R_lt_LT; linarith
    obtain ⟨q, hq, hqr⟩ := rml_single I.P (bulkProj I.D p) hlt
    have hcq : Continuous (fun q' : BulkCover I.D => rPlane I.P.L2 I.P.L3 I.P.LT q (bulkProj I.D q')) :=
      (continuous_rPlane _ _ _ q).comp (bt_bulkProj_smooth I.D).continuous
    have hev : ∀ᶠ q' in nhds p, rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q') =
        rPlane I.P.L2 I.P.L3 I.P.LT q (bulkProj I.D q') := by
      filter_upwards [hcq.continuousAt.eventually_lt continuousAt_const hq] with q' h using hqr _ h
    have hh : (fun q' : BulkCover I.D => cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q') / (2 * I.P.R))) =ᶠ[nhds p]
        fun q' => cutoff (rPlane I.P.L2 I.P.L3 I.P.LT q (bulkProj I.D q') / (2 * I.P.R)) := by
      filter_upwards [hev] with q' h
      rw [h]
    refine (hh.mdifferentiableAt_iff).2 ?_
    have hrq : rPlane I.P.L2 I.P.L3 I.P.LT q (bulkProj I.D p) = rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) :=
      (hqr _ hq).symm
    have hnorm : ‖rmlY I.P q (toE6 (bulkProj I.D p))‖ = rPlane I.P.L2 I.P.L3 I.P.LT q (bulkProj I.D p) := by
      rw [← rml_r_eq, Equiv.symm_apply_apply]
    have hrpos : 0 < ‖rmlY I.P q (toE6 (bulkProj I.D p))‖ := by rw [hnorm, hrq]; linarith
    obtain ⟨hsm, -⟩ := rml_flat_part I.P q I.P.R K hR hK _ hrpos
    have hfsm : ContDiffAt ℝ ∞ ((fun y' : H => cutoff (rPlane I.P.L2 I.P.L3 I.P.LT q y' / (2 * I.P.R))) ∘ toE6.symm)
        (toE6 (bulkProj I.D p)) := by
      have e : ((fun y' : H => cutoff (rPlane I.P.L2 I.P.L3 I.P.LT q y' / (2 * I.P.R))) ∘ toE6.symm) =
          fun w : E6 => cutoff (‖rmlY I.P q w‖ / (2 * I.P.R)) := by
        funext w; simp only [Function.comp, rml_r_eq]
      rw [e]; exact hsm
    obtain ⟨hmd, -⟩ := bt_mdiff_flat _ _ hfsm
    have hπ : MDifferentiableAt 𝓘₇ 𝓘(ℝ, E6) (bulkProj I.D) p :=
      (bt_bulkProj_smooth I.D).mdifferentiableAt (by simp)
    exact hmd.comp p hπ
  · rw [if_neg h4, mul_zero]
    push_neg at h4
    have hev : (fun q : BulkCover I.D => cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) / (2 * I.P.R))) =ᶠ[nhds p]
        fun _ => (0 : ℝ) := by
      filter_upwards [(continuousAt_const (y := 4 * I.P.R)).eventually_lt hcont.continuousAt h4] with q hq
      exact cutoff_of_ge ((le_div_iff₀ (by positivity)).2 (by linarith))
    refine ⟨(hev.mdifferentiableAt_iff).2 mdifferentiableAt_const, 0, ?_, by simp⟩
    rw [hev.mfderiv_eq, mfderiv_const]
    ext v; rfl

end Approx
end EinsteinSmallDiameter
