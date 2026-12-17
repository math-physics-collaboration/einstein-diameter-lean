import EinsteinSmallDiameter.Approx.GlocBound5

/-!
# `gauge8_bound` (final assembly)

`gauge8_bound_proved`: the statement of `Gauge8.gauge8_bound`, from `dA_frame_bound` (punctured tube), continuity of `dA`
at `X = 0` (`ν` depends on `n` only) and `Gauge8.gauge8_of_G`.
-/

open scoped ContDiff Manifold Topology
open Filter MeasureTheory

namespace EinsteinSmallDiameter
namespace Approx
namespace Gauge8

open Construction Nil

variable {Is : ℕ → ConstructionInput}

theorem gauge8_bound_proved (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (n X u v : E3), ‖X‖ < 2 * Scales.rc (Is N).P →
      |(Is N).N.A Fm (n, X) (u, v)| ≤
        C * Scales.mt (Is N).P * (Is N).P.LT * (lamNormE (Is N).P n u + ‖v‖) := by
  obtain ⟨C, hC0, hC⟩ := BulkTorsion.dA_frame_bound
  refine ⟨C, 0, hC0, fun N _ Fm n X u v hX => ?_⟩
  set I := Is N with hIdef
  have hr1 : I.P.r1 = 2 * Scales.rc I.P := by
    have := hI.r1_eq N
    unfold Scales.rc
    rw [hIdef, this]; ring
  have hLT := I.P.LT_pos
  have hmt : 0 < Scales.mt I.P := BulkTorsion.mt_pos I.P
  have hX' : ‖X‖ < I.P.r1 := by rw [hr1]; exact hX
  set CG : ℝ := C * Scales.mt I.P with hCG
  have hCG0 : 0 ≤ CG := by positivity
  have hopen : IsOpen {p : E3 × E3 | ‖p.2‖ < I.P.r1} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hsm := I.N.A_smooth Fm
  have hfd : ContinuousOn (fderiv ℝ (I.N.A Fm)) {p : E3 × E3 | ‖p.2‖ < I.P.r1} :=
    hsm.continuousOn_fderiv_of_isOpen hopen (by simp)
  have hν : ∀ (n : E3) (w : E3 × E3), 0 ≤ lamNormE I.P n w.1 + ‖w.2‖ := by
    intro n w
    unfold lamNormE
    have := norm_nonneg w.2
    have := abs_nonneg (I.P.LT * (w.1 0 - n 1 * w.1 2))
    have := abs_nonneg (I.P.L2 * w.1 1)
    have := abs_nonneg (I.P.L3 * w.1 2)
    linarith
  have hGb : ∀ (p a b : E3 × E3), ‖p.2‖ < I.P.r1 →
      |(fun p u v => fderiv ℝ (I.N.A Fm) p u v - fderiv ℝ (I.N.A Fm) p v u) p a b| ≤
        CG * (lamNormE I.P p.1 a.1 + ‖a.2‖) * (lamNormE I.P p.1 b.1 + ‖b.2‖) := by
    intro p a b hp
    by_cases h0 : p.2 = 0
    · -- continuity at X = 0
      have hpe : p = (p.1, 0) := Prod.ext rfl h0
      set e : E3 := EuclideanSpace.single 0 (1:ℝ) with he
      have hen : ‖e‖ = 1 := by simp [he]
      have hca : ContinuousAt (fderiv ℝ (I.N.A Fm)) p := hfd.continuousAt (hopen.mem_nhds hp)
      have hG : ContinuousAt (fun q : E3 × E3 => fderiv ℝ (I.N.A Fm) q a b - fderiv ℝ (I.N.A Fm) q b a) p :=
        ((hca.clm_apply continuousAt_const).clm_apply continuousAt_const).sub
          ((hca.clm_apply continuousAt_const).clm_apply continuousAt_const)
      have hγ : ContinuousAt (fun t : ℝ => ((p.1, t • e) : E3 × E3)) 0 := by fun_prop
      have hγ0 : ((p.1, (0:ℝ) • e) : E3 × E3) = p := by rw [zero_smul]; exact hpe.symm
      have hcomp : ContinuousAt (fun t : ℝ => fderiv ℝ (I.N.A Fm) (p.1, t • e) a b -
          fderiv ℝ (I.N.A Fm) (p.1, t • e) b a) 0 := by
        have hG' : ContinuousAt (fun q : E3 × E3 => fderiv ℝ (I.N.A Fm) q a b - fderiv ℝ (I.N.A Fm) q b a)
            (p.1, (0:ℝ) • e) := by rw [hγ0]; exact hG
        exact ContinuousAt.comp (f := fun t : ℝ => ((p.1, t • e) : E3 × E3))
          (g := fun q : E3 × E3 => fderiv ℝ (I.N.A Fm) q a b - fderiv ℝ (I.N.A Fm) q b a) (x := 0) hG' hγ
      have htend : Tendsto (fun t : ℝ => |fderiv ℝ (I.N.A Fm) (p.1, t • e) a b -
          fderiv ℝ (I.N.A Fm) (p.1, t • e) b a|) (nhdsWithin 0 (Set.Ioi 0))
          (nhds |fderiv ℝ (I.N.A Fm) p a b - fderiv ℝ (I.N.A Fm) p b a|) := by
        have h1 := (hcomp.tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
        simp only [hγ0] at h1
        exact h1.abs
      have hev : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), |fderiv ℝ (I.N.A Fm) (p.1, t • e) a b -
          fderiv ℝ (I.N.A Fm) (p.1, t • e) b a| ≤
          CG * (lamNormE I.P p.1 a.1 + ‖a.2‖) * (lamNormE I.P p.1 b.1 + ‖b.2‖) := by
        have hr := I.P.r1_pos
        have : Set.Ioo (0:ℝ) I.P.r1 ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT hr
        filter_upwards [this] with t ht
        have hn : ‖(p.1, t • e).2‖ = t := by
          show ‖t • e‖ = t
          rw [norm_smul, hen, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
        have := hC I (hF N) (hI.L2_eq_L3 N) (hI.gs_eq N) Fm (p.1, t • e) (by rw [hn]; exact ht.1)
          (by rw [hn]; exact ht.2) a b
        simpa [hCG, mul_assoc, mul_left_comm, mul_comm] using this
      exact le_of_tendsto htend hev
    · have hn0 : 0 < ‖p.2‖ := norm_pos_iff.2 h0
      have := hC I (hF N) (hI.L2_eq_L3 N) (hI.gs_eq N) Fm p hn0 hp a b
      simpa [hCG, mul_assoc, mul_left_comm, mul_comm] using this
  have hG : ∀ (n X : E3) (w : E3 × E3), ‖X‖ < I.P.r1 →
      ContinuousOn (fun t : ℝ => (fun p u v => fderiv ℝ (I.N.A Fm) p u v - fderiv ℝ (I.N.A Fm) p v u)
        (n, t • X) (0, X) (w.1, t • w.2)) (Set.Icc 0 1) := by
    intro n X w hX'
    have hin : ∀ t ∈ Set.Icc (0:ℝ) 1, (n, t • X) ∈ {p : E3 × E3 | ‖p.2‖ < I.P.r1} := by
      intro t ht
      show ‖t • X‖ < I.P.r1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [norm_nonneg X, ht.1, ht.2]
    have hc : ContinuousOn (fun t : ℝ => fderiv ℝ (I.N.A Fm) (n, t • X)) (Set.Icc 0 1) :=
      hfd.comp (by fun_prop) hin
    have ha : ContinuousOn (fun t : ℝ => ((w.1, t • w.2) : E3 × E3)) (Set.Icc 0 1) := by fun_prop
    exact ((hc.clm_apply continuousOn_const).clm_apply ha).sub ((hc.clm_apply ha).clm_apply continuousOn_const)
  have key := gauge8_of_G I.P (I.N.A Fm) (fun p u v => fderiv ℝ (I.N.A Fm) p u v - fderiv ℝ (I.N.A Fm) p v u)
    I.P.r1 CG hCG0 hsm (fun n X _ => I.N.A_radial Fm n X) (gauge8_h0 (hF N) Fm) (fun p _ u v => rfl) hG hGb
    n X u v hX'
  refine key.trans ?_
  have hν0 := hν n (u, v)
  simp only at hν0
  have hXL : ‖X‖ ≤ I.P.LT := by have := I.P.r1_le; linarith
  have : CG * ‖X‖ * (lamNormE I.P n u + ‖v‖) ≤ CG * I.P.LT * (lamNormE I.P n u + ‖v‖) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXL hCG0) hν0
  refine this.trans (le_of_eq ?_)
  simp only [hCG]

end Gauge8
end Approx
end EinsteinSmallDiameter
