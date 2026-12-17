import EinsteinSmallDiameter.Construction.NearPlane
import EinsteinSmallDiameter.Construction.NearPlaneDoubled0
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Helpers for the near-plane charts (norm of `Xt`, radius of the product chart: `rmin (chartF n X) = ‖X‖`)
-/

open scoped ContDiff Manifold
open Topology
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel

namespace EinsteinSmallDiameter.Construction.PrequantumCert

theorem npd_norm_Xt (z : C2) : ‖Xt z‖ = sqNorm z := by
  have h0 : 0 ≤ sqNorm z := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, ← Real.sqrt_sq h0]
  congr 1
  simp only [Xt, xh]
  simp [Complex.normSq_apply, sqNorm, Complex.mul_re, Complex.mul_im, sq_abs, Real.norm_eq_abs, mul_pow]
  ring

theorem npd_rPlane_chartF (P : Params) (Fm : Fam) (n X : E3) :
    rPlane P.L2 P.L3 P.LT ⟨Fm, 0, 0, 0, by simp [Fam.par]⟩ (chartF P Fm n X) = ‖X‖ := by
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have hT := P.LT_pos
  rw [EuclideanSpace.norm_eq]
  simp only [rPlane, Xpl, XP, chartF, prodChart, Fin.sum_univ_three]
  congr 1
  simp [sq_abs]
  field_simp
  ring

/-- `rmin (chartF n X) = ‖X‖` for `‖X‖ < r₁`. -/
theorem npd_rmin_chartF (P : Params) (Fm : Fam) (n X : E3) (hX : ‖X‖ < P.r1) :
    rmin P.L2 P.L3 P.LT (chartF P Fm n X) = ‖X‖ := by
  have hT := P.LT_pos
  apply le_antisymm
  · rw [← npd_rPlane_chartF P Fm n X]
    exact rmin_le_rPlane _ _ _ _ _
  · refine le_ciInf fun p => ?_
    by_contra hlt
    rw [not_le] at hlt
    have hle := P.r1_le
    by_cases hp : p = ⟨Fm, 0, 0, 0, by simp [Fam.par]⟩
    · subst hp; rw [npd_rPlane_chartF] at hlt; exact lt_irrefl _ hlt
    · refine tubes_disjoint hT P.L2_ge P.L3_ge hp (chartF P Fm n X) (by linarith) ?_
      rw [npd_rPlane_chartF]; linarith

theorem npd_sq_N (z : C2) : ‖(WithLp.toLp 2 z : WithLp 2 (ℂ × ℂ))‖ ^ 2 = sqNorm z := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [sqNorm, Complex.sq_norm]

theorem npd_shell_preconnected (a b : ℝ) (ha : 0 ≤ a) :
    IsPreconnected {z : C2 | a < sqNorm z ∧ sqNorm z < b} := by
  have hrk : 1 < Module.rank ℝ (WithLp 2 (ℂ × ℂ)) := by
    rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).rank_eq]
    simp
    norm_num
  have hT : IsPreconnected (Metric.sphere (0 : WithLp 2 (ℂ × ℂ)) 1) :=
    (isConnected_sphere hrk 0 zero_le_one).isPreconnected
  have hI : IsPreconnected (Set.Ioo (Real.sqrt a) (Real.sqrt b)) := isPreconnected_Ioo
  have hprod := hI.prod hT
  let f : ℝ × WithLp 2 (ℂ × ℂ) → C2 := fun p => WithLp.ofLp (p.1 • p.2)
  have hf : Continuous f := (WithLp.prod_continuous_ofLp 2 ℂ ℂ).comp (continuous_fst.smul continuous_snd)
  have himg := hprod.image f hf.continuousOn
  convert himg using 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_prod, Set.mem_Ioo, Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨h1, h2⟩
    set u : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 z with hu
    have hN2 : ‖u‖ ^ 2 = sqNorm z := npd_sq_N z
    have hN : 0 < ‖u‖ := by
      rcases (norm_nonneg u).lt_or_eq with h | h
      · exact h
      · rw [← h] at hN2; nlinarith
    refine ⟨(‖u‖, ‖u‖⁻¹ • u), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact (Real.sqrt_lt' hN).2 (by rw [hN2]; exact h1)
    · exact (Real.lt_sqrt hN.le).2 (by rw [hN2]; exact h2)
    · simp [norm_smul, hN.ne']
    · simp only [f, smul_smul, mul_inv_cancel₀ hN.ne', one_smul]
      rfl
  · rintro ⟨⟨t, w⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    simp only at h3 h1 h2
    have ht : 0 < t := lt_of_le_of_lt (Real.sqrt_nonneg a) h1
    have hs : sqNorm (f (t, w)) = t ^ 2 := by
      have := npd_sq_N (f (t, w))
      rw [← this]
      simp [f, norm_smul, h3, abs_of_pos ht]
    rw [hs]
    constructor
    · exact (Real.sqrt_lt' ht).1 h1
    · exact (Real.lt_sqrt ht.le).1 h2

/-- The punctured tube is preconnected. -/
theorem npd_tubeDom_isPreconnected (P : Params) : IsPreconnected (tubeDom P) := by
  have h := (isPreconnected_univ (α := E3)).prod
    (npd_shell_preconnected 0 (P.r1 / P.gs) le_rfl)
  convert h using 1
  ext ⟨n, z⟩
  simp only [tubeDom, Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, true_and]
  rw [lt_div_iff₀ P.gs_pos, mul_comm]

end EinsteinSmallDiameter.Construction.PrequantumCert
