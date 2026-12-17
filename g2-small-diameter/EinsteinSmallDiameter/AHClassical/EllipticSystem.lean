import EinsteinSmallDiameter.AHClassical.EllipticLeaves5
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds

namespace EinsteinSmallDiameter.AHClassical

open Real

theorem ellSys_kOfB_hasDerivAt {t : ℝ} (ht : π < t) :
    HasDerivAt kOfB (kOfB t * (1 - kOfB t ^ 2) /
      (2 * (ellipticE (kOfB t) - (1 - kOfB t ^ 2) * ellipticK (kOfB t)))) t := by
  obtain ⟨⟨h0, h1⟩, hKt⟩ := kOfB_spec ht
  have hdiff : DifferentiableAt ℝ kOfB t :=
    (kOfB_contDiffOn.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by simp)
  have hq : 0 < 1 - kOfB t ^ 2 := by nlinarith
  have hD := ellE_sub_mul_ellK_ge h0.le h1
  have hDpos : 0 < ellipticE (kOfB t) - (1 - kOfB t ^ 2) * ellipticK (kOfB t) := by
    have : 0 < kOfB t ^ 2 * π / 4 := by positivity
    linarith
  have hK := ellK_hasDerivAt h0 h1
  have hcomp : HasDerivAt (fun s => 2 * ellipticK (kOfB s))
      (2 * (((ellipticE (kOfB t) - (1 - kOfB t ^ 2) * ellipticK (kOfB t)) /
        (kOfB t * (1 - kOfB t ^ 2))) * deriv kOfB t)) t :=
    ((hK.comp t hdiff.hasDerivAt).const_mul 2)
  have heq : (fun s => 2 * ellipticK (kOfB s)) =ᶠ[nhds t] id := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using (kOfB_spec hs).2
  have h1' : HasDerivAt (fun s => 2 * ellipticK (kOfB s)) 1 t :=
    (hasDerivAt_id t).congr_of_eventuallyEq heq
  have hu := hcomp.unique h1'
  have hne : kOfB t ≠ 0 := h0.ne'
  have : deriv kOfB t = kOfB t * (1 - kOfB t ^ 2) /
      (2 * (ellipticE (kOfB t) - (1 - kOfB t ^ 2) * ellipticK (kOfB t))) := by
    field_simp
    field_simp at hu
    linarith
  rw [← this]; exact hdiff.hasDerivAt

theorem ellSys_qT_hasDerivAt {t : ℝ} (ht : π < t) :
    HasDerivAt qT (-(1 - qT t) * qT t / (ET t - qT t * t / 2)) t := by
  obtain ⟨⟨h0, h1⟩, hKt⟩ := kOfB_spec ht
  have hd := ellSys_kOfB_hasDerivAt ht
  have hq : 0 < 1 - kOfB t ^ 2 := by nlinarith
  have hD := ellE_sub_mul_ellK_ge h0.le h1
  have hDpos : 0 < ellipticE (kOfB t) - (1 - kOfB t ^ 2) * ellipticK (kOfB t) := by
    have : 0 < kOfB t ^ 2 * π / 4 := by positivity
    linarith
  have h := ((hd.pow 2).const_sub 1)
  have hK : ellipticK (kOfB t) = t / 2 := by linarith
  rw [hK] at hDpos h
  have h3 : ellipticE (kOfB t) - (1 - kOfB t ^ 2) * (t / 2) ≠ 0 := hDpos.ne'
  have h2 : ellipticE (kOfB t) - (1 - kOfB t ^ 2) * t / 2 ≠ 0 := by
    intro hh; apply h3; linarith
  unfold qT ET
  refine HasDerivAt.congr_deriv h ?_
  simp only [Nat.cast_ofNat]
  field_simp
  ring

theorem ellSys_ET_hasDerivAt {t : ℝ} (ht : π < t) :
    HasDerivAt ET (qT t * (ET t - t / 2) / (2 * (ET t - qT t * t / 2))) t := by
  obtain ⟨⟨h0, h1⟩, hKt⟩ := kOfB_spec ht
  have hd := ellSys_kOfB_hasDerivAt ht
  have hq : 0 < 1 - kOfB t ^ 2 := by nlinarith
  have hD := ellE_sub_mul_ellK_ge h0.le h1
  have hDpos : 0 < ellipticE (kOfB t) - (1 - kOfB t ^ 2) * ellipticK (kOfB t) := by
    have : 0 < kOfB t ^ 2 * π / 4 := by positivity
    linarith
  have hE := (ellE_hasDerivAt h0 h1).comp t hd
  have hK : ellipticK (kOfB t) = t / 2 := by linarith
  rw [hK] at hDpos hE
  have h3 : ellipticE (kOfB t) - (1 - kOfB t ^ 2) * (t / 2) ≠ 0 := hDpos.ne'
  have h2 : ellipticE (kOfB t) - (1 - kOfB t ^ 2) * t / 2 ≠ 0 := by
    intro hh; apply h3; linarith
  unfold qT ET
  refine HasDerivAt.congr_deriv hE ?_
  field_simp

theorem ellSys_qT_le_exp {t : ℝ} (ht : π < t) : qT t ≤ Real.exp 8 * Real.exp (-t) := by
  obtain ⟨⟨h0, h1⟩, hKt⟩ := kOfB_spec ht
  have hq : 0 < 1 - kOfB t ^ 2 := by nlinarith
  have h := ellK_le_half_log h0 h1
  have hlog : Real.log (1 / (1 - kOfB t ^ 2)) ≥ t - 8 := by linarith
  rw [one_div, Real.log_inv] at hlog
  have : Real.log (qT t) ≤ 8 - t := by unfold qT; linarith
  calc qT t = Real.exp (Real.log (qT t)) := (Real.exp_log hq).symm
    _ ≤ Real.exp (8 + -t) := Real.exp_le_exp.2 (by linarith)
    _ = _ := Real.exp_add _ _

theorem ellSys_exp_neg_le_qT {t : ℝ} (ht : π < t) : Real.exp (-t) ≤ qT t := by
  obtain ⟨⟨h0, h1⟩, hKt⟩ := kOfB_spec ht
  have hq : 0 < 1 - kOfB t ^ 2 := by nlinarith
  have h := ellK_ge_half_log h0 h1
  rw [one_div, Real.log_inv] at h
  calc Real.exp (-t) ≤ Real.exp (Real.log (qT t)) := Real.exp_le_exp.2 (by unfold qT; linarith)
    _ = qT t := Real.exp_log hq

theorem ellSys_ET_sub_qT_ge_quarter {t : ℝ} (ht : 4 ≤ t) : 1 / 4 ≤ ET t - qT t * t / 2 := by
  have hpt : π < t := by linarith [Real.pi_lt_d2]
  obtain ⟨⟨h0, h1⟩, hKt⟩ := kOfB_spec hpt
  have hq : 0 < 1 - kOfB t ^ 2 := by nlinarith
  have h3 := ellK_le_pi_div_sqrt h0.le h1
  have h4 := ellE_sub_mul_ellK_ge h0.le h1
  have hs : 0 < Real.sqrt (1 - kOfB t ^ 2) := Real.sqrt_pos.2 hq
  have hsq := Real.sq_sqrt hq.le
  set s := Real.sqrt (1 - kOfB t ^ 2)
  have hKe : t / 2 ≤ π / (2 * s) := by linarith
  have hs' : s * t ≤ π := by
    rw [le_div_iff₀ (by positivity)] at hKe; nlinarith
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hs2 : s ≤ π / 4 := by nlinarith
  have hq2 : 1 - kOfB t ^ 2 ≤ (π / 4) ^ 2 := by rw [← hsq]; nlinarith
  have hk2 : 1 - (π / 4) ^ 2 ≤ kOfB t ^ 2 := by linarith
  unfold ET qT
  have : ellipticE (kOfB t) - (1 - kOfB t ^ 2) * t / 2
      = ellipticE (kOfB t) - (1 - kOfB t ^ 2) * ellipticK (kOfB t) := by
    have hK : ellipticK (kOfB t) = t / 2 := by linarith
    rw [hK]; ring
  rw [this]
  nlinarith

end EinsteinSmallDiameter.AHClassical
