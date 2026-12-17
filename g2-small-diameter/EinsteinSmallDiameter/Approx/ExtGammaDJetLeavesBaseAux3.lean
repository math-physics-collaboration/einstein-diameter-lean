import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesBaseAux2

/-!
# `Rb_jets` helper 3 (DJ-5): jets of `Rem` through the `JB` calculus
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace BaseAux

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX GaugeExtX.JFAux BulkTorsion
open EinsteinSmallDiameter.Approx.ExtJet

theorem norm_wedgeNX_le (a b : NX →L[ℝ] ℝ) : ‖wedgeNX a b‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  rw [wedgeNX_apply, Fin.prod_univ_two, Real.norm_eq_abs]
  have h1 : |a (v 0)| ≤ ‖a‖ * ‖v 0‖ := by simpa using a.le_opNorm (v 0)
  have h2 : |a (v 1)| ≤ ‖a‖ * ‖v 1‖ := by simpa using a.le_opNorm (v 1)
  have h3 : |b (v 0)| ≤ ‖b‖ * ‖v 0‖ := by simpa using b.le_opNorm (v 0)
  have h4 : |b (v 1)| ≤ ‖b‖ * ‖v 1‖ := by simpa using b.le_opNorm (v 1)
  have m1 : |a (v 0) * b (v 1)| ≤ ‖a‖ * ‖b‖ * (‖v 0‖ * ‖v 1‖) := by
    rw [abs_mul]
    calc |a (v 0)| * |b (v 1)| ≤ (‖a‖ * ‖v 0‖) * (‖b‖ * ‖v 1‖) := by gcongr
      _ = _ := by ring
  have m2 : |a (v 1) * b (v 0)| ≤ ‖a‖ * ‖b‖ * (‖v 0‖ * ‖v 1‖) := by
    rw [abs_mul]
    calc |a (v 1)| * |b (v 0)| ≤ (‖a‖ * ‖v 1‖) * (‖b‖ * ‖v 0‖) := by gcongr
      _ = _ := by ring
  have := abs_sub (a (v 0) * b (v 1)) (a (v 1) * b (v 0))
  nlinarith

/-- `wedgeNX` as a continuous bilinear map. -/
noncomputable def wedgeNXC : (NX →L[ℝ] ℝ) →L[ℝ] (NX →L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin 2]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun a b => wedgeNX a b)
      (fun a a' b => by ext v; simp [wedgeNX_apply]; ring)
      (fun c a b => by ext v; simp [wedgeNX_apply]; ring)
      (fun a b b' => by ext v; simp [wedgeNX_apply]; ring)
      (fun c a b => by ext v; simp [wedgeNX_apply]; ring))
    2 (fun a b => by simpa [mul_assoc] using norm_wedgeNX_le a b)

theorem wedgeNXC_apply (a b : NX →L[ℝ] ℝ) : wedgeNXC a b = wedgeNX a b := rfl

theorem JB_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {U : Set NX} {ξ : NX} {L B : ℝ}
    {f g : NX → E} (h : ∀ η, f η = g η) (hf : JB k U ξ L B f) : JB k U ξ L B g := by
  have : f = g := funext h
  rw [← this]; exact hf

theorem cfL_JB (P : Params) (k : ℕ) {U : Set NX} {ξ : NX} (hξ : ‖ξ‖ ≤ P.LT) (a : Fin 6) :
    JB k U ξ P.LT 2 (cfL P a) := by
  have hT := P.LT_pos
  have hq : 0 ≤ 1 / (8 * P.LT) := by positivity
  refine JB.affine hT (cfA a) (cfQ P a) (cfL P a) (1 / (8 * P.LT)) 2 hq (norm_cfQ_apply_le P a) (fun η => rfl) ?_ ?_
  · have h1 := norm_cfA_le a
    have : 1 / (8 * P.LT) * ‖ξ‖ ≤ 1 / 8 := by
      calc 1 / (8 * P.LT) * ‖ξ‖ ≤ 1 / (8 * P.LT) * P.LT := by gcongr
        _ = 1 / 8 := by field_simp
    linarith
  · rw [one_div, mul_inv]
    have : (0:ℝ) < P.LT⁻¹ := inv_pos.mpr hT
    nlinarith

theorem Wc_JB (P : Params) (k : ℕ) {U : Set NX} {ξ : NX} (hU : IsOpen U) (hξU : ξ ∈ U) (hξ : ‖ξ‖ ≤ P.LT)
    (a b : Fin 6) : JB k U ξ P.LT (2 * 2 * 2 * 2 ^ k) (Wc P a b) := by
  have := JB.bil hU hξU P.LT_pos wedgeNXC (β := 2) (by norm_num) (fun x y => by
    rw [wedgeNXC_apply]; exact norm_wedgeNX_le x y) (cfL_JB P k hξ a) (cfL_JB P k hξ b)
  exact this

/-- `c · X_j • W_{ab}` -/
theorem term1_JB (P : Params) (k : ℕ) {U : Set NX} {ξ : NX} (hU : IsOpen U) (hξU : ξ ∈ U) (hξ : ‖ξ‖ ≤ P.LT)
    (c : ℝ) (j : Fin 3) (a b : Fin 6) :
    JB k U ξ P.LT (1 * (|c| * P.LT) * (2 * 2 * 2 * 2 ^ k) * 2 ^ k) (fun η => (c * η.2 j) • Wc P a b η) := by
  have := JB.bil hU hξU P.LT_pos (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (NX [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin 2]→L[ℝ] ℝ))
    (β := 1) (by norm_num) (fun x y => by simpa using norm_smul_le x y) (scal_JB P k hξ c j) (Wc_JB P k hU hξU hξ a b)
  simpa only [ContinuousLinearMap.lsmul_apply] using this

/-- `c · (X_i X_j) • W_{ab}` -/
theorem term2_JB (P : Params) (k : ℕ) {U : Set NX} {ξ : NX} (hU : IsOpen U) (hξU : ξ ∈ U) (hξ : ‖ξ‖ ≤ P.LT)
    (c : ℝ) (i j : Fin 3) (a b : Fin 6) :
    JB k U ξ P.LT (1 * (1 * (|c| * P.LT) * (|(1:ℝ)| * P.LT) * 2 ^ k) * (2 * 2 * 2 * 2 ^ k) * 2 ^ k)
      (fun η => (c * (η.2 i * η.2 j)) • Wc P a b η) := by
  have hs := JB.bil hU hξU P.LT_pos (ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (β := 1) (by norm_num)
    (fun x y => by simpa using norm_mul_le x y) (scal_JB P k hξ c i) (scal_JB P k hξ 1 j)
  have hs' : JB k U ξ P.LT (1 * (|c| * P.LT) * (|(1:ℝ)| * P.LT) * 2 ^ k) (fun η : NX => c * (η.2 i * η.2 j)) :=
    JB_congr (fun η => by simp only [ContinuousLinearMap.mul_apply']; ring) hs
  have := JB.bil hU hξU P.LT_pos (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (NX [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin 2]→L[ℝ] ℝ))
    (β := 1) (by norm_num) (fun x y => by simpa using norm_smul_le x y) hs' (Wc_JB P k hU hξU hξ a b)
  simpa only [ContinuousLinearMap.lsmul_apply] using this

/-- The remainder `Remf`: jets at order `≤ 3`, size `≤ 21000 m̃ ε`. -/
theorem Remf_JB (P : Params) (h23 : P.L2 = P.L3) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi)
    {ξ : NX} (hξ : ‖ξ‖ ≤ P.LT) :
    JB 3 Set.univ ξ P.LT (21000 * Scales.mt P * Scales.ε P) (Remf P) := by
  have hU : IsOpen (Set.univ : Set NX) := isOpen_univ
  have hξU : ξ ∈ (Set.univ : Set NX) := Set.mem_univ _
  have hmt : 0 < Scales.mt P := BulkTorsion.mt_pos P
  have hT := P.LT_pos
  have hε := PotAux2a.eps_pos P h23 hgs
  have ht := ExtJet.mt_LT_eq P hgs
  have ht32 := Gauge8.mt_mul_LT_le P
  have hpi := Real.pi_le_four
  have a1 := term1_JB P 3 hU hξU hξ (-(10 * Scales.mt P ^ 2)) 2 1 2
  have a2 := term1_JB P 3 hU hξU hξ (-(10 * Scales.mt P ^ 2)) 1 1 0
  have a3 := term1_JB P 3 hU hξU hξ (-(10 * Scales.mt P ^ 2)) 0 2 0
  have a4 := term1_JB P 3 hU hξU hξ (10 * Scales.mt P ^ 2) 0 5 4
  have a5 := term2_JB P 3 hU hξU hξ (-(20 * Scales.mt P ^ 3)) 0 1 1 4
  have a6 := term2_JB P 3 hU hξU hξ (-(20 * Scales.mt P ^ 3)) 0 0 2 4
  have h := (((((a1.add hU hξU a2).add hU hξU a3).add hU hξU a4).add hU hξU a5).add hU hξU a6)
  refine JB.mono (JB_congr (g := Remf P) (fun η => ?_) h) hT ?_
  · ext v
    simp only [Remf, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  have e1 : |(-(10 * Scales.mt P ^ 2))| = 10 * Scales.mt P ^ 2 := by
    rw [abs_neg, abs_of_pos (by positivity)]
  have e2 : |(10 * Scales.mt P ^ 2)| = 10 * Scales.mt P ^ 2 := abs_of_pos (by positivity)
  have e3 : |(-(20 * Scales.mt P ^ 3))| = 20 * Scales.mt P ^ 3 := by
    rw [abs_neg, abs_of_pos (by positivity)]
  rw [e1, e2, e3, abs_one]
  have hε' : Scales.ε P = 5 / Real.pi * (Scales.mt P * P.LT) := by
    have : Real.pi ≠ 0 := Real.pi_pos.ne'
    rw [ht]; field_simp
  -- `t = m̃ L_T`
  set t := Scales.mt P * P.LT with htdef
  have ht0 : 0 < t := by positivity
  have htε : t ≤ 4 / 5 * Scales.ε P := by
    rw [ht]
    have := mul_le_mul_of_nonneg_right hpi hε.le
    nlinarith
  have hLT : Scales.mt P ^ 3 * P.LT ^ 2 = Scales.mt P * t ^ 2 := by rw [htdef]; ring
  have hLT2 : Scales.mt P ^ 2 * P.LT = Scales.mt P * t := by rw [htdef]; ring
  have : (1 * (10 * Scales.mt P ^ 2 * P.LT) * (2 * 2 * 2 * 2 ^ 3) * 2 ^ 3 +
      1 * (10 * Scales.mt P ^ 2 * P.LT) * (2 * 2 * 2 * 2 ^ 3) * 2 ^ 3 +
      1 * (10 * Scales.mt P ^ 2 * P.LT) * (2 * 2 * 2 * 2 ^ 3) * 2 ^ 3 +
      1 * (10 * Scales.mt P ^ 2 * P.LT) * (2 * 2 * 2 * 2 ^ 3) * 2 ^ 3 +
      1 * (1 * (20 * Scales.mt P ^ 3 * P.LT) * (1 * P.LT) * 2 ^ 3) * (2 * 2 * 2 * 2 ^ 3) * 2 ^ 3 +
      1 * (1 * (20 * Scales.mt P ^ 3 * P.LT) * (1 * P.LT) * 2 ^ 3) * (2 * 2 * 2 * 2 ^ 3) * 2 ^ 3) =
      20480 * (Scales.mt P * t) + 163840 * (Scales.mt P * t ^ 2) := by
    rw [← hLT, ← hLT2]; ring
  refine this.trans_le ?_
  have h1 : t ^ 2 ≤ t / 32 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hmt.le, mul_le_mul_of_nonneg_left htε hmt.le]

theorem Rb_jets_aux : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (a b : ℝ), |a| ≤ 1 / 8 → |b| ≤ 1 / 8 →
    ∀ (Fm : Fam) (n₀ : Construction.E3), JetB P 3 (Rb P Fm a b n₀) (C * Scales.mt P * Scales.ε P) := by
  obtain ⟨Cα, hCα0, hα⟩ := chartCoframe_jets
  choose Ck hCk0 hCk using jets_wedge_sum
  set Cs := Ck 0 + Ck 1 + Ck 2 + Ck 3 with hCs
  have hCs0 : 0 ≤ Cs := by have := hCk0 0; have := hCk0 1; have := hCk0 2; have := hCk0 3; positivity
  have hCkle : ∀ m ≤ 3, Ck m ≤ Cs := by
    intro m hm
    have := hCk0 0; have := hCk0 1; have := hCk0 2; have := hCk0 3
    interval_cases m <;> simp only [hCs] <;> linarith
  refine ⟨21000 + 8 * Cs * Cα ^ 2, by positivity, fun P h23 hgs a b ha hb Fm n₀ => ?_⟩
  have hT := P.LT_pos
  have hmt : 0 < Scales.mt P := BulkTorsion.mt_pos P
  have hε := PotAux2a.eps_pos P h23 hgs
  have hU : IsOpen (Set.univ : Set NX) := isOpen_univ
  have hpi := Real.pi_le_four
  have hαs : ∀ i, ContDiffOn ℝ ∞ (chartCoframe P Fm n₀ i) Set.univ := fun i => (hα P h23 Fm n₀ i).1.contDiffOn
  have hsm : ContDiffOn ℝ ∞ (fun η => form2 P Fm n₀ (fun i j _ => wc P Fm a b n₀ i j) η) Set.univ := by
    unfold form2
    refine ContDiffOn.sum (fun i _ => ContDiffOn.sum (fun j _ => ?_))
    have := JFAux.contDiffOn_bil wedgeNXC (hαs i) (hαs j)
    exact (this.const_smul (((1 : ℝ) / 2) * wc P Fm a b n₀ i j))
  have hmain : ∀ ξ : NX, ‖ξ.1‖ ≤ P.LT → ‖ξ.2‖ ≤ 9 * P.LT / 32 →
      JB 3 Set.univ ξ P.LT ((21000 + 8 * Cs * Cα ^ 2) * Scales.mt P * Scales.ε P) (Rb P Fm a b n₀) := by
    intro ξ h1 h2
    have hξ : ‖ξ‖ ≤ P.LT := by
      rw [Prod.norm_def]; exact max_le h1 (by linarith)
    have hξU : ξ ∈ (Set.univ : Set NX) := Set.mem_univ _
    have hR := Remf_JB P h23 hgs hξ
    have hBw : 0 ≤ 8 * Scales.mt P * Scales.ε P := by positivity
    have hW : JB 3 Set.univ ξ P.LT (Cs * (8 * Scales.mt P * Scales.ε P) * Cα ^ 2)
        (fun η => form2 P Fm n₀ (fun i j _ => wc P Fm a b n₀ i j) η) := by
      refine ⟨hsm, fun m hm => ?_⟩
      have h := hCk m (fun i j _ => (1 / 2 : ℝ) * wc P Fm a b n₀ i j) (chartCoframe P Fm n₀) Set.univ ξ
        Cα (8 * Scales.mt P * Scales.ε P) P.LT hU hξU hT hCα0 hBw
        (fun i j => contDiffOn_const) hαs ?_ ?_
      · refine h.trans ?_
        have : 0 ≤ P.LT ^ (-(m : ℤ)) := by positivity
        have h3 : Ck m * (8 * Scales.mt P * Scales.ε P) * Cα ^ 2 ≤ Cs * (8 * Scales.mt P * Scales.ε P) * Cα ^ 2 := by
          have := hCkle m hm
          gcongr
        exact mul_le_mul_of_nonneg_right h3 this
      · intro i j m' hm'
        rcases Nat.eq_zero_or_pos m' with rfl | hm0
        · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
          simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]
          have := wc_abs_le P h23 hgs Fm a b ha hb n₀ i j
          rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
          have h4 : 4 * Real.pi * Scales.mt P * Scales.ε P ≤ 16 * Scales.mt P * Scales.ε P := by
            have := mul_nonneg hmt.le hε.le
            nlinarith
          nlinarith
        · rw [iteratedFDeriv_const_of_ne (by omega)]
          simp only [Pi.zero_apply, norm_zero]
          positivity
      · intro i m' hm'
        have := (hα P h23 Fm n₀ i).2 m' (by omega) ξ (by linarith) (by linarith)
        exact this
    have hsub := hR.sub hU hξU hW
    have hRb : ∀ η, (Remf P η - form2 P Fm n₀ (fun i j _ => wc P Fm a b n₀ i j) η) = Rb P Fm a b n₀ η :=
      fun η => (Rb_eq P Fm a b n₀ η).symm
    refine JB.mono (JB_congr hRb hsub) hT (le_of_eq ?_)
    ring
  refine ⟨(hmain 0 (by simp [hT.le]) (by simp; positivity)).1.mono (Set.subset_univ _), ?_⟩
  intro m hm ξ h1 h2
  exact (hmain ξ h1 h2).2 m hm

end BaseAux
end DJet
end Approx
end EinsteinSmallDiameter
