import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesOwnAux1

/-!
# DJ-6 helpers, part 2: jets of the scalar coefficients (functions of `X`, class `JetOK L_T`)

Sharp `Hb∘Bm` (`≤ C ε log(1/ε)`), the increments `w_a(X)_c − w_a(0)_c` (`≤ 2m̃L_T`, linear), the minor increments
(`≤ 16 m̃L_T`), `ρ = Qown + ⋆_0 Φ'` (`≤ C m̃ ε log(1/ε)`), and `Φ'_p`, `p ∈ {0,1,2}` (`≤ C m̃ ε`).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace OwnAux

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX Curv Curv.CM
open EinsteinSmallDiameter.Approx.BulkTorsion
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1b
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1c
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1d
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1e

theorem lin_jet {L : ℝ} (hL : 0 < L) (ℓ : E3a →L[ℝ] ℝ) (q : ℝ) (hq : ‖ℓ‖ ≤ q) :
    JetOK L (q * L) (fun X => ℓ X) := by
  have hq0 : 0 ≤ q := (norm_nonneg _).trans hq
  refine ⟨ℓ.contDiff.contDiffOn, fun k hk x hx => ?_⟩
  rcases Nat.lt_or_ge k 2 with hlt | hge
  · interval_cases k
    · simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one, Real.norm_eq_abs]
      calc |ℓ x| ≤ ‖ℓ‖ * ‖x‖ := by simpa using ℓ.le_opNorm x
        _ ≤ q * L := mul_le_mul hq (by linarith) (norm_nonneg _) hq0
    · have h1 := (aff_iter ℓ 0 x).1
      simp only [add_zero] at h1
      refine h1.trans ?_
      have : L ^ (-((1 : ℕ) : ℤ)) = L⁻¹ := by simp
      rw [this]
      calc ‖ℓ‖ ≤ q := hq
        _ = q * L * L⁻¹ := by field_simp
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have h2 := (aff_iter ℓ 0 x).2 j
    simp only [add_zero] at h2
    rw [h2]
    simp only [norm_zero]
    positivity

theorem q_jet (P : Params) (p : Fin 6) (c : Fin 3) :
    JetOK P.LT (2 * Scales.mt P * P.LT) (fun X => wArr P p X c - wArr P p 0 c) := by
  have hLT := P.LT_pos
  obtain ⟨Lw, c0, hc, hLn⟩ := wArr_affine P p
  have e : (fun X => wArr P p X c - wArr P p 0 c) = fun X => ((EuclideanSpace.proj c : E3a →L[ℝ] ℝ).comp Lw) X := by
    funext X; rw [hc]; simp
  rw [e]
  refine lin_jet hLT _ _ ?_
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc ‖(EuclideanSpace.proj c : E3a →L[ℝ] ℝ)‖ * ‖Lw‖ ≤ 1 * (2 * Scales.mt P) :=
        mul_le_mul (norm_proj_le c) hLn (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem abs_wArr_zero_le (P : Params) (h23 : P.L2 = P.L3) (a : Fin 6) (c : Fin 3) : |wArr P a 0 c| ≤ 1 := by
  have h := (wc_jet P h23 a c).2 0 (by norm_num) 0 (by have := P.LT_pos; simp; positivity)
  simpa [Real.norm_eq_abs] using h

theorem Mnr_jet (P : Params) (h23 : P.L2 = P.L3) (a b : Fin 6) (c1 c2 : Fin 3) :
    JetOK P.LT (16 * Scales.mt P * P.LT) (fun X => Mnr P a b c1 c2 X - Mnr P a b c1 c2 0) := by
  have hLT := P.LT_pos
  have hmt := mt_pos P
  have hmL := mt_LT_le' P h23
  set u : ℝ := 2 * Scales.mt P * P.LT with hu
  have hu0 : 0 < u := by positivity
  have hu16 : u ≤ 1 / 16 := by rw [hu]; nlinarith
  have hq : ∀ (p : Fin 6) (c : Fin 3), JetOK P.LT u (fun X => wArr P p X c - wArr P p 0 c) := fun p c => q_jet P p c
  have hcm : ∀ (r : ℝ), |r| ≤ 1 → ∀ (f : E3a → ℝ), JetOK P.LT u f → JetOK P.LT u (fun X => r * f X) := by
    intro r hr f hf
    have := hf.const_mul r hLT
    refine this.mono hLT ?_
    exact mul_le_of_le_one_left hu0.le hr
  have hpr : ∀ (f g : E3a → ℝ), JetOK P.LT u f → JetOK P.LT u g → JetOK P.LT (2 * u) (fun X => f X * g X) := by
    intro f g hf hg
    refine (hf.mul hLT hg).mono hLT ?_
    nlinarith
  have hid : ∀ X, Mnr P a b c1 c2 X - Mnr P a b c1 c2 0 =
      wArr P a 0 c1 * (wArr P b X c2 - wArr P b 0 c2) + wArr P b 0 c2 * (wArr P a X c1 - wArr P a 0 c1)
      + (wArr P a X c1 - wArr P a 0 c1) * (wArr P b X c2 - wArr P b 0 c2)
      - (wArr P b 0 c1 * (wArr P a X c2 - wArr P a 0 c2) + wArr P a 0 c2 * (wArr P b X c1 - wArr P b 0 c1)
      + (wArr P b X c1 - wArr P b 0 c1) * (wArr P a X c2 - wArr P a 0 c2)) := by
    intro X; unfold Mnr; ring
  have t1 := hcm _ (abs_wArr_zero_le P h23 a c1) _ (hq b c2)
  have t2 := hcm _ (abs_wArr_zero_le P h23 b c2) _ (hq a c1)
  have t3 := hpr _ _ (hq a c1) (hq b c2)
  have t4 := hcm _ (abs_wArr_zero_le P h23 b c1) _ (hq a c2)
  have t5 := hcm _ (abs_wArr_zero_le P h23 a c2) _ (hq b c1)
  have t6 := hpr _ _ (hq b c1) (hq a c2)
  have tot := (((t1.add hLT t2).add hLT t3).sub hLT (((t4.add hLT t5).add hLT t6)))
  refine JetOK.congr hLT (fun X _ => (hid X).symm) (tot.mono hLT ?_)
  nlinarith

/-- The sharp `Hb`: `|Hb| ≤ C ε log(1/ε)` and `|D^k Hb| ≤ C ε`, on `|x| < 1/8`. -/
theorem Hb_sharp : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ x : Assembly.Potentials.E2, ‖x‖ < 1 / 8 →
    |Hb P x| ≤ C * Scales.ε P * Real.log (1 / Scales.ε P) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 6 → ‖iteratedFDeriv ℝ k (Hb P) x‖ ≤ C * Scales.ε P * Real.log (1 / Scales.ε P) := by
  obtain ⟨C0, hC0, h0⟩ := Hb_ball
  obtain ⟨Cg, hCg0, hCg⟩ := greenR1_Ssum_six
  refine ⟨2 * (Cg + 1) + C0, by positivity, fun P h23 hgs x hx => ?_⟩
  have hε0 : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  have hLg := PotAux2a.one_le_logeps P h23 hgs
  obtain ⟨hl1, hl2⟩ := PotAux2a.log_ratio_le P h23 hgs
  have hxb : x ∈ Metric.ball (0 : Assembly.Potentials.E2) (1 / 8) := by simpa using hx
  have hev : Hb P =ᶠ[nhds x] fun x' => 2 * Scales.ε P * (greenR1 x' - Real.log (P.L2 / (2 * P.LT))) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxb] with x' hx'
    have hx'' : ‖x'‖ < 1 / 8 := by simpa using hx'
    simp only [Hb, Ssum_one_of_small x' hx'', mul_one]
  constructor
  · rw [hev.eq_of_nhds]
    have g0 := (hCg 0 (by norm_num) x).1
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at g0
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Scales.ε P)]
    have h1 : |greenR1 x - Real.log (P.L2 / (2 * P.LT))| ≤ Cg + Real.log (1 / Scales.ε P) :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg hl2]; linarith)
    have h2 : Cg + Real.log (1 / Scales.ε P) ≤ (Cg + 1) * Real.log (1 / Scales.ε P) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : (0 : ℝ) ≤ 2 * Scales.ε P)
    have h4 : 0 ≤ Scales.ε P * Real.log (1 / Scales.ε P) := by positivity
    nlinarith
  · intro k hk1 hk6
    have := (h0 P h23 hgs x hx).2 k hk1 hk6
    have h4 : 0 ≤ Scales.ε P := hε0.le
    have h5 : C0 * Scales.ε P ≤ C0 * Scales.ε P * Real.log (1 / Scales.ε P) := by
      have : 0 ≤ C0 * Scales.ε P := by positivity
      nlinarith
    have h6 : 0 ≤ Cg * Scales.ε P * Real.log (1 / Scales.ε P) := by positivity
    nlinarith

theorem hbS_jet : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi →
    JetOK P.LT (C * Scales.ε P * Real.log (1 / Scales.ε P)) (fun X => Hb P (Bm P X)) := by
  obtain ⟨C, hC0, hC⟩ := Hb_sharp
  refine ⟨C, hC0, fun P h23 hgs => ?_⟩
  have hLT := P.LT_pos
  have hε0 : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  have hLg := PotAux2a.one_le_logeps P h23 hgs
  refine JetOK.comp_clm hLT (Hb P) (Metric.ball 0 (1 / 8)) Metric.isOpen_ball (contDiff_Hb P).contDiffOn (Bm P)
    (Bm_ball P) _ ?_
  intro k hk x hx
  have hn : ‖Bm P x‖ < 1 / 8 := by simpa using Bm_ball P x (mem_ball_of_le hLT hx)
  have hB0 : 0 ≤ C * Scales.ε P * Real.log (1 / Scales.ε P) := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one, Nat.cast_zero, neg_zero, zpow_zero]
    rw [Real.norm_eq_abs]
    exact (hC P h23 hgs _ hn).1
  · have h1 := (hC P h23 hgs _ hn).2 k hk0 (by omega)
    have h2 : ‖Bm P‖ ^ k ≤ P.LT ^ (-(k : ℤ)) := by
      rw [zpow_neg_nat]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_Bm_le_inv P) k
    exact mul_le_mul h1 h2 (by positivity) hB0

theorem rho_jet : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ a b : Fin 6,
    JetOK P.LT (C * Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P)) (rho P a b) := by
  obtain ⟨C1, hC1, h1⟩ := hbS_jet
  obtain ⟨C2, hC2, h2⟩ := gR_jet
  refine ⟨4 * C1 + 3 * 512 * C2, by positivity, fun P h23 hgs a b => ?_⟩
  have hLT := P.LT_pos
  have hmt := mt_pos P
  have hε0 : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  have hLg := PotAux2a.one_le_logeps P h23 hgs
  have hmL := ExtJet.mt_LT_eq P hgs
  have hπ : Real.pi / 5 ≤ 1 := by have := Real.pi_lt_d2; linarith
  have hmLε : Scales.mt P * P.LT ≤ Scales.ε P := by
    rw [hmL]; nlinarith
  have T1 := JetOK.const_mul (2 * Scales.mt P * (evp 1 3 a b - evp 2 4 a b)) hLT (h1 P h23 hgs)
  have gg : ∀ (c : Fin 3) (c1 c2 : Fin 3), JetOK P.LT (32 * (C2 * Scales.mt P) * (16 * Scales.mt P * P.LT))
      (fun X => fderiv ℝ (hreg P) X (EuclideanSpace.single c (1 : ℝ)) *
        (Mnr P a b c1 c2 X - Mnr P a b c1 c2 0)) :=
    fun c c1 c2 => JetOK.mul hLT (h2 P h23 hgs c) (Mnr_jet P h23 a b c1 c2)
  have T3 := ((gg 0 1 2).add hLT (gg 1 2 0)).add hLT (gg 2 0 1)
  have total := T1.sub hLT T3
  refine JetOK.congr hLT (fun X hX => ?_) (JetOK.mono hLT total ?_)
  · have hX' : ‖X‖ < P.LT := by rw [mem_ball_zero_iff] at hX; linarith
    rw [rho_eq P hX' a b]
    ring
  · have e1 := abs_evp_le 1 3 a b
    have e2 := abs_evp_le 2 4 a b
    have e4 : |2 * Scales.mt P * (evp 1 3 a b - evp 2 4 a b)| ≤ 4 * Scales.mt P := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Scales.mt P)]
      have := abs_sub (evp 1 3 a b) (evp 2 4 a b)
      nlinarith
    have hLmt : 0 ≤ C1 * Scales.ε P * Real.log (1 / Scales.ε P) := by positivity
    have s1 : |2 * Scales.mt P * (evp 1 3 a b - evp 2 4 a b)| * (C1 * Scales.ε P * Real.log (1 / Scales.ε P)) ≤
        4 * C1 * Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P) := by
      have := mul_le_mul_of_nonneg_right e4 hLmt
      nlinarith
    have s2 : 3 * (32 * (C2 * Scales.mt P) * (16 * Scales.mt P * P.LT)) ≤
        3 * 512 * C2 * Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P) := by
      have a1 : 0 ≤ C2 * Scales.mt P := by positivity
      have a2 : Scales.mt P * P.LT * 1 ≤ Scales.ε P * Real.log (1 / Scales.ε P) := by
        nlinarith [mul_le_mul hmLε hLg zero_le_one hε0.le]
      nlinarith [mul_le_mul_of_nonneg_left a2 a1]
    nlinarith

theorem Phid_small : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ p : Fin 6, p.val < 3 →
    JetOK P.LT (C * Scales.mt P * Scales.ε P) (Phid P p) := by
  obtain ⟨C2, hC2, h2⟩ := gR_jet
  refine ⟨128 * C2, by positivity, fun P h23 hgs p hp => ?_⟩
  have hLT := P.LT_pos
  have hmt := mt_pos P
  have hε0 : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  have hmL := ExtJet.mt_LT_eq P hgs
  have hπ : Real.pi / 5 ≤ 1 := by have := Real.pi_lt_d2; linarith
  have hmLε : Scales.mt P * P.LT ≤ Scales.ε P := by
    rw [hmL]; nlinarith
  have tot := JetOK.mul hLT (q_jet P p 2) (h2 P h23 hgs 2)
  refine JetOK.congr hLT (fun X hX => ?_) (JetOK.mono hLT tot ?_)
  · have hX' : ‖X‖ < P.LT := by rw [mem_ball_zero_iff] at hX; linarith
    rw [Phid_eq P hX' p]
    have hw0 : wArr P p 0 2 = 0 := by
      fin_cases p <;> simp [wArr] at hp ⊢
    have hwb : wBase P p (Bm P X) = 0 := by
      fin_cases p <;> simp [wBase] at hp ⊢
    rw [hwb, map_zero, zero_add, hw0, sub_zero]
    have hv : wArr P p X = wArr P p X 2 • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
      fin_cases p <;> simp [wArr] at hp ⊢
    conv_rhs => rw [hv]
    rw [map_smul, smul_eq_mul]
  · have a1 : 0 ≤ C2 * Scales.mt P := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hmLε a1]

end OwnAux
end DJet
end Approx
end EinsteinSmallDiameter
