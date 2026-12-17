import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN3h
import EinsteinSmallDiameter.Approx.ShellBoundsDiamAux4Plus
import EinsteinSmallDiameter.Approx.AtlasEndRawAux4
import EinsteinSmallDiameter.Approx.ShellBoundsDiamAux4Plus2
import EinsteinSmallDiameter.Approx.ShellBoundsDiamAux3

/-!
# Near-plane coframe, file k: band comparison `Q₂ ≤ C Q₁` down to `|z|² ≥ (35/32) R₁` (copies of `pcb_gY_comp'`, `pcb_end_band'`)

* `n3_QG_lowerG`: `g_TN ≥ (4/(3t)) |·|²` for `t ≥ 35/16`;
* `n3_gY_upper`: `g_Y ≤ c g_TN` on `|z|² ≥ (35/32) R₁` (the `Pz ≤ c g_TN` half of `pcb_gY_comp'`);
* `n3_algebra`: the `Q₂ ≤ K Q₁` half of `pcb_algebra` for `V ≥ 1/12`;
* `n3_end_band`: the `Q₂ ≤ C Q₁` half of `pcb_end_band'`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear
namespace N3

open Construction Existence Nil AHEndModel AHEndAux Phi1RR2 PcbPlus

theorem n3_QG_lowerG (z : C2) (hz : 35 / 16 ≤ sqNorm z) (x : Fin 4 → ℝ) :
    4 / (3 * sqNorm z) * AHEndAux.eNorm x ≤ normSqP GTN z x := by
  have ht : 0 < sqNorm z := by linarith
  rw [QG_eq z ht, parseval z ht x]
  have hVb := Phi1RR2.Vfun_boundsG z hz
  have hsf : ∀ k, 1 / 12 ≤ sfun k z := by
    intro k
    unfold sfun
    split_ifs
    · have : 1 ≤ (Vfun z)⁻¹ := one_le_inv_iff₀.2 ⟨by linarith [hVb.1], hVb.2⟩
      linarith
    · exact hVb.1
  have hwP : ∀ k, wP z k ≤ sqNorm z / 16 := by
    intro k
    unfold wP
    split_ifs
    · exact le_refl _
    · rw [inv_le_comm₀ (by positivity) (by positivity)]
      rw [inv_div, div_le_iff₀ (by positivity)]
      nlinarith
  have h1 : ∑ k, wP z k * (∑ a, jacTm z k a * x a) ^ 2 ≤ ∑ k, (sqNorm z / 16) * (∑ a, jacTm z k a * x a) ^ 2 :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hwP k) (sq_nonneg _)
  have h2 : ∑ k, (1 / 12 : ℝ) * (∑ a, jacTm z k a * x a) ^ 2 ≤ ∑ k, sfun k z * (∑ a, jacTm z k a * x a) ^ 2 :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hsf k) (sq_nonneg _)
  have h3 : 4 / (3 * sqNorm z) * ∑ k, (sqNorm z / 16) * (∑ a, jacTm z k a * x a) ^ 2 =
      ∑ k, (1 / 12 : ℝ) * (∑ a, jacTm z k a * x a) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
    ring
  calc 4 / (3 * sqNorm z) * ∑ k, wP z k * (∑ a, jacTm z k a * x a) ^ 2
      ≤ 4 / (3 * sqNorm z) * ∑ k, (sqNorm z / 16) * (∑ a, jacTm z k a * x a) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := h3
    _ ≤ _ := h2

set_option maxHeartbeats 800000 in
theorem n3_gY_upper (AH : AtiyahHitchinData) : ∃ c : ℝ, 1 ≤ c ∧ ∀ z : C2, 35 * AH.R₁ / 32 ≤ sqNorm z → ∀ d : C2,
    ∑ a : Fin 4, ∑ b : Fin 4, pullMetric AH.endMap z a b * ucoord a d * ucoord b d ≤ c * gTN z d d := by
  have hR := AH.two_lt_R₁
  obtain ⟨t₁, ht₁4, ht₁⟩ := exists_t1G (AH.C 0) AH.c AH.c_pos
  set C0 : ℝ := max (AH.C 0) 0 with hC0
  have hC00 : 0 ≤ C0 := le_max_right _ _
  have ht1pos : 0 < t₁ := by linarith
  set M : ℝ := max 1 (C0 * t₁) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : C0 * t₁ ≤ M := le_max_right _ _
  refine ⟨1 + 3 * M, by linarith, fun z hz d => ?_⟩
  have hz1 : AH.R₁ < sqNorm z := by linarith
  have hz3 : 35 / 16 ≤ sqNorm z := by linarith
  have htpos : 0 < sqNorm z := by linarith
  set x : Fin 4 → ℝ := fun a ↦ ucoord a d with hx
  have hgTN : gTN z d d = normSqP GTN z x := by
    rw [gtn_quad_eq z htpos d]
    unfold gTN; simp only [sq, Fin.sum_univ_three]; ring
  have hPd : ∑ a : Fin 4, ∑ b : Fin 4, pullMetric AH.endMap z a b * ucoord a d * ucoord b d =
      normSqP (pullMetric AH.endMap) z x := rfl
  rw [hgTN, hPd]
  have hclose := AH.metric_close 0 z hz1
  rw [norm_iteratedFDeriv_zero] at hclose
  have hent : ∀ a b, |pullMetric AH.endMap z a b - GTN z a b| ≤ C0 * Real.exp (-AH.c * sqNorm z) := by
    intro a b
    have := (norm_le_pi_norm ((pullMetric AH.endMap z - fun a b ↦ gTN z (basis a) (basis b)) a) b).trans
      (norm_le_pi_norm (pullMetric AH.endMap z - fun a b ↦ gTN z (basis a) (basis b)) a)
    have h2 : |pullMetric AH.endMap z a b - GTN z a b| ≤
        ‖pullMetric AH.endMap z - fun a b ↦ gTN z (basis a) (basis b)‖ := by
      simpa [GTN] using this
    refine h2.trans (hclose.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hd := QF_diff_le (pullMetric AH.endMap z) (GTN z) _ hent x
  have hlowG := n3_QG_lowerG z hz3 x
  have hE : AHEndAux.eNorm x ≤ 3 * sqNorm z / 4 * normSqP GTN z x := by
    have := mul_le_mul_of_nonneg_left hlowG (show 0 ≤ 3 * sqNorm z / 4 by positivity)
    have e : 3 * sqNorm z / 4 * (4 / (3 * sqNorm z) * AHEndAux.eNorm x) = AHEndAux.eNorm x := by field_simp
    linarith
  have hGnn : 0 ≤ normSqP GTN z x := le_trans (mul_nonneg (by positivity) (AHEndAux.eNorm_nonneg x)) hlowG
  have hdP : |normSqP (pullMetric AH.endMap) z x - normSqP GTN z x| ≤
      C0 * Real.exp (-AH.c * sqNorm z) * (4 * AHEndAux.eNorm x) := hd
  have hexp1 : Real.exp (-AH.c * sqNorm z) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := AH.c_pos; nlinarith
  have hexp0 := Real.exp_pos (-AH.c * sqNorm z)
  -- `C0 e^{-ct} t ≤ M`
  have hεM : C0 * Real.exp (-AH.c * sqNorm z) * sqNorm z ≤ M := by
    by_cases hbig : t₁ ≤ sqNorm z
    · exact (ht₁ _ hbig).trans hM1
    · push Not at hbig
      calc C0 * Real.exp (-AH.c * sqNorm z) * sqNorm z ≤ C0 * 1 * t₁ := by
            gcongr
        _ ≤ M := by linarith
  have h1 : C0 * Real.exp (-AH.c * sqNorm z) * (4 * AHEndAux.eNorm x) ≤ 3 * M * normSqP GTN z x := by
    have := mul_le_mul_of_nonneg_left hE (show 0 ≤ C0 * Real.exp (-AH.c * sqNorm z) * 4 by positivity)
    have h2 : C0 * Real.exp (-AH.c * sqNorm z) * 4 * (3 * sqNorm z / 4 * normSqP GTN z x) =
        (C0 * Real.exp (-AH.c * sqNorm z) * sqNorm z) * (3 * normSqP GTN z x) := by ring
    have h3 : (C0 * Real.exp (-AH.c * sqNorm z) * sqNorm z) * (3 * normSqP GTN z x) ≤
        M * (3 * normSqP GTN z x) := mul_le_mul_of_nonneg_right hεM (by linarith)
    nlinarith
  have h4 := (abs_le.1 (hdP.trans h1)).2
  nlinarith

open ShellBoundsDiamAux3 in
/-- the `Q₂ ≤ K Q₁` half of `pcb_algebra`, for `V ∈ [1/12, 1]` (constant `48 + 144 B`). -/
theorem n3_algebra (a1 a2 a3 d4 d5 d6 s c1 c2 c3 b1 b2 b3 V α B : ℝ)
    (hc1 : |c1| ≤ 1/8) (hc2 : |c2| ≤ 1/8) (hc3 : |c3| ≤ 1/8)
    (hb1 : |b1| ≤ 1/8) (hb2 : |b2| ≤ 1/8) (hb3 : |b3| ≤ 1/8)
    (hV1 : 1/12 ≤ V) (hV2 : V ≤ 1) (hB : 0 ≤ B)
    (hα : α ^ 2 ≤ B * (a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2)) :
    (a1^2 + a2^2 + a3^2 + V * (d4^2 + d5^2 + d6^2) + s^2 / V) ≤
      (48 + 144 * B) * ((a1 - c1 * d5)^2 + a2^2 + a3^2 + d4^2 + d5^2 + (d6 + c2 * a2 + c3 * a3)^2 +
        (s + b1 * a1 + b2 * a2 + b3 * a3 + α)^2) := by
  have hV0 : 0 < V := by linarith
  have c1s := pcb_cs c1 hc1
  have c2s := pcb_cs c2 hc2
  have c3s := pcb_cs c3 hc3
  have b1s := pcb_cs b1 hb1
  have b2s := pcb_cs b2 hb2
  have b3s := pcb_cs b3 hb3
  have p1 : 0 ≤ a1^2 := sq_nonneg _
  have p2 : 0 ≤ a2^2 := sq_nonneg _
  have p3 : 0 ≤ a3^2 := sq_nonneg _
  have p4 : 0 ≤ d4^2 := sq_nonneg _
  have p5 : 0 ≤ d5^2 := sq_nonneg _
  have p6 : 0 ≤ d6^2 := sq_nonneg _
  have e1 : c1^2 * d5^2 ≤ 1/64 * d5^2 := mul_le_mul_of_nonneg_right c1s p5
  have e2 : c2^2 * a2^2 ≤ 1/64 * a2^2 := mul_le_mul_of_nonneg_right c2s p2
  have e3 : c3^2 * a3^2 ≤ 1/64 * a3^2 := mul_le_mul_of_nonneg_right c3s p3
  have f1 : b1^2 * a1^2 ≤ 1/64 * a1^2 := mul_le_mul_of_nonneg_right b1s p1
  have f2 : b2^2 * a2^2 ≤ 1/64 * a2^2 := mul_le_mul_of_nonneg_right b2s p2
  have f3 : b3^2 * a3^2 ≤ 1/64 * a3^2 := mul_le_mul_of_nonneg_right b3s p3
  have q1 := pcb_sq2 a1 (-(c1 * d5))
  have q1' := pcb_sq2 (a1 - c1 * d5) (c1 * d5)
  have q2 := pcb_sq3 d6 (c2 * a2) (c3 * a3)
  have q2' := pcb_sq3 (d6 + c2 * a2 + c3 * a3) (-(c2 * a2)) (-(c3 * a3))
  have q3 := pcb_sq3 (b1 * a1) (b2 * a2) (b3 * a3)
  have hSe_le : (a1 - c1 * d5)^2 + a2^2 + a3^2 + d4^2 + d5^2 + (d6 + c2 * a2 + c3 * a3)^2 ≤
      4 * (a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2) := by
    have : (a1 - c1 * d5)^2 ≤ 2 * a1^2 + 2 * (c1^2 * d5^2) := by
      have := pcb_sq2 a1 (-(c1 * d5)); linarith
    have h2 : (d6 + c2 * a2 + c3 * a3)^2 ≤ 3 * d6^2 + 3 * (c2^2 * a2^2) + 3 * (c3^2 * a3^2) := by
      have := pcb_sq3 d6 (c2 * a2) (c3 * a3); linarith
    linarith
  have hS_le : a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2 ≤
      4 * ((a1 - c1 * d5)^2 + a2^2 + a3^2 + d4^2 + d5^2 + (d6 + c2 * a2 + c3 * a3)^2) := by
    have h1 : a1^2 ≤ 2 * (a1 - c1 * d5)^2 + 2 * (c1^2 * d5^2) := by
      have := pcb_sq2 (a1 - c1 * d5) (c1 * d5); linarith
    have h2 : d6^2 ≤ 3 * (d6 + c2 * a2 + c3 * a3)^2 + 3 * (c2^2 * a2^2) + 3 * (c3^2 * a3^2) := by
      have := pcb_sq3 (d6 + c2 * a2 + c3 * a3) (-(c2 * a2)) (-(c3 * a3)); linarith
    linarith
  have hba : (b1 * a1 + b2 * a2 + b3 * a3)^2 ≤ (a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2) / 21 := by
    linarith
  have hth_le : (s + b1 * a1 + b2 * a2 + b3 * a3 + α)^2 ≤ 3 * s^2 +
      (a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2) / 7 + 3 * (B * (a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2)) := by
    have := pcb_sq3 s (b1 * a1 + b2 * a2 + b3 * a3) α
    have e : s + b1 * a1 + b2 * a2 + b3 * a3 + α = s + (b1 * a1 + b2 * a2 + b3 * a3) + α := by ring
    rw [e]; linarith
  have hs_le : s^2 ≤ 3 * (s + b1 * a1 + b2 * a2 + b3 * a3 + α)^2 +
      (a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2) / 7 + 3 * (B * (a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2)) := by
    have := pcb_sq3 (s + b1 * a1 + b2 * a2 + b3 * a3 + α) (-(b1 * a1 + b2 * a2 + b3 * a3)) (-α)
    have e : s = (s + b1 * a1 + b2 * a2 + b3 * a3 + α) + (-(b1 * a1 + b2 * a2 + b3 * a3)) + (-α) := by ring
    rw [e]; linarith
  have hQ2c : a1^2 + a2^2 + a3^2 + V * (d4^2 + d5^2 + d6^2) + s^2 / V ≤
      (a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2) + 12 * s^2 := by
    have : s^2 / V ≤ 12 * s^2 := by
      rw [div_le_iff₀ hV0]; linarith [mul_le_mul_of_nonneg_left hV1 (sq_nonneg s)]
    linarith [mul_le_mul_of_nonneg_right hV2 (by positivity : 0 ≤ d4^2 + d5^2 + d6^2)]
  have hSd : 0 ≤ a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2 := by positivity
  have hth0 := sq_nonneg (s + b1 * a1 + b2 * a2 + b3 * a3 + α)
  have hBb := mul_le_mul_of_nonneg_left hS_le hB
  have hBS : 0 ≤ B * (a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2) := mul_nonneg hB hSd
  have hBe : 0 ≤ B * ((a1 - c1 * d5)^2 + a2^2 + a3^2 + d4^2 + d5^2 + (d6 + c2 * a2 + c3 * a3)^2) :=
    mul_nonneg hB (by positivity)
  have hBt : 0 ≤ B * (s + b1 * a1 + b2 * a2 + b3 * a3 + α)^2 := mul_nonneg hB hth0
  generalize a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2 = S at *
  generalize (a1 - c1 * d5)^2 + a2^2 + a3^2 + d4^2 + d5^2 + (d6 + c2 * a2 + c3 * a3)^2 = Se at *
  generalize (s + b1 * a1 + b2 * a2 + b3 * a3 + α)^2 = th at *
  generalize a1^2 + a2^2 + a3^2 + V * (d4^2 + d5^2 + d6^2) + s^2 / V = Q2 at *
  generalize s^2 / V = sV at *
  generalize s^2 = s2 at *
  have hSe0 : 0 ≤ Se := by linarith
  nlinarith

variable {Is : ℕ → ConstructionInput}

set_option maxHeartbeats 800000 in
theorem n3_end_band (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ (C : ℝ) (N₀ : ℕ), 1 ≤ C ∧ ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (n : E3) (z : C2), 35 * Yc.ah.R₁ / 32 ≤ sqNorm z →
      (Is N).P.gs * sqNorm z < 2 * Scales.rc (Is N).P → ∀ (a : E3) (d : C2),
      let P := (Is N).P
      let p : E3 × E3 := (n, P.gs • Xt z)
      let u : E3 × E3 := (a, P.gs • fderiv ℝ Xt z d)
      let Q₁ := ∑ c : Fin 6, (Curv.eLin P (chartF P Fm p.1 p.2) c (fderiv ℝ (Construction.PrequantumCert.npd6C P Fm) p u)) ^ 2 +
        (P.gs * theta z d + (Is N).N.A Fm p u) ^ 2
      let Q₂ := ‖dpaLam P n a‖ ^ 2 + P.gs ^ 2 *
        ∑ a' : Fin 4, ∑ b : Fin 4, pullMetric (Yc.ah).endMap z a' b * ucoord a' d * ucoord b d
      Q₂ ≤ C * Q₁ := by
  obtain ⟨Cg, N₁, hCg, hg⟩ := Gauge8.gauge8_bound_weak hI hF
  obtain ⟨cY, hcY1, hcY⟩ := n3_gY_upper Yc.ah
  set B : ℝ := 4 * Cg ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  set K : ℝ := 48 + 144 * B with hK
  have hK0 : 1 ≤ K := by rw [hK]; linarith
  refine ⟨cY * K, N₁, by nlinarith, fun N hN Fm n z hz hgz a d => ?_⟩
  intro P p u Q₁ Q₂
  have hgs : 0 < P.gs := P.gs_pos
  have hLT : 0 < P.LT := P.LT_pos
  set X : E3 := P.gs • Xt z with hXdef
  have hsq : 0 ≤ sqNorm z := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hXn : ‖X‖ = P.gs * sqNorm z := by
    rw [hXdef, norm_smul, Xt_norm, Real.norm_eq_abs, abs_of_pos hgs]
  have hrc : 2 * Scales.rc P = P.LT / 4 := by unfold Scales.rc; ring
  have hXlt : ‖X‖ < P.LT / 4 := by rw [hXn]; rw [hrc] at hgz; exact hgz
  have hXlt2 : ‖X‖ < 2 * Scales.rc P := by rw [hrc]; exact hXlt
  set v : E3 := P.gs • fderiv ℝ Xt z d with hv
  have hR := Yc.ah.two_lt_R₁
  have hz35 : 35 / 16 ≤ sqNorm z := by linarith
  have htpos : 0 < sqNorm z := by linarith
  obtain ⟨hV1, hV2⟩ := Phi1RR2.Vfun_boundsG z hz35
  have hV0 : 0 < Vfun z := by linarith
  -- the reals
  set a1 : ℝ := P.LT * (a 0 - n 1 * a 2) with ha1
  set a2 : ℝ := P.L2 * a 1 with ha2
  set a3 : ℝ := P.L3 * a 2 with ha3
  set mt : ℝ := Scales.mt P with hmt
  have hcb : ∀ i : Fin 3, |2 * mt * X i| ≤ 1 / 8 := by
    intro i
    have h1 : |X i| ≤ ‖X‖ := by
      have := PiLp.norm_apply_le X i
      simpa using this
    have h2 := BulkTorsion.two_mt_norm_le P X hXlt
    have hm0 : 0 < mt := BulkTorsion.mt_pos P
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * mt)]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 * mt)
    linarith
  have hvsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  have hΛ : ‖dpaLam P n a‖ ^ 2 = a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, dpaLam_apply, ha1, ha2, ha3]
  -- gauge
  have hA := hg N hN Fm n X a v hXlt2
  have hAb : ((Is N).N.A Fm p u) ^ 2 ≤ B * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) := by
    have h1 : |(Is N).N.A Fm p u| ≤ Cg * (|a1| + |a2| + |a3| + ‖v‖) := hA
    have h2 : ((Is N).N.A Fm p u) ^ 2 ≤ (Cg * (|a1| + |a2| + |a3| + ‖v‖)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine h2.trans ?_
    have h3 : (|a1| + |a2| + |a3| + ‖v‖) ^ 2 ≤ 4 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + ‖v‖ ^ 2) := by
      nlinarith [sq_nonneg (|a1| - |a2|), sq_nonneg (|a1| - |a3|), sq_nonneg (|a1| - ‖v‖), sq_nonneg (|a2| - |a3|),
        sq_nonneg (|a2| - ‖v‖), sq_nonneg (|a3| - ‖v‖), sq_abs a1, sq_abs a2, sq_abs a3]
    rw [mul_pow]
    calc Cg ^ 2 * (|a1| + |a2| + |a3| + ‖v‖) ^ 2 ≤ Cg ^ 2 * (4 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + ‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = B * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) := by rw [hvsq, hB]; ring
  have halg := n3_algebra a1 a2 a3 (v 0) (v 1) (v 2) (P.gs * theta z d)
    (2 * mt * X 0) (2 * mt * X 1) (2 * mt * X 0) 0 0 0 (Vfun z) ((Is N).N.A Fm p u) B
    (hcb 0) (hcb 1) (hcb 0) (by simp) (by simp) (by simp) hV1 hV2 hB0 hAb
  -- Q₁
  have hQ1 : Q₁ = ((a1 - 2 * mt * X 0 * v 1) ^ 2 + a2 ^ 2 + a3 ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 +
      (v 2 + 2 * mt * X 1 * a2 + 2 * mt * X 0 * a3) ^ 2 +
      (P.gs * theta z d + 0 * a1 + 0 * a2 + 0 * a3 + (Is N).N.A Fm p u) ^ 2) := by
    show ∑ c : Fin 6, _ + _ = _
    rw [BulkTorsion.pcb_chart_sumsq P Fm p u]
    simp only [p, u]
    ring
  -- Q₂
  have hgT : P.gs ^ 2 * gTN z d d = Vfun z * ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) + (P.gs * theta z d) ^ 2 / Vfun z := by
    have h1 : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = P.gs ^ 2 * ∑ j : Fin 3, (dx j z d) ^ 2 := by
      rw [← Xt_sum_sq, Fin.sum_univ_three]
      simp only [hv, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    unfold gTN
    simp only [Fin.sum_univ_three]
    field_simp
  have hu := hcY z hz d
  set Pz := ∑ a' : Fin 4, ∑ b : Fin 4, pullMetric (Yc.ah).endMap z a' b * ucoord a' d * ucoord b d with hPz
  have hQ2 : Q₂ = (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + P.gs ^ 2 * Pz := by
    show ‖dpaLam P n a‖ ^ 2 + P.gs ^ 2 * Pz = _
    rw [hΛ]
  set Q₂' : ℝ := a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + Vfun z * ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) + (P.gs * theta z d) ^ 2 / Vfun z with hQ2'
  have hΛnn : 0 ≤ a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by positivity
  have hgsq : 0 < P.gs ^ 2 := by positivity
  have hcYpos : 0 < cY := by linarith
  have hQ2u : Q₂ ≤ cY * Q₂' := by
    have h1 : P.gs ^ 2 * Pz ≤ cY * (P.gs ^ 2 * gTN z d d) := by
      have := mul_le_mul_of_nonneg_left hu hgsq.le
      linarith
    have h4 : cY * Q₂' = cY * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + cY * (P.gs ^ 2 * gTN z d d) := by
      rw [hQ2']; linear_combination (-cY) * hgT
    have h5 := mul_le_mul_of_nonneg_right hcY1 hΛnn
    rw [hQ2]
    linarith
  have h2 := halg
  rw [← hQ1] at h2
  have hQ2'0 : 0 ≤ Q₂' := by
    rw [hQ2']
    have : 0 ≤ Vfun z * ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) := by positivity
    have : 0 ≤ (P.gs * theta z d) ^ 2 / Vfun z := by positivity
    linarith
  have hQ10 : 0 ≤ Q₁ := by rw [hQ1]; positivity
  calc Q₂ ≤ cY * Q₂' := hQ2u
    _ ≤ cY * (K * Q₁) := mul_le_mul_of_nonneg_left h2 hcYpos.le
    _ = cY * K * Q₁ := by ring


end N3
end ArrNear
end Approx
end EinsteinSmallDiameter
