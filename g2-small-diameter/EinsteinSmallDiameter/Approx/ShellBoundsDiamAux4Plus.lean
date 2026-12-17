import EinsteinSmallDiameter.Approx.ShellBoundsDiamAux4
import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd3
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux3
import EinsteinSmallDiameter.Approx.ExtGammaMatchAux3

/-!
# `prod_coframe_band'`: proofs of the sub-lemmas of `ShellBoundsDiamAux4`

`pcb_gY_comp'` (S3): `g_Y ≍ g_TN` on `|z|² > 2 AH.R₁`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set

namespace EinsteinSmallDiameter
namespace Approx
namespace PcbPlus

open Construction Existence Nil AHEndModel AHEndAux Phi1RR2

/-- S3. -/
theorem pcb_gY_comp' (AH : AtiyahHitchinData) : ∃ c : ℝ, 1 ≤ c ∧ ∀ z : C2, 2 * AH.R₁ < sqNorm z → ∀ d : C2,
    c⁻¹ * gTN z d d ≤ ∑ a : Fin 4, ∑ b : Fin 4, pullMetric AH.endMap z a b * ucoord a d * ucoord b d ∧
    ∑ a : Fin 4, ∑ b : Fin 4, pullMetric AH.endMap z a b * ucoord a d * ucoord b d ≤ c * gTN z d d := by
  have hR := AH.two_lt_R₁
  obtain ⟨t₁, ht₁4, ht₁⟩ := exists_t1 (AH.C 0) AH.c AH.c_pos
  obtain ⟨l, hl, hlow⟩ := pullMetric_lower_compact AH (2 * AH.R₁) t₁ (by linarith)
  set C0 : ℝ := max (AH.C 0) 0 with hC0
  have hC00 : 0 ≤ C0 := le_max_right _ _
  have ht1pos : 0 < t₁ := by linarith
  refine ⟨max 2 (max (48 * t₁ / l) (1 + C0 * t₁ / 2)), (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _), fun z hz d => ?_⟩
  set c := max 2 (max (48 * t₁ / l) (1 + C0 * t₁ / 2)) with hc
  have hc2 : 2 ≤ c := le_max_left _ _
  have hc3 : 48 * t₁ / l ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hc4 : 1 + C0 * t₁ / 2 ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have hcpos : 0 < c := by linarith
  set x : Fin 4 → ℝ := fun a ↦ ucoord a d with hx
  have hz1 : AH.R₁ < sqNorm z := by linarith
  have htpos : 0 < sqNorm z := by linarith
  have hz4 : 4 ≤ sqNorm z := by linarith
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
  have hlowG := QG_lower z hz4 x
  have hE : AHEndAux.eNorm x ≤ sqNorm z / 8 * normSqP GTN z x := by
    have := mul_le_mul_of_nonneg_left hlowG (show 0 ≤ sqNorm z / 8 by positivity)
    have e : sqNorm z / 8 * (8 / sqNorm z * AHEndAux.eNorm x) = AHEndAux.eNorm x := by field_simp
    linarith
  have hGnn : 0 ≤ normSqP GTN z x := le_trans (mul_nonneg (by positivity) (AHEndAux.eNorm_nonneg x)) hlowG
  have hdP : |normSqP (pullMetric AH.endMap) z x - normSqP GTN z x| ≤
      C0 * Real.exp (-AH.c * sqNorm z) * (4 * AHEndAux.eNorm x) := hd
  have hexp1 : Real.exp (-AH.c * sqNorm z) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := AH.c_pos; nlinarith
  have hexp0 := Real.exp_pos (-AH.c * sqNorm z)
  by_cases hbig : t₁ ≤ sqNorm z
  · have hεt : C0 * Real.exp (-AH.c * sqNorm z) * sqNorm z ≤ 1 := ht₁ _ hbig
    have h1 : C0 * Real.exp (-AH.c * sqNorm z) * (4 * AHEndAux.eNorm x) ≤ normSqP GTN z x / 2 := by
      have := mul_le_mul_of_nonneg_left hE (show 0 ≤ C0 * Real.exp (-AH.c * sqNorm z) * 4 by positivity)
      have h2 : C0 * Real.exp (-AH.c * sqNorm z) * 4 * (sqNorm z / 8 * normSqP GTN z x) =
          (C0 * Real.exp (-AH.c * sqNorm z) * sqNorm z) * (normSqP GTN z x / 2) := by ring
      have h3 : (C0 * Real.exp (-AH.c * sqNorm z) * sqNorm z) * (normSqP GTN z x / 2) ≤
          1 * (normSqP GTN z x / 2) := mul_le_mul_of_nonneg_right hεt (by linarith)
      nlinarith
    have h4 := abs_le.1 (hdP.trans h1)
    constructor
    · have : c⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hc2
      nlinarith
    · nlinarith
  · push Not at hbig
    have hP := hlow z (by linarith) hbig.le x
    have hz3 : 3 ≤ sqNorm z := by linarith
    have hU := QG_upper z hz3 x
    have hGt : normSqP GTN z x ≤ 48 * t₁ * AHEndAux.eNorm x := by
      refine hU.trans ?_
      have := AHEndAux.eNorm_nonneg x
      nlinarith
    constructor
    · rw [inv_mul_le_iff₀ hcpos]
      have h1 : 48 * t₁ / l * l = 48 * t₁ := by field_simp
      have h2 : 48 * t₁ * (l * AHEndAux.eNorm x) ≤ c * l * normSqP (pullMetric AH.endMap) z x := by
        have := mul_le_mul_of_nonneg_left hP (show 0 ≤ c * l by positivity)
        have h5 : 48 * t₁ ≤ c * l := by
          have := mul_le_mul_of_nonneg_right hc3 hl.le
          linarith
        have h6 := mul_le_mul_of_nonneg_right h5 (mul_nonneg hl.le (AHEndAux.eNorm_nonneg x))
        nlinarith [mul_nonneg hl.le (AHEndAux.eNorm_nonneg x)]
      have h3 : l * normSqP GTN z x ≤ l * (48 * t₁ * AHEndAux.eNorm x) := mul_le_mul_of_nonneg_left hGt hl.le
      have h5 : 48 * t₁ ≤ c * l := by
        have := mul_le_mul_of_nonneg_right hc3 hl.le
        linarith
      nlinarith
    · have h1 : C0 * Real.exp (-AH.c * sqNorm z) * (4 * AHEndAux.eNorm x) ≤ C0 * (4 * AHEndAux.eNorm x) := by
        have := AHEndAux.eNorm_nonneg x
        nlinarith [mul_le_mul_of_nonneg_left hexp1 hC00]
      have h2 : AHEndAux.eNorm x ≤ t₁ / 8 * normSqP GTN z x := by
        refine hE.trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith) hGnn
      have h3 : C0 * (4 * AHEndAux.eNorm x) ≤ C0 * t₁ / 2 * normSqP GTN z x := by
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C0 * 4 by positivity)
        nlinarith
      have h4 := (abs_le.1 (hdP.trans (h1.trans h3))).2
      have h5 : (1 + C0 * t₁ / 2) * normSqP GTN z x ≤ c * normSqP GTN z x :=
        mul_le_mul_of_nonneg_right hc4 hGnn
      nlinarith


theorem Xt_diff : Differentiable ℝ Xt := by
  intro z
  unfold Xt
  refine (differentiableAt_piLp 2).2 (fun i => ?_)
  fin_cases i
  · simpa using (ExtGammaMatch.hd_xh 1 z)
  · simpa using (ExtGammaMatch.hd_xh 2 z).neg
  · simpa using (ExtGammaMatch.hd_xh 0 z)

theorem Xt_comp_fderiv (z d : C2) (k : Fin 3) :
    (fderiv ℝ Xt z d) k = fderiv ℝ (fun w => Xt w k) z d := by
  have h := fderiv_comp (𝕜 := ℝ) z ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).differentiableAt) (Xt_diff z)
  have h2 : (fun w => Xt w k) = (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) ∘ Xt := rfl
  rw [h2, h]
  have h3 : fderiv ℝ (⇑(EuclideanSpace.proj k : E3 →L[ℝ] ℝ)) (Xt z) = (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) :=
    ContinuousLinearMap.fderiv _
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, h3]
  rfl

theorem Xt_sum_sq (z d : C2) :
    ∑ k : Fin 3, ((fderiv ℝ Xt z d) k) ^ 2 = ∑ j : Fin 3, (dx j z d) ^ 2 := by
  simp only [Fin.sum_univ_three, Xt_comp_fderiv]
  have e0 : (fun w => Xt w 0) = fun w => xh w 1 := by funext w; simp [Xt]
  have e1 : (fun w => Xt w 1) = fun w => -xh w 2 := by funext w; simp [Xt]
  have e2 : (fun w => Xt w 2) = fun w => xh w 0 := by funext w; simp [Xt]
  rw [e0, e1, e2, fderiv_fun_neg]
  simp only [dx, neg_apply, neg_sq]
  ring

theorem Xt_norm (z : C2) : ‖Xt z‖ = sqNorm z := by
  have hs : 0 ≤ sqNorm z := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) hs]
  simp only [Fin.sum_univ_three, Xt, Real.norm_eq_abs, sq_abs]
  have := ExtGammaMatch.xh_sq z
  simp
  nlinarith

variable {Is : ℕ → ConstructionInput}

set_option maxHeartbeats 800000 in
theorem pcb_end_band' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ (C : ℝ) (N₀ : ℕ), 1 ≤ C ∧ ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (n : E3) (z : C2), 2 * Yc.ah.R₁ < sqNorm z →
      (Is N).P.gs * sqNorm z < 2 * Scales.rc (Is N).P → ∀ (a : E3) (d : C2),
      let P := (Is N).P
      let p : E3 × E3 := (n, P.gs • Xt z)
      let u : E3 × E3 := (a, P.gs • fderiv ℝ Xt z d)
      let Q₁ := ∑ c : Fin 6, (Curv.eLin P (chartF P Fm p.1 p.2) c (fderiv ℝ (Construction.PrequantumCert.npd6C P Fm) p u)) ^ 2 +
        (P.gs * theta z d + (Is N).N.A Fm p u) ^ 2
      let Q₂ := ‖dpaLam P n a‖ ^ 2 + P.gs ^ 2 *
        ∑ a' : Fin 4, ∑ b : Fin 4, pullMetric (Yc.ah).endMap z a' b * ucoord a' d * ucoord b d
      C⁻¹ * Q₁ ≤ Q₂ ∧ Q₂ ≤ C * Q₁ := by
  obtain ⟨Cg, N₁, hCg, hg⟩ := Gauge8.gauge8_bound_weak hI hF
  obtain ⟨cY, hcY1, hcY⟩ := pcb_gY_comp' Yc.ah
  set B : ℝ := 4 * Cg ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  set K : ℝ := max (13 + 6 * B) (12 + 24 * B) with hK
  have hK1 : 13 + 6 * B ≤ K := le_max_left _ _
  have hK2 : 12 + 24 * B ≤ K := le_max_right _ _
  have hK0 : 1 ≤ K := by linarith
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
  have ht4 : 4 < sqNorm z := by linarith
  have htpos : 0 < sqNorm z := by linarith
  have hV1 : 1 / 2 ≤ Vfun z := by
    unfold Vfun
    have : 2 / sqNorm z ≤ 1 / 2 := by rw [div_le_div_iff₀ htpos (by norm_num)]; linarith
    linarith
  have hV2 : Vfun z ≤ 1 := by
    unfold Vfun; have : 0 ≤ 2 / sqNorm z := by positivity
    linarith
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
  have halg := ShellBoundsDiamAux3.pcb_algebra a1 a2 a3 (v 0) (v 1) (v 2) (P.gs * theta z d)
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
  obtain ⟨hl, hu⟩ := hcY z hz d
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
  have hQ2l : cY⁻¹ * Q₂' ≤ Q₂ := by
    have h1 : cY⁻¹ * (P.gs ^ 2 * gTN z d d) ≤ P.gs ^ 2 * Pz := by
      have := mul_le_mul_of_nonneg_left hl hgsq.le
      linarith
    have h2 : cY⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcY1
    rw [hQ2, hQ2']
    have h3 : cY⁻¹ * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) ≤ a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by nlinarith
    have h4 : cY⁻¹ * Q₂' = cY⁻¹ * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + cY⁻¹ * (P.gs ^ 2 * gTN z d d) := by
      rw [hQ2']; linear_combination (-cY⁻¹) * hgT
    rw [hQ2'] at h4
    linarith
  obtain ⟨h1, h2⟩ := halg
  rw [← hQ1] at h1 h2
  have hQ2'0 : 0 ≤ Q₂' := by
    rw [hQ2']
    have : 0 ≤ Vfun z * ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) := by positivity
    have : 0 ≤ (P.gs * theta z d) ^ 2 / Vfun z := by positivity
    linarith
  have hQ10 : 0 ≤ Q₁ := by rw [hQ1]; positivity
  constructor
  · -- (cY K)⁻¹ Q₁ ≤ Q₂
    have hKc : 0 < cY * K := by positivity
    rw [inv_mul_le_iff₀ hKc]
    calc Q₁ ≤ (13 + 6 * B) * Q₂' := h1
      _ ≤ K * Q₂' := mul_le_mul_of_nonneg_right hK1 hQ2'0
      _ ≤ K * (cY * Q₂) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [inv_mul_le_iff₀ hcYpos] at hQ2l; exact hQ2l
      _ = cY * K * Q₂ := by ring
  · calc Q₂ ≤ cY * Q₂' := hQ2u
      _ ≤ cY * ((12 + 24 * B) * Q₁) := mul_le_mul_of_nonneg_left h2 hcYpos.le
      _ ≤ cY * (K * Q₁) := by
          apply mul_le_mul_of_nonneg_left _ hcYpos.le
          exact mul_le_mul_of_nonneg_right hK2 hQ10
      _ = cY * K * Q₁ := by ring

end PcbPlus
end Approx
end EinsteinSmallDiameter
