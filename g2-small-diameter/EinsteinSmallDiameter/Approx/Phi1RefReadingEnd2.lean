import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvModel
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxSmooth
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxKill
import EinsteinSmallDiameter.Approx.PointRefChartsBase

/-!
# Phi1RefReadingEnd2: the metric of the end in the coordinates `z`
* `endMap_norm_sq`: `‖d endMap e‖² = ∑_{ab} P_{ab} e_a e_b`;
* `gtn_quad_eq`: `g_TN(e,e) = V ∑ dx_j(e)² + V⁻¹ θ(e)²`;
* `QG_upper`: `g_TN(e,e) ≤ 48 t |e|²` (`t ≥ 3`);
* `metric_ge_half`: `P(e,e) ≥ ½ g_TN(e,e)` for `t ≥ T₁` (exponential closeness);
* `pullMetric_lower_compact`: a uniform lower bound of `P` on a compact shell of the end.
-/

open scoped ContDiff Manifold ComplexConjugate
open Bundle Filter Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction AHEndModel AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem clm_expand' {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : C2 →L[ℝ] F') (v : C2) :
    L v = ∑ b : Fin 4, ucoord b v • L (basis b) := by
  conv_lhs => rw [vec_expand v]
  simp only [map_sum, map_smul]

theorem endMap_norm_sq (AH : AtiyahHitchinData) (z e : C2) :
    ‖mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z e‖ ^ 2 = normSqP (pullMetric AH.endMap) z (fun a ↦ ucoord a e) := by
  set M := fun b : Fin 4 ↦ mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis b) with hM
  have h1 : mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z e = ∑ b : Fin 4, ucoord b e • M b :=
    clm_expand' (F' := TangentSpace 𝓘₄ (AH.endMap z)) (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z) e
  rw [← real_inner_self_eq_norm_sq, h1]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, normSqP, pullMetric, hM]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [real_inner_comm (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis a))
    (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (basis b))]
  ring

theorem theta_expand (z v : C2) : theta z v = ∑ a : Fin 4, ucoord a v * theta z (basis a) := by
  simp only [theta, Fin.sum_univ_four, ucoord, basis]
  simp
  ring

theorem dx_expand (k : Fin 3) (z v : C2) : dx k z v = ∑ a : Fin 4, ucoord a v * dx k z (basis a) := by
  conv_lhs => rw [vec_expand v]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem gtn_quad_eq (z : C2) (hz : 0 < sqNorm z) (e : C2) :
    normSqP GTN z (fun a ↦ ucoord a e) =
      Vfun z * ((dx 0 z e) ^ 2 + (dx 1 z e) ^ 2 + (dx 2 z e) ^ 2) + (Vfun z)⁻¹ * (theta z e) ^ 2 := by
  rw [QG_eq z hz]
  have r0 : ∑ a, jacTm z 0 a * ucoord a e = dx 0 z e := by
    rw [dx_expand 0 z e]; exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm]; rfl
  have r1 : ∑ a, jacTm z 1 a * ucoord a e = dx 1 z e := by
    rw [dx_expand 1 z e]; exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm]; rfl
  have r2 : ∑ a, jacTm z 2 a * ucoord a e = dx 2 z e := by
    rw [dx_expand 2 z e]; exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm]; rfl
  have r3 : ∑ a, jacTm z 3 a * ucoord a e = theta z e := by
    rw [theta_expand z e]; exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm]; rfl
  rw [Fin.sum_univ_four, r0, r1, r2, r3]
  simp [sfun]
  ring

theorem sfun_le_three (z : C2) (hz : 3 ≤ sqNorm z) (k : Fin 4) : sfun k z ≤ 3 := by
  have ht : 0 < sqNorm z := by linarith
  have hV2 : (1 : ℝ) / 3 ≤ Vfun z := by
    unfold Vfun
    have : 2 / sqNorm z ≤ 2 / 3 := by
      rw [div_le_div_iff₀ ht (by norm_num)]; linarith
    linarith
  have hV1 : Vfun z ≤ 1 := by
    unfold Vfun; have : 0 ≤ 2 / sqNorm z := by positivity
    linarith
  unfold sfun
  split_ifs
  · rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  · linarith

theorem QG_upper (z : C2) (hz : 3 ≤ sqNorm z) (x : Fin 4 → ℝ) :
    normSqP GTN z x ≤ 48 * sqNorm z * AHEndAux.eNorm x := by
  have ht : 0 < sqNorm z := by linarith
  rw [QG_eq z ht]
  have hp := parseval z ht x
  set r := fun k : Fin 4 ↦ (∑ a, jacTm z k a * x a) with hr
  have hwP : ∀ k, 0 < wP z k := fun k ↦ by unfold wP; split_ifs <;> positivity
  have hterm : ∀ k, wP z k * r k ^ 2 ≤ AHEndAux.eNorm x := fun k ↦ by
    rw [hp]
    exact Finset.single_le_sum (f := fun k ↦ wP z k * r k ^ 2) (fun j _ ↦ mul_nonneg (hwP j).le (sq_nonneg _))
      (Finset.mem_univ k)
  have hb : ∀ k, r k ^ 2 ≤ 4 * sqNorm z * AHEndAux.eNorm x := fun k ↦ by
    have h1 := hterm k
    have hw : 1 / (4 * sqNorm z) ≤ wP z k := by
      unfold wP
      split_ifs
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      · rw [one_div]
    have h2 : 1 / (4 * sqNorm z) * r k ^ 2 ≤ AHEndAux.eNorm x :=
      (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans h1
    have h3 : r k ^ 2 ≤ 4 * sqNorm z * AHEndAux.eNorm x := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)] at h2
      linarith
    exact h3
  calc ∑ k, sfun k z * (∑ a, jacTm z k a * x a) ^ 2 = ∑ k, sfun k z * r k ^ 2 := rfl
    _ ≤ ∑ k : Fin 4, 3 * (4 * sqNorm z * AHEndAux.eNorm x) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact mul_le_mul (sfun_le_three z hz k) (hb k) (sq_nonneg _) (by norm_num)
    _ = 48 * sqNorm z * AHEndAux.eNorm x := by simp; ring

/-- `P(e,e) ≥ ½ g_TN(e,e)` as soon as the entries of `P − g_TN` are `≤ ε` with `ε t ≤ 1`. -/
theorem metric_ge_half (G P : Fin 4 → Fin 4 → ℝ) (t : ℝ) (ht : 4 ≤ t)
    (hGlow : ∀ x, 8 / t * AHEndAux.eNorm x ≤ QF G x) (ε : ℝ) (hε : ∀ a b, |P a b - G a b| ≤ ε) (hεt : ε * t ≤ 1)
    (v : Fin 4 → ℝ) : QF G v / 2 ≤ QF P v := by
  have tpos : 0 < t := by linarith
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 0)
  have hE : AHEndAux.eNorm v ≤ t / 8 * QF G v := by
    have := mul_le_mul_of_nonneg_left (hGlow v) (show 0 ≤ t / 8 by positivity)
    have e : t / 8 * (8 / t * AHEndAux.eNorm v) = AHEndAux.eNorm v := by field_simp
    linarith
  have hd := QF_diff_le P G ε hε v
  have hQ : 0 ≤ QF G v := le_trans (mul_nonneg (by positivity) (eNorm_nonneg v)) (hGlow v)
  have h1 : ε * (4 * AHEndAux.eNorm v) ≤ QF G v / 2 := by
    have := mul_le_mul_of_nonneg_left hE (show 0 ≤ ε * 4 by positivity)
    have h2 : ε * 4 * (t / 8 * QF G v) = (ε * t) * (QF G v / 2) := by ring
    have h3 : (ε * t) * (QF G v / 2) ≤ 1 * (QF G v / 2) :=
      mul_le_mul_of_nonneg_right hεt (by linarith)
    nlinarith
  have h4 := abs_le.1 (hd.trans h1)
  linarith [h4.1]

/-- the quadratic form of the pulled-back metric is the squared norm of the pushed-forward vector. -/
theorem quad_pos (AH : AtiyahHitchinData) {z : C2} (hz : AH.R₁ < sqNorm z) (x : Fin 4 → ℝ) (hx : x ≠ 0) :
    0 < normSqP (pullMetric AH.endMap) z x := by
  set e : C2 := ∑ b : Fin 4, x b • basis b with he
  have hxe : (fun a ↦ ucoord a e) = x := by
    funext a
    rw [← ucoordCLM_apply]
    simp [he, map_sum, map_smul, ucoordCLM_basis]
  rw [← hxe, ← endMap_norm_sq AH z e]
  have hne : e ≠ 0 := by
    intro h0
    apply hx
    rw [← hxe]; funext a; fin_cases a <;> simp [h0, ucoord]
  have hinj := endMap_injDeriv AH hz
  have hne2 : mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z e ≠ 0 := fun h0 ↦
    hne (hinj (h0.trans (map_zero _).symm))
  positivity

/-- A uniform lower bound of `P` on a compact shell of the end. -/
theorem pullMetric_lower_compact (AH : AtiyahHitchinData) (Ta Tb : ℝ) (hTa : AH.R₁ < Ta) :
    ∃ l : ℝ, 0 < l ∧ ∀ z : C2, Ta ≤ sqNorm z → sqNorm z ≤ Tb → ∀ x : Fin 4 → ℝ,
      l * AHEndAux.eNorm x ≤ normSqP (pullMetric AH.endMap) z x := by
  classical
  set K : Set (C2 × (Fin 4 → ℝ)) := {q | Ta ≤ sqNorm q.1 ∧ sqNorm q.1 ≤ Tb ∧ AHEndAux.eNorm q.2 = 1} with hK
  by_cases hne : ∃ z : C2, Ta ≤ sqNorm z ∧ sqNorm z ≤ Tb
  swap
  · exact ⟨1, one_pos, fun z h1 h2 _ ↦ absurd ⟨z, h1, h2⟩ hne⟩
  obtain ⟨z0, hz01, hz02⟩ := hne
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have c1 : Continuous (fun q : C2 × (Fin 4 → ℝ) ↦ sqNorm q.1) := sqNorm_cont.comp continuous_fst
      have c2 : Continuous (fun q : C2 × (Fin 4 → ℝ) ↦ AHEndAux.eNorm q.2) := by
        unfold AHEndAux.eNorm; fun_prop
      exact (isClosed_le continuous_const c1).inter ((isClosed_le c1 continuous_const).inter
        (isClosed_eq c2 continuous_const))
    · -- bounded
      have hb1 : Bornology.IsBounded {z : C2 | sqNorm z ≤ Tb} := by
        refine (Metric.isBounded_closedBall (x := (0 : C2)) (r := Real.sqrt (max Tb 0))).subset ?_
        intro z hz
        rw [mem_closedBall_zero_iff]
        refine (norm_le_rho z).trans ?_
        unfold AHEndAux.rho
        exact Real.sqrt_le_sqrt (le_max_of_le_left hz)
      have hb2 : Bornology.IsBounded {x : Fin 4 → ℝ | AHEndAux.eNorm x = 1} := by
        refine (Metric.isBounded_closedBall (x := (0 : Fin 4 → ℝ)) (r := 1)).subset ?_
        intro x hx
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have : x i ^ 2 ≤ AHEndAux.eNorm x := by
          unfold AHEndAux.eNorm
          exact Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
        have h1 : x i ^ 2 ≤ 1 := by simpa [show AHEndAux.eNorm x = 1 from hx] using this
        rw [Real.norm_eq_abs]
        exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
      refine (hb1.prod hb2).subset ?_
      intro q hq
      exact ⟨hq.2.1, hq.2.2⟩
  set F : C2 × (Fin 4 → ℝ) → ℝ := fun q ↦ normSqP (pullMetric AH.endMap) q.1 q.2 with hF
  have hcont : ContinuousOn F K := by
    have hopen : IsOpen {z : C2 | AH.R₁ < sqNorm z} := isOpen_lt continuous_const sqNorm_cont
    have hc : ∀ a b, ContinuousOn (fun q : C2 × (Fin 4 → ℝ) ↦ pullMetric AH.endMap q.1 a b) K := fun a b ↦ by
      have := (pullMetric_smooth_aux AH a b).continuousOn
      refine (this.comp continuousOn_fst ?_)
      intro q hq
      exact lt_of_lt_of_le hTa hq.1
    show ContinuousOn (fun q : C2 × (Fin 4 → ℝ) ↦ ∑ a, ∑ b, pullMetric AH.endMap q.1 a b * q.2 a * q.2 b) K
    refine continuousOn_finsetSum _ fun a _ ↦ continuousOn_finsetSum _ fun b _ ↦ ?_
    exact ((hc a b).mul (continuous_apply a |>.comp continuous_snd).continuousOn).mul
      (continuous_apply b |>.comp continuous_snd).continuousOn
  have hKne : K.Nonempty := ⟨(z0, Pi.single 0 1), hz01, hz02, by simp [AHEndAux.eNorm, Pi.single_apply, Fin.sum_univ_four]⟩
  obtain ⟨q0, hq0, hmin⟩ := hKc.exists_isMinOn hKne hcont
  have hq0pos : 0 < F q0 := by
    refine quad_pos AH (lt_of_lt_of_le hTa hq0.1) q0.2 ?_
    intro h0
    have := hq0.2.2
    simp [h0, AHEndAux.eNorm] at this
  refine ⟨F q0, hq0pos, fun z h1 h2 x ↦ ?_⟩
  by_cases hx : AHEndAux.eNorm x = 0
  · have : x = 0 := by
      funext i
      have : x i ^ 2 ≤ AHEndAux.eNorm x := by
        unfold AHEndAux.eNorm
        exact Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have h0 : x i ^ 2 = 0 := le_antisymm (hx ▸ this) (sq_nonneg _)
      simpa using h0
    subst this
    simp [normSqP, AHEndAux.eNorm, hx]
  · have hxpos : 0 < AHEndAux.eNorm x := lt_of_le_of_ne (eNorm_nonneg x) (Ne.symm hx)
    set c := Real.sqrt (AHEndAux.eNorm x) with hc
    have hc0 : 0 < c := Real.sqrt_pos.2 hxpos
    have hc2 : c ^ 2 = AHEndAux.eNorm x := Real.sq_sqrt hxpos.le
    set y : Fin 4 → ℝ := c⁻¹ • x with hy
    have hye : AHEndAux.eNorm y = 1 := by
      simp only [AHEndAux.eNorm, hy, Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [← Finset.mul_sum]
      have : ∑ i, x i ^ 2 = AHEndAux.eNorm x := rfl
      rw [this, inv_pow, hc2]; field_simp
    have hyK : (z, y) ∈ K := ⟨h1, h2, hye⟩
    have hmin' : F q0 ≤ F (z, y) := (isMinOn_iff.1 hmin) _ hyK
    have hxy : normSqP (pullMetric AH.endMap) z x = AHEndAux.eNorm x * F (z, y) := by
      have : x = c • y := by simp [hy, smul_smul, hc0.ne']
      simp only [hF, normSqP]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hxa : x a = c * y a := by rw [this]; simp
      have hxb : x b = c * y b := by rw [this]; simp
      rw [hxa, hxb, ← hc2]; ring
    rw [hxy]
    calc F q0 * AHEndAux.eNorm x = AHEndAux.eNorm x * F q0 := mul_comm _ _
      _ ≤ AHEndAux.eNorm x * F (z, y) := mul_le_mul_of_nonneg_left hmin' hxpos.le

end Phi1RR2
end Approx
end EinsteinSmallDiameter
