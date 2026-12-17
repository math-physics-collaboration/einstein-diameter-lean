import EinsteinSmallDiameter.AHBuild.LandenAux1

/-!
# Helpers for `Landen.lean`, file 3: the coefficient identities for P8 `metric_eq`

Proofs of `metric_coeff_sigma1`, `metric_coeff_sigma2`, `metric_coeff_sigma3`, `metric_coeff_dt` of
`AHBuild/Landen.lean`, in the namespace `LandenAux3`.
-/

open scoped ContDiff Topology
open Filter EinsteinSmallDiameter.Construction EinsteinSmallDiameter.AHClassical
open EinsteinSmallDiameter.AHBuild.LandenAux1

namespace EinsteinSmallDiameter.AHBuild.LandenAux3

/-- `α² = 3/8`. -/
theorem alpha_sq' : alphaC ^ 2 = 3 / 8 := by
  unfold alphaC
  rw [Real.sq_sqrt (by norm_num)]

/-- From the hypotheses of `metric_eq` to `t > π`, `E(k) = Eof t`, `1 − k² = qOf t`. -/
theorem conv {t k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ht : 2 * ellipticK k = t) :
    Real.pi < t ∧ ellipticE k = Eof t ∧ 1 - k ^ 2 = qOf t := by
  have hkt := kOf_eq hk0 hk1 ht
  refine ⟨ht ▸ pi_lt_twoK hk0 hk1, ?_, ?_⟩
  · unfold Eof
    rw [hkt]
  · unfold qOf
    rw [hkt]

/-- `σ₁²`. -/
theorem coeff_sigma1 {t k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ht : 2 * ellipticK k = t) :
    aSq t (ellipticE k) (1 - k ^ 2) = 2 * cNu (k1OfT t ^ 2) * (2 * (alphaC * k1OfT t)) ^ 2 := by
  obtain ⟨hpi, hE, hq⟩ := conv hk0 hk1 ht
  rw [hE, hq, show aSq t (Eof t) (qOf t) = aSqT t from rfl, aSqT_closed hpi]
  have h := k1_mem hpi
  have hP := Pc_pos (μ := k1OfT t ^ 2) (by nlinarith) (by nlinarith)
  have e : (2 * (alphaC * k1OfT t)) ^ 2 = 4 * (3 / 8) * k1OfT t ^ 2 := by
    rw [mul_pow, mul_pow, alpha_sq']
    ring
  rw [e]
  unfold cNu
  generalize Pc (k1OfT t ^ 2) = P at hP ⊢
  have hPne := hP.ne'
  field_simp
  ring

/-- Facts on `ℓ = ellC μ` at the Landen variable. -/
theorem ell_facts {t : ℝ} (ht : Real.pi < t) :
    0 < ellC (k1OfT t ^ 2) + alphaC * k1OfT t ∧ 0 < ellC (k1OfT t ^ 2) - alphaC * k1OfT t ∧
      ellC (k1OfT t ^ 2) ^ 2 - alphaC ^ 2 * k1OfT t ^ 2 ≠ 0 := by
  have h := k1_mem ht
  have hμ : k1OfT t ^ 2 < 1 := by nlinarith
  have hl := ellC_sq_sub (μ := k1OfT t ^ 2) (by linarith)
  have hα := alphaC_pos
  have hell : 0 < ellC (k1OfT t ^ 2) := by
    unfold ellC lamTop
    have : 0 < Real.sqrt (2 / 3 - k1OfT t ^ 2 / 2) := Real.sqrt_pos.2 (by nlinarith)
    positivity
  have hp : 0 < ellC (k1OfT t ^ 2) + alphaC * k1OfT t := by nlinarith
  refine ⟨hp, ?_, ?_⟩
  · have hprod : (ellC (k1OfT t ^ 2) - alphaC * k1OfT t) * (ellC (k1OfT t ^ 2) + alphaC * k1OfT t) =
        3 / 2 * (1 - k1OfT t ^ 2) := by
      rw [← hl]
      ring
    have : 0 < 3 / 2 * (1 - k1OfT t ^ 2) := by nlinarith
    rw [← hprod] at this
    exact pos_of_mul_pos_left this hp.le
  · rw [hl]
    nlinarith

/-- `σ₂²`. -/
theorem coeff_sigma2 {t k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ht : 2 * ellipticK k = t) :
    bSq t (ellipticE k) (1 - k ^ 2) =
      (c3 (k1OfT t ^ 2) - alphaC * k1OfT t * c6 (k1OfT t ^ 2)) *
        (lamTop (k1OfT t ^ 2) - (-lamTop (k1OfT t ^ 2) / 2 - alphaC * k1OfT t)) ^ 2 := by
  obtain ⟨hpi, hE, hq⟩ := conv hk0 hk1 ht
  rw [hE, hq, show bSq t (Eof t) (qOf t) = bSqT t from rfl, bSqT_closed hpi]
  have h := k1_mem hpi
  have hμ : k1OfT t ^ 2 < 1 := by nlinarith
  have hP := Pc_pos (μ := k1OfT t ^ 2) (by nlinarith) hμ
  have hm := KsubD_pos (k1 := k1OfT t) (by linarith) h.2
  have hpD := KaddD_pos (k1 := k1OfT t) (by linarith) h.2
  have hα := alphaC_pos
  obtain ⟨hlp, hlm, hden⟩ := ell_facts hpi
  have e : lamTop (k1OfT t ^ 2) - (-lamTop (k1OfT t ^ 2) / 2 - alphaC * k1OfT t) =
      ellC (k1OfT t ^ 2) + alphaC * k1OfT t := by
    unfold ellC
    ring
  rw [e]
  unfold c3 c6 uC vC Dl
  generalize ellC (k1OfT t ^ 2) = l at hlp hlm hden ⊢
  generalize alphaC = a at hα hlp hlm hden ⊢
  generalize Pc (k1OfT t ^ 2) = P at hP ⊢
  generalize Kmu (k1OfT t ^ 2) = K at hm hpD ⊢
  generalize Dmu (k1OfT t ^ 2) = D at hm hpD ⊢
  generalize k1OfT t = k1 at h hm hpD hlp hlm hden ⊢
  have hΔ : K ^ 2 - k1 ^ 2 * D ^ 2 ≠ 0 := by
    have : K ^ 2 - k1 ^ 2 * D ^ 2 = (K - k1 * D) * (K + k1 * D) := by ring
    rw [this]
    positivity
  have h1 := hP.ne'
  have h2 := hm.ne'
  have h3 := hα.ne'
  generalize hQ : l ^ 2 - a ^ 2 * k1 ^ 2 = Q at hden ⊢
  generalize hD : K ^ 2 - k1 ^ 2 * D ^ 2 = Δ at hΔ ⊢
  field_simp
  subst hQ hD
  ring

/-- `σ₃²`. -/
theorem coeff_sigma3 {t k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ht : 2 * ellipticK k = t) :
    cSq t (ellipticE k) (1 - k ^ 2) =
      (c3 (k1OfT t ^ 2) + alphaC * k1OfT t * c6 (k1OfT t ^ 2)) *
        (lamTop (k1OfT t ^ 2) - (-lamTop (k1OfT t ^ 2) / 2 + alphaC * k1OfT t)) ^ 2 := by
  obtain ⟨hpi, hE, hq⟩ := conv hk0 hk1 ht
  rw [hE, hq, show cSq t (Eof t) (qOf t) = cSqT t from rfl, cSqT_closed hpi]
  have h := k1_mem hpi
  have hμ : k1OfT t ^ 2 < 1 := by nlinarith
  have hP := Pc_pos (μ := k1OfT t ^ 2) (by nlinarith) hμ
  have hm := KsubD_pos (k1 := k1OfT t) (by linarith) h.2
  have hpD := KaddD_pos (k1 := k1OfT t) (by linarith) h.2
  have hα := alphaC_pos
  obtain ⟨hlp, hlm, hden⟩ := ell_facts hpi
  have e : lamTop (k1OfT t ^ 2) - (-lamTop (k1OfT t ^ 2) / 2 + alphaC * k1OfT t) =
      ellC (k1OfT t ^ 2) - alphaC * k1OfT t := by
    unfold ellC
    ring
  rw [e]
  unfold c3 c6 uC vC Dl
  generalize ellC (k1OfT t ^ 2) = l at hlp hlm hden ⊢
  generalize alphaC = a at hα hlp hlm hden ⊢
  generalize Pc (k1OfT t ^ 2) = P at hP ⊢
  generalize Kmu (k1OfT t ^ 2) = K at hm hpD ⊢
  generalize Dmu (k1OfT t ^ 2) = D at hm hpD ⊢
  generalize k1OfT t = k1 at h hm hpD hlp hlm hden ⊢
  have hΔ : K ^ 2 - k1 ^ 2 * D ^ 2 ≠ 0 := by
    have : K ^ 2 - k1 ^ 2 * D ^ 2 = (K - k1 * D) * (K + k1 * D) := by ring
    rw [this]
    positivity
  have h1 := hP.ne'
  have h2 := hpD.ne'
  have h3 := hα.ne'
  generalize hQ : l ^ 2 - a ^ 2 * k1 ^ 2 = Q at hden ⊢
  generalize hD : K ^ 2 - k1 ^ 2 * D ^ 2 = Δ at hΔ ⊢
  field_simp
  subst hQ hD
  ring

/-- `dt²`. -/
theorem coeff_dt {t k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ht : 2 * ellipticK k = t) :
    bSq t (ellipticE k) (1 - k ^ 2) / t ^ 2 =
      (cNu (k1OfT t ^ 2) / 2 + c8 (k1OfT t ^ 2) * (alphaC * k1OfT t) ^ 2) *
        (2 * (alphaC * ((1 - k1OfT t) /
          (2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2)))))) ^ 2 := by
  obtain ⟨hpi, hE, hq⟩ := conv hk0 hk1 ht
  rw [hE, hq, show bSq t (Eof t) (qOf t) = bSqT t from rfl, bSqT_div_closed hpi]
  have h := k1_mem hpi
  have hμ : k1OfT t ^ 2 < 1 := by nlinarith
  rw [cone (μ := k1OfT t ^ 2) (by nlinarith) hμ]
  have hP := Pc_pos (μ := k1OfT t ^ 2) (by nlinarith) hμ
  have hK := Kmu_pos hμ
  generalize (1 - k1OfT t) / (2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2))) = d
  have e1 : (alphaC * k1OfT t) ^ 2 = 3 / 8 * k1OfT t ^ 2 := by
    rw [mul_pow, alpha_sq']
  have e2 : (2 * (alphaC * d)) ^ 2 = 4 * (3 / 8) * d ^ 2 := by
    rw [mul_pow, mul_pow, alpha_sq']
    ring
  rw [e1, e2]
  unfold cNu c8
  generalize Pc (k1OfT t ^ 2) = P at hP ⊢
  generalize Kmu (k1OfT t ^ 2) = K at hK ⊢
  generalize Dl (k1OfT t ^ 2) = Δ
  generalize Bmu (k1OfT t ^ 2) = B
  generalize k1OfT t = k1 at h hμ ⊢
  have h1 := hP.ne'
  have h2 := hK.ne'
  have h3 : 1 - k1 ^ 2 ≠ 0 := by linarith
  field_simp
  ring

end EinsteinSmallDiameter.AHBuild.LandenAux3
