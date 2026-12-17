import EinsteinSmallDiameter.AHClassical.Defs
import EinsteinSmallDiameter.AHClassical.EllipticBridge

/-!
# Auxiliary proofs for lemmas C1 (`coeff_products`) and C3 (`contDiffOn_coeffs`)

Uses the `ellBridge_*` facts directly. Helper names carry the prefix `c13`.
-/

open scoped ContDiff

namespace EinsteinSmallDiameter.AHClassical

/-- Generic algebra: signs and products from the four positivity facts. -/
theorem c13_products_aux {t E q : ℝ} (ht : 0 < t) (hE : 0 < E) (hs : 0 < t - 2 * E)
    (hp : 0 < 2 * E - q * t) :
    0 < aSq t E q ∧ 0 < bSq t E q ∧ 0 < cSq t E q ∧
      Real.sqrt (aSq t E q) * Real.sqrt (bSq t E q) = t * (t - 2 * E) ∧
      Real.sqrt (bSq t E q) * -Real.sqrt (cSq t E q) = -2 * t * E ∧
      -Real.sqrt (cSq t E q) * Real.sqrt (aSq t E q) = -2 * t * E + t ^ 2 * q := by
  have h2E : 0 < 2 * E := by linarith
  have hp' : 2 * E - q * t ≠ 0 := hp.ne'
  have hp'' : 2 * E - t * q ≠ 0 := by rw [mul_comm t q]; exact hp'
  have hs' : t - 2 * E ≠ 0 := hs.ne'
  have hE' : E ≠ 0 := hE.ne'
  have ht' : t ≠ 0 := ht.ne'
  have ha : 0 < aSq t E q := by unfold aSq; positivity
  have hb : 0 < bSq t E q := by unfold bSq; positivity
  have hc : 0 < cSq t E q := by unfold cSq; positivity
  refine ⟨ha, hb, hc, ?_, ?_, ?_⟩
  · rw [← Real.sqrt_mul ha.le]
    have : aSq t E q * bSq t E q = (t * (t - 2 * E)) ^ 2 := by
      unfold aSq bSq; field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  · rw [mul_neg, ← Real.sqrt_mul hb.le]
    have : bSq t E q * cSq t E q = (2 * t * E) ^ 2 := by
      unfold cSq bSq; field_simp
    rw [this, Real.sqrt_sq (by positivity)]; ring
  · rw [neg_mul, ← Real.sqrt_mul hc.le]
    have : cSq t E q * aSq t E q = (t * (2 * E - q * t)) ^ 2 := by
      unfold cSq aSq; field_simp
    rw [this, Real.sqrt_sq (by positivity)]; ring

/-- Lemma C1. -/
theorem c13_coeff_products {t : ℝ} (ht : Real.pi < t) :
    0 < aSqT t ∧ 0 < bSqT t ∧ 0 < cSqT t ∧ 0 < aT t ∧ 0 < bT t ∧ cT t < 0 ∧
      aT t * bT t = abT t ∧ bT t * cT t = bcT t ∧ cT t * aT t = caT t ∧
      aT t ^ 2 = aSqT t ∧ bT t ^ 2 = bSqT t ∧ cT t ^ 2 = cSqT t := by
  obtain ⟨_, _, hE, hs, hp⟩ := ellBridge_coeff_ineq ht
  have ht0 : 0 < t := lt_trans Real.pi_pos ht
  obtain ⟨ha, hb, hc, h1, h2, h3⟩ := c13_products_aux ht0 hE hs hp
  refine ⟨ha, hb, hc, Real.sqrt_pos.2 ha, Real.sqrt_pos.2 hb, ?_, h1, h2, h3, ?_, ?_, ?_⟩
  · exact neg_neg_of_pos (Real.sqrt_pos.2 hc)
  · exact Real.sq_sqrt ha.le
  · exact Real.sq_sqrt hb.le
  · show (-Real.sqrt (cSqT t)) ^ 2 = cSqT t
    rw [neg_sq]; exact Real.sq_sqrt hc.le

/-- Lemma C3. -/
theorem c13_contDiffOn_coeffs :
    ContDiffOn ℝ ∞ aSqT (Set.Ioi Real.pi) ∧ ContDiffOn ℝ ∞ bSqT (Set.Ioi Real.pi) ∧
      ContDiffOn ℝ ∞ cSqT (Set.Ioi Real.pi) ∧ ContDiffOn ℝ ∞ abT (Set.Ioi Real.pi) ∧
      ContDiffOn ℝ ∞ bcT (Set.Ioi Real.pi) ∧ ContDiffOn ℝ ∞ caT (Set.Ioi Real.pi) := by
  obtain ⟨hq, hE⟩ := ellBridge_contDiffOn_qOf_Eof
  have hid : ContDiffOn ℝ ∞ (fun t : ℝ => t) (Set.Ioi Real.pi) := contDiffOn_id
  have h1 : ContDiffOn ℝ ∞ (fun t => t - 2 * Eof t) (Set.Ioi Real.pi) :=
    hid.sub (contDiffOn_const.mul hE)
  have h2 : ContDiffOn ℝ ∞ (fun t => 2 * Eof t - qOf t * t) (Set.Ioi Real.pi) :=
    (contDiffOn_const.mul hE).sub (hq.mul hid)
  have h3 : ContDiffOn ℝ ∞ (fun t => 2 * Eof t) (Set.Ioi Real.pi) := contDiffOn_const.mul hE
  have h4 : ContDiffOn ℝ ∞ (fun t => 2 * Eof t * t) (Set.Ioi Real.pi) := h3.mul hid
  have hne3 : ∀ t ∈ Set.Ioi Real.pi, 2 * Eof t ≠ 0 := fun t ht =>
    (by have := (ellBridge_coeff_ineq ht).2.2.1; positivity)
  have hne2 : ∀ t ∈ Set.Ioi Real.pi, 2 * Eof t - qOf t * t ≠ 0 := fun t ht =>
    (ellBridge_coeff_ineq ht).2.2.2.2.ne'
  have hne1 : ∀ t ∈ Set.Ioi Real.pi, t - 2 * Eof t ≠ 0 := fun t ht =>
    (ellBridge_coeff_ineq ht).2.2.2.1.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hid.mul h1).mul h2).div h3 hne3
  · exact (h4.mul h1).div h2 hne2
  · exact (h4.mul h2).div h1 hne1
  · exact hid.mul h1
  · exact (contDiffOn_const.mul hid).mul hE
  · exact ((contDiffOn_const.mul hid).mul hE).add ((hid.pow 2).mul hq)

end EinsteinSmallDiameter.AHClassical
