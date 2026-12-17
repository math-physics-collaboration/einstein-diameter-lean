import EinsteinSmallDiameter.AHBuild.Defs
import EinsteinSmallDiameter.AHBuild.MuSmooth
import EinsteinSmallDiameter.AHClassical.EllipticBridge
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Landen

/-!
# Helpers for `Landen.lean`, file 1: bridges, Landen's transformation, closed forms

Proofs of the statements of `AHBuild/Landen.lean` (sections "Bridges", "Landen's transformation",
"Closed forms"), in the namespace `LandenAux1`. See `Landen.lean` for the mathematics.
-/

open scoped ContDiff Topology
open Filter EinsteinSmallDiameter.Construction EinsteinSmallDiameter.AHClassical

namespace EinsteinSmallDiameter.AHBuild.LandenAux1

/-! ### Bridges -/

/-- `Kmu (k²) = ellipticK k`. -/
theorem Kmu_sq (k : ℝ) : Kmu (k ^ 2) = ellipticK k := by
  unfold Kmu ellipticK
  rfl

/-- `Emu (k²) = ellipticE k`. -/
theorem Emu_sq (k : ℝ) : Emu (k ^ 2) = ellipticE k := by
  unfold Emu ellipticE
  rfl

/-- `ellipticK = legendreK`. -/
theorem K_eq_legendre (k : ℝ) : ellipticK k = TauCeti.Real.legendreK k := by
  unfold ellipticK
  rw [TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [TauCeti.Real.legendreF_integrand_eq_inv_sqrt, one_div]

/-- `ellipticE = legendreEc`. -/
theorem E_eq_legendre (k : ℝ) : ellipticE k = TauCeti.Real.legendreEc k := by
  unfold ellipticE
  rw [TauCeti.Real.legendreEc_def, TauCeti.Real.legendreE_def]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Real.sqrt_eq_rpow]

/-- Uniqueness of the modulus. -/
theorem kOf_eq {t k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ht : 2 * ellipticK k = t) : kOf t = k := by
  rw [ellBridge_kOf_eq]
  exact kOfB_eq_of ⟨hk0, hk1⟩ ht

/-- `π < 2K(k)`. -/
theorem pi_lt_twoK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : Real.pi < 2 * ellipticK k := by
  have := pi_div_two_lt_ellipticK hk0 hk1
  linarith

/-! ### Landen's transformation -/

/-- The unfolded form of `k1OfT`. -/
theorem k1OfT_eq (t : ℝ) :
    k1OfT t = (1 - Real.sqrt (1 - kOf t ^ 2)) / (1 + Real.sqrt (1 - kOf t ^ 2)) := by
  unfold k1OfT
  rfl

/-- `0 < k₁ < 1`. -/
theorem k1_mem {t : ℝ} (ht : Real.pi < t) : 0 < k1OfT t ∧ k1OfT t < 1 := by
  obtain ⟨hk0, hk1, -⟩ := ellBridge_kOf_spec ht
  rw [k1OfT_eq]
  have hq : 0 < 1 - kOf t ^ 2 := by nlinarith
  have hc0 : 0 < Real.sqrt (1 - kOf t ^ 2) := Real.sqrt_pos.2 hq
  have hc1 : Real.sqrt (1 - kOf t ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    nlinarith
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]
    linarith

/-- `k = 2√k₁/(1 + k₁)`. -/
theorem kOf_landen {t : ℝ} (ht : Real.pi < t) : kOf t = 2 * Real.sqrt (k1OfT t) / (1 + k1OfT t) := by
  obtain ⟨hk0, hk1, -⟩ := ellBridge_kOf_spec ht
  rw [k1OfT_eq, Real.two_mul_sqrt_div_one_add_eq_abs (by nlinarith), abs_of_pos hk0]

/-- `q = ((1 − k₁)/(1 + k₁))²`. -/
theorem qOf_landen {t : ℝ} (ht : Real.pi < t) : qOf t = ((1 - k1OfT t) / (1 + k1OfT t)) ^ 2 := by
  have h := (k1_mem ht).1
  show 1 - kOf t ^ 2 = _
  rw [kOf_landen ht, Real.one_sub_sq_two_mul_sqrt_div_one_add h.le]

/-- `K(k) = (1 + k₁) K₁`. -/
theorem K_landen {t : ℝ} (ht : Real.pi < t) :
    ellipticK (kOf t) = (1 + k1OfT t) * Kmu (k1OfT t ^ 2) := by
  have h := k1_mem ht
  rw [kOf_landen ht, K_eq_legendre,
    TauCeti.Real.legendreK_two_mul_sqrt_div_one_add h.1.le h.2, Kmu_sq, K_eq_legendre]

/-- `t = 2(1 + k₁)K₁`. -/
theorem t_landen {t : ℝ} (ht : Real.pi < t) : t = 2 * (1 + k1OfT t) * Kmu (k1OfT t ^ 2) := by
  obtain ⟨-, -, h2⟩ := ellBridge_kOf_spec ht
  rw [K_landen ht] at h2
  linarith

/-- `E(k) = (2E₁ − (1 − μ)K₁)/(1 + k₁)`. -/
theorem E_landen {t : ℝ} (ht : Real.pi < t) :
    Eof t = (2 * Emu (k1OfT t ^ 2) - (1 - k1OfT t ^ 2) * Kmu (k1OfT t ^ 2)) / (1 + k1OfT t) := by
  have h := k1_mem ht
  show ellipticE (kOf t) = _
  rw [kOf_landen ht, E_eq_legendre,
    TauCeti.Real.legendreEc_two_mul_sqrt_div_one_add h.1.le h.2, Emu_sq, Kmu_sq, E_eq_legendre,
    K_eq_legendre]

/-- `rOfMu (k₁²) = t`. -/
theorem rOfMu_k1 {t : ℝ} (ht : Real.pi < t) : rOfMu (k1OfT t ^ 2) = t := by
  have h := k1_mem ht
  unfold rOfMu
  rw [Real.sqrt_sq h.1.le]
  exact (t_landen ht).symm

/-- `K₁ − k₁D₁ > 0`. -/
theorem KsubD_pos {k1 : ℝ} (h0 : -1 < k1) (h1 : k1 < 1) : 0 < Kmu (k1 ^ 2) - k1 * Dmu (k1 ^ 2) := by
  have hμ : k1 ^ 2 < 1 := by nlinarith
  have hD := Dmu_pos hμ
  have hB := Bmu_pos hμ
  rw [Kmu_eq_Dmu_add_Bmu hμ]
  nlinarith

/-- `K₁ + k₁D₁ > 0`. -/
theorem KaddD_pos {k1 : ℝ} (h0 : -1 < k1) (h1 : k1 < 1) : 0 < Kmu (k1 ^ 2) + k1 * Dmu (k1 ^ 2) := by
  have hμ : k1 ^ 2 < 1 := by nlinarith
  have hD := Dmu_pos hμ
  have hB := Bmu_pos hμ
  rw [Kmu_eq_Dmu_add_Bmu hμ]
  nlinarith

/-! ### Closed forms: the algebra with abstract atoms -/

/-- The algebraic core: with `E₁ = K − k₁²D`, `t = 2(1 + k₁)K`, `E = (2E₁ − (1 − k₁²)K)/(1 + k₁)`. -/
theorem alg_core {k1 K D E1 t E : ℝ} (h0 : 0 < k1) (hE1 : E1 = K - k1 ^ 2 * D)
    (ht : t = 2 * (1 + k1) * K) (hE : E = (2 * E1 - (1 - k1 ^ 2) * K) / (1 + k1)) :
    t - 2 * E = 4 * k1 * (K + k1 * D) / (1 + k1) ∧
      2 * E - ((1 - k1) / (1 + k1)) ^ 2 * t = 4 * k1 * (K - k1 * D) / (1 + k1) ∧
      2 * E * t = 4 * K * (2 * E1 - (1 - k1 ^ 2) * K) := by
  have hp : (1 + k1) ≠ 0 := by positivity
  subst hE1 ht hE
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- `E₁ = K₁ − μD₁` at the Landen variable. -/
theorem E1_eq {k1 : ℝ} (h0 : -1 < k1) (h1 : k1 < 1) :
    Emu (k1 ^ 2) = Kmu (k1 ^ 2) - k1 ^ 2 * Dmu (k1 ^ 2) := by
  have := Kmu_sub_Emu (μ := k1 ^ 2) (by nlinarith)
  linarith

/-- The three basic closed forms at `t > π`. -/
theorem core_at {t : ℝ} (ht : Real.pi < t) :
    t - 2 * Eof t =
        4 * k1OfT t * (Kmu (k1OfT t ^ 2) + k1OfT t * Dmu (k1OfT t ^ 2)) / (1 + k1OfT t) ∧
      2 * Eof t - qOf t * t =
        4 * k1OfT t * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2)) / (1 + k1OfT t) ∧
      2 * Eof t * t = Pc (k1OfT t ^ 2) := by
  have h := k1_mem ht
  obtain ⟨a, b, c⟩ := alg_core h.1 (E1_eq (by linarith) h.2) (t_landen ht) (E_landen ht)
  rw [qOf_landen ht]
  refine ⟨a, b, ?_⟩
  rw [c]
  unfold Pc
  ring

/-- `a² = 64μK₁²Δ/P_c`. -/
theorem aSqT_closed {t : ℝ} (ht : Real.pi < t) :
    aSqT t = 64 * k1OfT t ^ 2 * Kmu (k1OfT t ^ 2) ^ 2 * Dl (k1OfT t ^ 2) / Pc (k1OfT t ^ 2) := by
  have h := k1_mem ht
  have hμ : k1OfT t ^ 2 < 1 := by nlinarith
  have hP := Pc_pos (μ := k1OfT t ^ 2) (by nlinarith) hμ
  obtain ⟨A, B, C⟩ := core_at ht
  have htl := t_landen ht
  have htpos : 0 < t := lt_trans Real.pi_pos ht
  have hE2 : 2 * Eof t = Pc (k1OfT t ^ 2) / t := by
    rw [eq_div_iff htpos.ne']
    exact C
  unfold aSqT aSq
  rw [A, B, hE2]
  unfold Dl
  generalize Pc (k1OfT t ^ 2) = P at hP ⊢
  generalize Kmu (k1OfT t ^ 2) = K at htl ⊢
  generalize Dmu (k1OfT t ^ 2) = D
  generalize k1OfT t = k1 at h htl ⊢
  rw [htl]
  have hp : 1 + k1 ≠ 0 := by linarith
  field_simp
  ring

/-- `b² = P_c(K₁ + k₁D₁)/(K₁ − k₁D₁)`. -/
theorem bSqT_closed {t : ℝ} (ht : Real.pi < t) :
    bSqT t = Pc (k1OfT t ^ 2) * (Kmu (k1OfT t ^ 2) + k1OfT t * Dmu (k1OfT t ^ 2)) /
      (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2)) := by
  have h := k1_mem ht
  have hm := KsubD_pos (k1 := k1OfT t) (by linarith) h.2
  obtain ⟨A, B, C⟩ := core_at ht
  unfold bSqT bSq
  rw [A, B, C]
  generalize Pc (k1OfT t ^ 2) = P
  generalize Kmu (k1OfT t ^ 2) = K at hm ⊢
  generalize Dmu (k1OfT t ^ 2) = D at hm ⊢
  generalize k1OfT t = k1 at h hm ⊢
  have hp : 1 + k1 ≠ 0 := by linarith
  have hk : k1 ≠ 0 := h.1.ne'
  field_simp

/-- `c² = P_c(K₁ − k₁D₁)/(K₁ + k₁D₁)`. -/
theorem cSqT_closed {t : ℝ} (ht : Real.pi < t) :
    cSqT t = Pc (k1OfT t ^ 2) * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2)) /
      (Kmu (k1OfT t ^ 2) + k1OfT t * Dmu (k1OfT t ^ 2)) := by
  have h := k1_mem ht
  have hm := KaddD_pos (k1 := k1OfT t) (by linarith) h.2
  obtain ⟨A, B, C⟩ := core_at ht
  unfold cSqT cSq
  rw [A, B, C]
  generalize Pc (k1OfT t ^ 2) = P
  generalize Kmu (k1OfT t ^ 2) = K at hm ⊢
  generalize Dmu (k1OfT t ^ 2) = D at hm ⊢
  generalize k1OfT t = k1 at h hm ⊢
  have hp : 1 + k1 ≠ 0 := by linarith
  have hk : k1 ≠ 0 := h.1.ne'
  field_simp

/-- `b²/t² = h d²`. -/
theorem bSqT_div_closed {t : ℝ} (ht : Real.pi < t) :
    bSqT t / t ^ 2 =
      Pc (k1OfT t ^ 2) * Dl (k1OfT t ^ 2) / ((1 - k1OfT t ^ 2) ^ 2 * Kmu (k1OfT t ^ 2) ^ 2) *
        ((1 - k1OfT t) / (2 * (Kmu (k1OfT t ^ 2) - k1OfT t * Dmu (k1OfT t ^ 2)))) ^ 2 := by
  have h := k1_mem ht
  have hm := KsubD_pos (k1 := k1OfT t) (by linarith) h.2
  have hK := Kmu_pos (μ := k1OfT t ^ 2) (by nlinarith)
  have htl := t_landen ht
  rw [bSqT_closed ht]
  unfold Dl
  generalize Pc (k1OfT t ^ 2) = P
  generalize Kmu (k1OfT t ^ 2) = K at hm hK htl ⊢
  generalize Dmu (k1OfT t ^ 2) = D at hm ⊢
  generalize k1OfT t = k1 at h hm htl ⊢
  rw [htl]
  have hp : 1 + k1 ≠ 0 := by linarith
  have hq : 1 - k1 ≠ 0 := by linarith
  have hq2 : 1 - k1 ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- The cone identity. -/
theorem cone {μ : ℝ} (h0 : -1 < μ) (h1 : μ < 1) :
    Pc μ * Dl μ / ((1 - μ) ^ 2 * Kmu μ ^ 2) =
      16 * Kmu μ ^ 2 * Dl μ / Pc μ +
        μ * (8 * Kmu μ * Bmu μ * Dl μ * (Pc μ + 4 * (1 - μ) * Kmu μ ^ 2) /
          ((1 - μ) ^ 2 * Kmu μ ^ 2 * Pc μ)) := by
  have hP := Pc_pos h0 h1
  have hK := Kmu_pos h1
  have hE : Emu μ = (1 - μ) * Kmu μ + μ * Bmu μ := by
    have := Emu_sub_mul_Kmu h1
    linarith
  have hq : 1 - μ ≠ 0 := by linarith
  have hPdef : Pc μ = 4 * Kmu μ * ((1 - μ) * Kmu μ + 2 * μ * Bmu μ) := by
    unfold Pc
    rw [hE]
    ring
  generalize Pc μ = P at hP hPdef ⊢
  generalize Dl μ = Δ
  generalize Kmu μ = K at hK hPdef ⊢
  generalize Bmu μ = B at hPdef ⊢
  have hPne := hP.ne'
  have hKne := hK.ne'
  have hdiff : P * Δ / ((1 - μ) ^ 2 * K ^ 2) -
      (16 * K ^ 2 * Δ / P + μ * (8 * K * B * Δ * (P + 4 * (1 - μ) * K ^ 2) / ((1 - μ) ^ 2 * K ^ 2 * P))) =
      Δ * (P + 4 * (1 - μ) * K ^ 2) * (P - 4 * K * ((1 - μ) * K + 2 * μ * B)) /
        ((1 - μ) ^ 2 * K ^ 2 * P) := by
    field_simp
    ring
  have hz : P - 4 * K * ((1 - μ) * K + 2 * μ * B) = 0 := by
    rw [hPdef]
    ring
  rw [hz, mul_zero, zero_div] at hdiff
  exact sub_eq_zero.mp hdiff

end EinsteinSmallDiameter.AHBuild.LandenAux1
