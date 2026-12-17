import EinsteinSmallDiameter.AHClassical.CoeffC4Aux1

/-!
# Lemma C4 (`decay_coeffs`), part 2: one lemma per coefficient, and the lemma

Each difference "classical coefficient − Taub–NUT value" is written on `(π, ∞)` as
`A·q + B·(E − 1)` with `A`, `B` polynomially bounded with all derivatives (rational in `t, E, q`,
denominators `2E`, `2E − qt`, `t − 2E`, `t − 2`, `t`, bounded below on `t ≥ 4`; see `CoeffC4Aux1`):

* `a² − t(t−2) = (t² − t³/(2E)) q − 2t (E − 1)`;
* `b² − t(t−2) = t(t² − 2t)/(2E − qt) · q − 4tE/(2E − qt) · (E − 1)`;
* `c² − 4t/(t−2) = −2Et²(t−2)/((t−2E)(t−2)) · q + t(4t(E+1) − 8E)/((t−2E)(t−2)) · (E − 1)`;
* `ab − t(t−2) = bc + 2t = −2t (E − 1)`, `ca + 2t = t² q − 2t (E − 1)`;
* `b²/t² − (t−2)/t = t⁻² (b² − t(t−2))`.
-/

open scoped ContDiff

namespace EinsteinSmallDiameter.AHClassical

open Real Set

private noncomputable abbrev W : ℝ → ℝ := fun t => Real.exp (-t)

theorem coeffC4_ne {t : ℝ} (ht : π < t) :
    Eof t ≠ 0 ∧ 2 * Eof t - qOf t * t ≠ 0 ∧ t - 2 * Eof t ≠ 0 ∧ t - 2 ≠ 0 ∧ t ≠ 0 := by
  obtain ⟨_, _, h3, h4, h5⟩ := ellBridge_coeff_ineq ht
  have := Real.pi_gt_three
  exact ⟨h3.ne', h5.ne', h4.ne', by linarith, by linarith⟩

/-- `a² − t(t − 2)` is in class `e^{−t}` at every order. -/
theorem coeffC4_aSq (n : ℕ) : ellDec_B W n (fun s => aSqT s - s * (s - 2)) := by
  have hA := coeffC4_Psub (coeffC4_Pmul (ellDec_B.id n) (ellDec_B.id n))
    (coeffC4_Pmul (coeffC4_Pmul (coeffC4_Pmul (ellDec_B.id n) (ellDec_B.id n)) (ellDec_B.id n))
      (coeffC4_inv_D1 n))
  have hB := coeffC4_Psmul (-2) (ellDec_B.id n)
  refine (coeffC4_lin hA hB (coeffC4_q_exp n) (coeffC4_e_exp n)).congr (fun t ht => ?_)
  obtain ⟨h1, _, _, _, _⟩ := coeffC4_ne ht
  simp only [aSqT, aSq]
  field_simp
  ring

/-- `b² − t(t − 2)` is in class `e^{−t}` at every order. -/
theorem coeffC4_bSq (n : ℕ) : ellDec_B W n (fun s => bSqT s - s * (s - 2)) := by
  have hA := coeffC4_Pmul (coeffC4_Pmul (ellDec_B.id n)
    (coeffC4_Psub (coeffC4_Pmul (ellDec_B.id n) (ellDec_B.id n)) (coeffC4_Psmul 2 (ellDec_B.id n))))
    (coeffC4_inv_D2 n)
  have hB := coeffC4_Pmul (coeffC4_Psmul (-4) (coeffC4_Pmul (ellDec_B.id n) (coeffC4_E_poly n)))
    (coeffC4_inv_D2 n)
  refine (coeffC4_lin hA hB (coeffC4_q_exp n) (coeffC4_e_exp n)).congr (fun t ht => ?_)
  obtain ⟨_, h2, _, _, _⟩ := coeffC4_ne ht
  simp only [bSqT, bSq, div_eq_mul_inv]
  linear_combination (-t * (t - 2)) * (mul_inv_cancel₀ h2)

/-- `c² − 4t/(t − 2)` is in class `e^{−t}` at every order. -/
theorem coeffC4_cSq (n : ℕ) : ellDec_B W n (fun s => cSqT s - 4 * s / (s - 2)) := by
  have hI := coeffC4_Pmul (coeffC4_inv_D3 n) (coeffC4_inv_D4 n)
  have hA := coeffC4_Pmul (coeffC4_Psmul (-2) (coeffC4_Pmul (coeffC4_E_poly n)
    (coeffC4_Pmul (coeffC4_Pmul (ellDec_B.id n) (ellDec_B.id n))
      (coeffC4_Psub (ellDec_B.id n) (ellDec_B.const n 2))))) hI
  have hB := coeffC4_Pmul (coeffC4_Pmul (ellDec_B.id n)
    (coeffC4_Psub (coeffC4_Pmul (coeffC4_Psmul 4 (ellDec_B.id n))
      (coeffC4_Padd (coeffC4_E_poly n) (ellDec_B.const n 1))) (coeffC4_Psmul 8 (coeffC4_E_poly n))))
    hI
  refine (coeffC4_lin hA hB (coeffC4_q_exp n) (coeffC4_e_exp n)).congr (fun t ht => ?_)
  obtain ⟨_, _, h3, h4, _⟩ := coeffC4_ne ht
  simp only [cSqT, cSq]
  field_simp
  ring

/-- `ab − t(t − 2)` is in class `e^{−t}` at every order. -/
theorem coeffC4_ab (n : ℕ) : ellDec_B W n (fun s => abT s - s * (s - 2)) :=
  (coeffC4_lin (ellDec_B.const n 0) (coeffC4_Psmul (-2) (ellDec_B.id n)) (coeffC4_q_exp n)
    (coeffC4_e_exp n)).congr (fun t _ => by simp only [abT]; ring)

/-- `bc − (−2t)` is in class `e^{−t}` at every order. -/
theorem coeffC4_bc (n : ℕ) : ellDec_B W n (fun s => bcT s - -2 * s) :=
  (coeffC4_lin (ellDec_B.const n 0) (coeffC4_Psmul (-2) (ellDec_B.id n)) (coeffC4_q_exp n)
    (coeffC4_e_exp n)).congr (fun t _ => by simp only [bcT]; ring)

/-- `ca − (−2t)` is in class `e^{−t}` at every order. -/
theorem coeffC4_ca (n : ℕ) : ellDec_B W n (fun s => caT s - -2 * s) :=
  (coeffC4_lin (coeffC4_Pmul (ellDec_B.id n) (ellDec_B.id n)) (coeffC4_Psmul (-2) (ellDec_B.id n))
    (coeffC4_q_exp n) (coeffC4_e_exp n)).congr (fun t _ => by simp only [caT]; ring)

/-- `b²/t² − (t − 2)/t` is in class `e^{−t}` at every order. -/
theorem coeffC4_bSq_div (n : ℕ) : ellDec_B W n (fun s => bSqT s / s ^ 2 - (s - 2) / s) :=
  ((coeffC4_Pmul (coeffC4_inv_t n) (coeffC4_inv_t n)).mul coeffC4_exp_nonneg
    (coeffC4_bSq n)).congr (fun t ht => by
      obtain ⟨_, _, _, _, h5⟩ := coeffC4_ne ht
      field_simp)

/-- **Lemma C4**, proof (statement of `CoeffLeaves.decay_coeffs`, with `clCoeff`, `tnCoeff` unfolded). -/
theorem coeffC4_decay_coeffs (i : Fin 7) (n : ℕ) :
    ∃ (C : ℝ) (N : ℕ), ∀ t : ℝ, 4 ≤ t →
      |iteratedDeriv n (fun s ↦
          ![aSqT s, bSqT s, cSqT s, abT s, bcT s, caT s, bSqT s / s ^ 2] i -
          ![s * (s - 2), s * (s - 2), 4 * s / (s - 2), s * (s - 2), -2 * s, -2 * s, (s - 2) / s] i)
        t| ≤ C * (1 + t) ^ N * Real.exp (-t) := by
  fin_cases i
  · exact coeffC4_bound_of_class ((coeffC4_aSq n).congr (fun t _ => by simp))
  · exact coeffC4_bound_of_class ((coeffC4_bSq n).congr (fun t _ => by simp))
  · exact coeffC4_bound_of_class ((coeffC4_cSq n).congr (fun t _ => by simp))
  · exact coeffC4_bound_of_class ((coeffC4_ab n).congr (fun t _ => by simp))
  · exact coeffC4_bound_of_class ((coeffC4_bc n).congr (fun t _ => by simp))
  · exact coeffC4_bound_of_class ((coeffC4_ca n).congr (fun t _ => by simp))
  · exact coeffC4_bound_of_class ((coeffC4_bSq_div n).congr (fun t _ => by simp))

end EinsteinSmallDiameter.AHClassical
