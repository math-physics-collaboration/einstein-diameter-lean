import EinsteinSmallDiameter.AHClassical.Defs
import EinsteinSmallDiameter.AHClassical.EllipticFacts

/-!
# Bridge from block B (`EllipticFacts`) to the functions `kOf`, `qOf`, `Eof` of `Defs.lean` (block A)

`kOfB` (block B) has literally the same body as `kOf` (block A), so the functions are equal, and
`qOf = qT`, `Eof = ET`. The theorems `ellBridge_*` below have exactly the statements of the lemmas B1–B5
of `AHClassical/CoeffLeaves.lean` (`kOf_spec`, `coeff_ineq`, `hasDerivAt_qOf_Eof`, `contDiffOn_qOf_Eof`,
`decay_qOf_Eof`), so each of those lemmas closes with one `exact`.
-/

open scoped ContDiff

namespace EinsteinSmallDiameter.AHClassical

/-- Block A's `kOf` is block B's `kOfB`. -/
theorem ellBridge_kOf_eq : kOf = kOfB := rfl

/-- Block A's `qOf` is block B's `qT`. -/
theorem ellBridge_qOf_eq : qOf = qT := rfl

/-- Block A's `Eof` is block B's `ET`. -/
theorem ellBridge_Eof_eq : Eof = ET := rfl

/-- Lemma B1 of `CoeffLeaves`. -/
theorem ellBridge_kOf_spec {t : ℝ} (ht : Real.pi < t) :
    0 < kOf t ∧ kOf t < 1 ∧ 2 * ellipticK (kOf t) = t := by
  rw [ellBridge_kOf_eq]
  exact ⟨(kOfB_mem ht).1, (kOfB_mem ht).2, two_mul_ellipticK_kOf ht⟩

/-- Lemma B2 of `CoeffLeaves`. -/
theorem ellBridge_coeff_ineq {t : ℝ} (ht : Real.pi < t) :
    0 < qOf t ∧ qOf t < 1 ∧ 0 < Eof t ∧ 0 < t - 2 * Eof t ∧ 0 < 2 * Eof t - qOf t * t := by
  rw [ellBridge_qOf_eq, ellBridge_Eof_eq]
  exact ⟨qT_pos ht, qT_lt_one ht, ET_pos ht, t_sub_two_ET_pos ht, two_ET_sub_qT_mul_pos ht⟩

/-- Lemma B3 of `CoeffLeaves`. -/
theorem ellBridge_hasDerivAt_qOf_Eof {t : ℝ} (ht : Real.pi < t) :
    HasDerivAt qOf (-(1 - qOf t) * qOf t / (Eof t - qOf t * t / 2)) t ∧
      HasDerivAt Eof (qOf t * (Eof t - t / 2) / (2 * (Eof t - qOf t * t / 2))) t := by
  rw [ellBridge_qOf_eq, ellBridge_Eof_eq]
  exact ⟨qT_hasDerivAt ht, ET_hasDerivAt ht⟩

/-- Lemma B4 of `CoeffLeaves`. -/
theorem ellBridge_contDiffOn_qOf_Eof :
    ContDiffOn ℝ ∞ qOf (Set.Ioi Real.pi) ∧ ContDiffOn ℝ ∞ Eof (Set.Ioi Real.pi) := by
  rw [ellBridge_qOf_eq, ellBridge_Eof_eq]
  exact ⟨qT_contDiffOn, ET_contDiffOn⟩

/-- Lemma B5 of `CoeffLeaves`. -/
theorem ellBridge_decay_qOf_Eof (n : ℕ) :
    ∃ (C : ℝ) (N : ℕ), ∀ t : ℝ, 4 ≤ t →
      |iteratedDeriv n qOf t| + |iteratedDeriv n (fun s ↦ Eof s - 1) t| ≤
        C * (1 + t) ^ N * Real.exp (-t) := by
  rw [ellBridge_qOf_eq, ellBridge_Eof_eq]
  exact qT_ET_decay n

end EinsteinSmallDiameter.AHClassical
