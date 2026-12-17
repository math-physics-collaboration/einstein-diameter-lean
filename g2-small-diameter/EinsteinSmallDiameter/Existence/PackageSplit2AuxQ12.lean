import EinsteinSmallDiameter.Existence.PackageSplit2AuxQ11

/-!
# Helpers of `PackageSplit2.lean`: the quadratic map `N = -τ₀ Q_φ` (lemma `quadratic_N`)

`hq_quadratic_N` is the statement of `quadratic_N`, proved from `hq_diff_norm`, `hq_piK_bound`, `hq_weak` and `S.memY'`.
Constants: `c_δ = min(r₂, r₃)`, `δ' = c_δ/W_δ`, `L_q = 2(2K + K₃) W_δ`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

theorem hq_quadratic_N (H : L2Hyps D α δ) : ∃ C₃ cδ : ℝ, 0 < cδ ∧ ∀ᶠ i in atTop,
    ∀ S : Spaces (D i) (H.G.atlas i) δ (H.κ i), ∃ (N : S.X → S.Y) (δ' : ℝ) (Lq : ℝ≥0),
      N 0 = 0 ∧ cδ / ((D i).Lb / (D i).gs) ^ |δ| ≤ δ' ∧ (Lq : ℝ) ≤ C₃ * ((D i).Lb / (D i).gs) ^ |δ| ∧
      (∀ η, ‖η‖ ≤ δ' → S.toForm4 (N η) = -(D i).τ₀ • (D i).Q (S.toForm η)) ∧
      ∀ η ∈ closedBall (0 : S.X) δ', ∀ η' ∈ closedBall (0 : S.X) δ',
        ‖N η - N η'‖ ≤ Lq / 2 * (‖η‖ + ‖η'‖) * ‖η - η'‖ := by
  obtain ⟨r₂, hr₂, K, hK, hdiff⟩ := hq_diff_norm H
  obtain ⟨r₃, K₃, hr₃, hK₃, hpi⟩ := hq_piK_bound H
  refine ⟨2 * (2 * K + K₃), min r₂ r₃, lt_min hr₂ hr₃, ?_⟩
  filter_upwards [hdiff] with i hi S
  classical
  set W : ℝ := ((D i).Lb / (D i).gs) ^ |δ| with hW
  have hLb : 0 < (D i).Lb := (D i).gs_pos.trans ((D i).gs_lt.trans (D i).LT_lt)
  have hWpos : 0 < W := Real.rpow_pos_of_pos (div_pos hLb (D i).gs_pos) _
  set δ' : ℝ := min r₂ r₃ / W with hδ'
  have hδ'0 : 0 ≤ δ' := by positivity
  have hδ2 : δ' ≤ r₂ / W := div_le_div_of_nonneg_right (min_le_left _ _) hWpos.le
  have hδ3 : δ' ≤ r₃ / W := div_le_div_of_nonneg_right (min_le_right _ _) hWpos.le
  have hf0 : -(D i).τ₀ • (D i).Q (S.toForm (0 : S.X)) = 0 := by
    funext x
    show (-(D i).τ₀) • thetaRem ((D i).φ x) ((S.toForm (0 : S.X)) x) = 0
    rw [map_zero]
    show (-(D i).τ₀) • thetaRem ((D i).φ x) (0 : Alt 3) = 0
    rw [show thetaRem ((D i).φ x) (0 : Alt 3) = 0 from hq_thetaRem_zero _, smul_zero]
  set f : S.X → TauCeti.RoughForm 𝓘₇ (D i).M ℝ 4 := fun η => -(D i).τ₀ • (D i).Q (S.toForm η) with hf
  have hf0' : f 0 = 0 := hf0
  have hex : ∀ η : S.X, ‖η‖ ≤ δ' → ∃ y : S.Y, S.toForm4 y = f η ∧ S.dY y = TauCeti.mextDeriv (f η) := by
    intro η hη
    have hηr : ‖η‖ ≤ r₂ / W := hη.trans hδ2
    have h0 : ‖(0 : S.X)‖ ≤ r₂ / W := by rw [norm_zero]; positivity
    obtain ⟨hpos, hA, hB⟩ := hi S η 0 hηr h0
    have hA2 : (H.G.atlas i).weightedNorm 0 δ 1 (f η - f 0) ≤
        ENNReal.ofReal (K * W * ((‖η‖ + ‖(0 : S.X)‖) * ‖η - 0‖)) := hA
    have hB2 : (H.G.atlas i).weightedNorm 0 δ 1 (TauCeti.mextDeriv (f η) - TauCeti.mextDeriv (f 0)) ≤
        ENNReal.ofReal (|(D i).τ₀| * (K * W * ((‖η‖ + ‖(0 : S.X)‖) * ‖η - 0‖))) := hB
    have hA' : (H.G.atlas i).weightedNorm 0 δ 1 (f η) ≤
        ENNReal.ofReal (K * W * ((‖η‖ + ‖(0 : S.X)‖) * ‖η - 0‖)) := by
      rw [hf0', sub_zero] at hA2; exact hA2
    have hB' : (H.G.atlas i).weightedNorm 0 δ 1 (TauCeti.mextDeriv (f η)) ≤
        ENNReal.ofReal (|(D i).τ₀| * (K * W * ((‖η‖ + ‖(0 : S.X)‖) * ‖η - 0‖))) := by
      rw [hf0', TauCeti.mextDeriv_zero, sub_zero] at hB2; exact hB2
    exact S.memY' (f η) (TauCeti.mextDeriv (f η)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA')
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB') (hq_weak H i S η hpos)
  let N : S.X → S.Y := fun η => if h : ‖η‖ ≤ δ' then Classical.choose (hex η h) else 0
  have hN1 : ∀ η (h : ‖η‖ ≤ δ'), S.toForm4 (N η) = f η := fun η h => by
    simp only [N, dif_pos h]; exact (Classical.choose_spec (hex η h)).1
  have hN2 : ∀ η (h : ‖η‖ ≤ δ'), S.dY (N η) = TauCeti.mextDeriv (f η) := fun η h => by
    simp only [N, dif_pos h]; exact (Classical.choose_spec (hex η h)).2
  have hN0 : N 0 = 0 := by
    have h0 : ‖(0 : S.X)‖ ≤ δ' := by rw [norm_zero]; exact hδ'0
    apply S.inj4
    rw [hN1 0 h0, map_zero]
    exact hf0
  refine ⟨N, δ', ⟨2 * (2 * K + K₃) * W, by positivity⟩, hN0, le_rfl, ?_, fun η hη => hN1 η hη, ?_⟩
  · show 2 * (2 * K + K₃) * W ≤ 2 * (2 * K + K₃) * W
    exact le_rfl
  · intro η hη η' hη'
    rw [mem_closedBall_zero_iff] at hη hη'
    have hηr : ‖η‖ ≤ r₂ / W := hη.trans hδ2
    have hη'r : ‖η'‖ ≤ r₂ / W := hη'.trans hδ2
    have hηr3 : ‖η‖ ≤ r₃ / W := hη.trans hδ3
    have hη'r3 : ‖η'‖ ≤ r₃ / W := hη'.trans hδ3
    obtain ⟨hpos, hA, hB⟩ := hi S η η' hηr hη'r
    have hP := hpi i S η η' hηr3 hη'r3
    set E : ℝ := (‖η‖ + ‖η'‖) * ‖η - η'‖ with hE
    have hE0 : 0 ≤ E := by positivity
    have e1 : S.toForm4 (N η - N η') = f η - f η' := by rw [map_sub, hN1 η hη, hN1 η' hη']
    have e2 : S.dY (N η - N η') = TauCeti.mextDeriv (f η) - TauCeti.mextDeriv (f η') := by
      rw [map_sub, hN2 η hη, hN2 η' hη']
    have e3 : S.πK (N η - N η') = (D i).piK4 (H.κ i) (f η - f η') := by rw [S.πK_eq, e1]
    rw [S.normY, e1, e2, e3]
    have hτpos : 0 < |(D i).τ₀| := abs_pos.2 (D i).τ₀_ne
    have t1 : ((H.G.atlas i).weightedNorm 0 δ 1 (f η - f η')).toReal ≤ K * W * E :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hA
    have t2 : ((H.G.atlas i).weightedNorm 0 δ 1 (TauCeti.mextDeriv (f η) - TauCeti.mextDeriv (f η'))).toReal ≤
        |(D i).τ₀| * (K * W * E) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hB
    have t2' : |(D i).τ₀|⁻¹ * ((H.G.atlas i).weightedNorm 0 δ 1 (TauCeti.mextDeriv (f η) -
        TauCeti.mextDeriv (f η'))).toReal ≤ K * W * E := by
      calc _ ≤ |(D i).τ₀|⁻¹ * (|(D i).τ₀| * (K * W * E)) := mul_le_mul_of_nonneg_left t2 (inv_nonneg.2 hτpos.le)
        _ = K * W * E := by field_simp
    have t3 : ‖(D i).piK4 (H.κ i) (f η - f η')‖ ≤ K₃ * W * E := hP
    show _ ≤ ((⟨2 * (2 * K + K₃) * W, by positivity⟩ : ℝ≥0) : ℝ) / 2 * (‖η‖ + ‖η'‖) * ‖η - η'‖
    simp only [NNReal.coe_mk]
    have : 2 * (2 * K + K₃) * W / 2 * (‖η‖ + ‖η'‖) * ‖η - η'‖ = (2 * K + K₃) * W * E := by
      simp only [hE]; ring
    rw [this]
    nlinarith

end Existence
end EinsteinSmallDiameter
