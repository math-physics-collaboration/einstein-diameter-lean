import EinsteinSmallDiameter.Approx.ExtGammaCoreAux11

/-!
# X3: `phi1_TN_close` (assembly)

`ghReadW (m̃(φ₁^TN − endCore^*φ₁)) = −(m̃ g_s) • QS c (1/8) (Yend μ₁ − tn1 1) (Yend μ₂ − tn1 2) (Yend Ψ − tn3)`
(`read_phi1_tn`, `reading_phi1X_end`, bridge `ghReadW (endCorePull ·) = s⁻³ chartReading`), and `QS` is linear; the three differences have
`JB 3` bound `≤ Kδ` (Aux10, Aux11) while `m̃ g_s = (π/5) ε²` and `|τ₀| r_c ε = (π/20) ε²`.
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace X3e

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EGM9 EndDefs

local notation "𝓘₄" => 𝓘(ℝ, E4)
local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem wedge_sub_left' {k l : ℕ} (a a' : Alt k) (b : Alt l) :
    ContinuousAlternatingMap.wedge (a - a') b =
      ContinuousAlternatingMap.wedge a b - ContinuousAlternatingMap.wedge a' b := by
  have : a - a' = a + (-1 : ℝ) • a' := by module
  rw [this, ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_smul_left]
  module

theorem QS_sub (c ρ' : ℝ) (M1 M2 N1 N2 : E7 → Alt 1) (Ps Qs : E7 → Alt 3) (p : E7) :
    QS c ρ' (fun q ↦ M1 q - N1 q) (fun q ↦ M2 q - N2 q) (fun q ↦ Ps q - Qs q) p =
      QS c ρ' M1 M2 Ps p - QS c ρ' N1 N2 Qs p := by
  unfold QS
  simp only [wedge_sub_left']
  module

/-- the ambient pull-back by `endCore` read in the unwrapped chart is the chart reading in `endChartU`. -/
theorem bridge_amb (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {k : ℕ} (om : TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ k) {v : E7}
    (hv : v ∈ ball (0 : E7) 1) :
    ghReadW P n₀ north x₀ ψ₀ s (fun w : W ↦ endCorePull AH om w) v =
      s⁻¹ ^ k • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) om v := by
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  have hR : AH.R₁ < sqNorm (ghChartW P n₀ north x₀ ψ₀ s v).2 := by
    have := (ghF_sqNorm_bounds P AH north x₀ ψ₀ s hi h hw.le).1
    have hR := AH.two_lt_R₁
    have hr := h.2.1
    show AH.R₁ < sqNorm (ghF P north x₀ ψ₀ s (wProj v))
    linarith
  have hmd : MDifferentiableAt 𝓘(ℝ, W) 𝓘₇ (endCore AH) (ghChartW P n₀ north x₀ ψ₀ s v) :=
    (endCore_contMDiffAt_X1 AH _ hR).mdifferentiableAt (by simp)
  have hdiff := ghChartW_diffAt_X1 P AH n₀ north x₀ ψ₀ s hi h v hv
  have hchain : mfderiv 𝓘₇ 𝓘₇ (endChartU P AH n₀ north x₀ ψ₀ s) v =
      (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) (ghChartW P n₀ north x₀ ψ₀ s v)).comp
        (fderiv ℝ (ghChartW P n₀ north x₀ ψ₀ s) v) := by
    rw [endChartU_eq_comp_X1]
    have := mfderiv_comp (I := 𝓘₇) (I' := 𝓘(ℝ, W)) (I'' := 𝓘₇) v hmd hdiff.mdifferentiableAt
    rw [Function.comp_def] at this
    rw [this, mfderiv_eq_fderiv]
    rfl
  unfold ghReadW chartReading endCorePull
  rw [hchain]
  rfl

theorem two_sub {α : Type*} [AddCommGroup α] (a b : α) : a - b = a + (-1 : ℤ) • b := by simp [sub_eq_add_neg]

/-- main statement for a fixed Atiyah–Hitchin datum. -/
theorem phi1_TN_close_main (AH : AtiyahHitchinData) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ),
      P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → GHPt P AH north x₀ s (2 * Scales.rc P) → R₀ ≤ ‖x₀‖ →
      Scales.rc P / 2 ≤ P.gs * ‖x₀‖ →
      EndReadU P n₀ north x₀ ψ₀ s (k := 3)
        (fun w ↦ Scales.mt P • (endPhi1With P endPsiL w.1 w.2 - endCorePull AH (phi1X P AH) w)) 3
        (|Scales.τ₀ P| * Scales.rc P * Scales.ε P) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := jb_QS (1 / 64) (1 / 8) 1 1 (by norm_num) (by norm_num) zero_le_one zero_le_one
  obtain ⟨K1, hK10, hK1⟩ := jb_d1_small AH
  obtain ⟨K3, hK30, hK3⟩ := jb_d3_small AH
  set Kc : ℝ := K1 + K3 + 1 with hKc
  have hKc0 : 0 < Kc := by positivity
  set δ : ℝ := min 1 (1 / ((24 * C₁ + 1) * Kc)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ 1 / ((24 * C₁ + 1) * Kc) := min_le_right _ _
  obtain ⟨R₁, hR11, hR1⟩ := hK1 δ hδ0
  obtain ⟨R₃, hR31, hR3⟩ := hK3 δ hδ0 hδ1
  refine ⟨max R₁ R₃, le_max_of_le_left hR11, fun P n₀ north x₀ ψ₀ s hgs h hr hlow ↦ ?_⟩
  have hrr1 : R₁ ≤ ‖x₀‖ := (le_max_left _ _).trans hr
  have hrr3 : R₃ ≤ ‖x₀‖ := (le_max_right _ _).trans hr
  have hs := h.1
  have hc := end_c_bound P AH north x₀ s h
  have hmt := mt_nonneg' P
  have hgs0 := P.gs_pos
  have hLT := P.LT_pos
  set δ' : ℝ := Kc * δ with hδ'
  have hδ'0 : 0 < δ' := by positivity
  set D1 : Fin 3 → E7 → Alt 1 := fun i q ↦ Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH i).val q -
    tn1 P n₀ north x₀ ψ₀ s i q with hD1
  set D3 : E7 → Alt 3 := fun q ↦ Yend P AH north x₀ ψ₀ s (psiY AH) q - tn3 P n₀ north x₀ ψ₀ s q with hD3
  have hJ1 : ∀ i, JB 3 (ball (0 : E7) 1) (D1 i) (K1 * δ) := fun i ↦ hR1 P n₀ north x₀ ψ₀ s _ h hrr1 i
  have hJ3 : JB 3 (ball (0 : E7) 1) D3 (K3 * δ) := hR3 P n₀ north x₀ ψ₀ s _ h hrr3
  have hn1 : ∀ i, JB 3 (ball (0 : E7) 1) (fun q ↦ δ'⁻¹ • D1 i q) 1 := fun i ↦ by
    refine ((hJ1 i).smul_const isOpen_ball δ'⁻¹).mono le_rfl ?_
    rw [abs_of_pos (inv_pos.2 hδ'0), hδ']
    have : K1 * δ ≤ Kc * δ := by rw [hKc]; nlinarith
    calc (Kc * δ)⁻¹ * (K1 * δ) ≤ (Kc * δ)⁻¹ * (Kc * δ) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hn3 : JB 3 (ball (0 : E7) 1) (fun q ↦ δ'⁻¹ • D3 q) 1 := by
    refine (hJ3.smul_const isOpen_ball δ'⁻¹).mono le_rfl ?_
    rw [abs_of_pos (inv_pos.2 hδ'0), hδ']
    have : K3 * δ ≤ Kc * δ := by rw [hKc]; nlinarith
    calc (Kc * δ)⁻¹ * (K3 * δ) ≤ (Kc * δ)⁻¹ * (Kc * δ) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hQ := hC₁ (s * P.LT / (P.L2 * P.L3)) (1 / 8) _ _ _ (hc.trans (by norm_num)) (by norm_num) (hn1 1) (hn1 2) hn3
  have hQ' := hQ.smul_const isOpen_ball δ'
  -- the reading
  have hread : ∀ v ∈ ball (0 : E7) 1,
      ghReadW P n₀ north x₀ ψ₀ s (fun w ↦ Scales.mt P • (endPhi1With P endPsiL w.1 w.2 - endCorePull AH (phi1X P AH) w)) v =
        (-(Scales.mt P * P.gs)) • (δ' • QS (s * P.LT / (P.L2 * P.L3)) (1 / 8) (fun q ↦ δ'⁻¹ • D1 1 q)
          (fun q ↦ δ'⁻¹ • D1 2 q) (fun q ↦ δ'⁻¹ • D3 q) v) := by
    intro v hv
    have e1 : ghReadW P n₀ north x₀ ψ₀ s (fun w ↦ Scales.mt P • (endPhi1With P endPsiL w.1 w.2 -
        endCorePull AH (phi1X P AH) w)) v =
        ghReadW P n₀ north x₀ ψ₀ s (fun w : W ↦ Scales.mt P • endPhi1With P endPsiL w.1 w.2) v -
          ghReadW P n₀ north x₀ ψ₀ s (fun w : W ↦ Scales.mt P • endCorePull AH (phi1X P AH) w) v := by
      unfold ghReadW
      beta_reduce
      ext u
      simp [smul_sub, mul_sub]
    have e2 : ghReadW P n₀ north x₀ ψ₀ s (fun w : W ↦ Scales.mt P • endCorePull AH (phi1X P AH) w) v =
        s⁻¹ ^ 3 • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (Scales.mt P • phi1X P AH) v := by
      rw [← bridge_amb P AH n₀ north x₀ ψ₀ s (2 * Scales.rc P) h (Scales.mt P • phi1X P AH) hv]
      rfl
    rw [e1, e2, read_phi1_tn P AH n₀ north x₀ ψ₀ s _ h hv, reading_phi1X_end P AH n₀ north x₀ ψ₀ s _ h hv]
    have hcancel : (-(Scales.mt P * P.gs) * δ') * δ'⁻¹ = -(Scales.mt P * P.gs) := by field_simp
    rw [QS_smul, smul_smul, smul_smul, hcancel]
    have hqs : QS (s * P.LT / (P.L2 * P.L3)) (1 / 8) (D1 1) (D1 2) D3 v =
        QS (s * P.LT / (P.L2 * P.L3)) (1 / 8) (fun q ↦ Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH 1).val q)
          (fun q ↦ Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH 2).val q)
          (fun q ↦ Yend P AH north x₀ ψ₀ s (psiY AH) q) v -
        QS (s * P.LT / (P.L2 * P.L3)) (1 / 8) (tn1 P n₀ north x₀ ψ₀ s 1) (tn1 P n₀ north x₀ ψ₀ s 2)
          (tn3 P n₀ north x₀ ψ₀ s) v :=
      QS_sub _ _ _ _ _ _ _ _ _
    rw [hqs]
    module
  have he : |Scales.τ₀ P| * Scales.rc P * Scales.ε P = Real.pi / 20 * Scales.ε P ^ 2 := by
    have h1 : |Scales.τ₀ P| = 2 * Scales.mt P := by
      unfold Scales.τ₀
      rw [abs_of_nonpos (by linarith)]; ring
    rw [h1]
    unfold Scales.rc Scales.ε
    have h2 : Scales.mt P * P.LT ^ 2 = Real.pi * P.gs / 5 := by
      rw [hgs]; field_simp
    field_simp
    nlinarith [h2]
  have hmg : Scales.mt P * P.gs = Real.pi / 5 * Scales.ε P ^ 2 := by
    unfold Scales.ε
    have h2 : Scales.mt P * P.LT ^ 2 = Real.pi * P.gs / 5 := by
      rw [hgs]; field_simp
    rw [div_pow]
    field_simp
    nlinarith [h2]
  have hpi := Real.pi_pos
  have hmg0 : 0 ≤ Scales.mt P * P.gs := by positivity
  set B : ℝ := |-(Scales.mt P * P.gs)| * (|δ'| * C₁) with hB
  have hB0 : 0 ≤ B := by positivity
  have hF : JB 3 (ball (0 : E7) 1) (fun v ↦ (-(Scales.mt P * P.gs)) • (δ' • QS (s * P.LT / (P.L2 * P.L3)) (1 / 8)
      (fun q ↦ δ'⁻¹ • D1 1 q) (fun q ↦ δ'⁻¹ • D1 2 q) (fun q ↦ δ'⁻¹ • D3 q) v)) B :=
    hQ'.smul_const isOpen_ball (-(Scales.mt P * P.gs))
  refine endReadU_of_JB P n₀ north x₀ ψ₀ s _ _ B _ hB0 ?_ hread hF
  rw [he, hB, abs_neg, abs_of_nonneg hmg0, abs_of_pos hδ'0, hmg]
  have hε2 : 0 ≤ Scales.ε P ^ 2 := sq_nonneg _
  have hδb : 24 * (δ' * C₁) ≤ 1 := by
    have h1 : δ' ≤ 1 / (24 * C₁ + 1) := by
      rw [hδ']
      calc Kc * δ ≤ Kc * (1 / ((24 * C₁ + 1) * Kc)) := mul_le_mul_of_nonneg_left hδ2 hKc0.le
        _ = 1 / (24 * C₁ + 1) := by field_simp
    have h2 : δ' * C₁ ≤ C₁ / (24 * C₁ + 1) := by
      calc δ' * C₁ ≤ 1 / (24 * C₁ + 1) * C₁ := mul_le_mul_of_nonneg_right h1 hC₁0
        _ = C₁ / (24 * C₁ + 1) := by ring
    have h3 : 24 * (C₁ / (24 * C₁ + 1)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one (by positivity)]; linarith
    linarith
  have : 0 ≤ Real.pi / 5 * Scales.ε P ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hδb this]

end X3e

open Construction Existence Nil AHEndModel Models
open EndDefs

/-- **`phi1_TN_close`** (`ExtGammaLeaves.lean`), with the shell hypothesis `ShellGH` unfolded. -/
theorem phi1_TN_close_X3 {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ),
      GHPt (Is N).P (Is N).AH north x₀ s (2 * Scales.rc (Is N).P) →
      Scales.rc (Is N).P / 2 ≤ (Is N).P.gs * ‖x₀‖ →
      EndReadU (Is N).P n₀ north x₀ ψ₀ s (k := 3)
        (fun w ↦ Scales.mt (Is N).P • (EndDefs.endPhi1With (Is N).P EndDefs.endPsiL w.1 w.2 -
          EndDefs.endCorePull (Is N).AH (phi1X (Is N).P (Is N).AH) w)) 3
        (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * Scales.ε (Is N).P) := by
  obtain ⟨R₀, hR1, hmain⟩ := X3e.phi1_TN_close_main (Is 0).AH
  refine ⟨⌈8 * R₀⌉₊, fun N hN n₀ north x₀ ψ₀ s h hlo ↦ ?_⟩
  have hrY : R₀ ≤ ‖x₀‖ := by
    have h1 := matching_r_lower hI N ‖x₀‖ hlo
    have h8 : 8 * R₀ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    linarith
  have key : ∀ (AH : AtiyahHitchinData), AH = (Is 0).AH → GHPt (Is N).P AH north x₀ s (2 * Scales.rc (Is N).P) →
      EndReadU (Is N).P n₀ north x₀ ψ₀ s (k := 3)
        (fun w ↦ Scales.mt (Is N).P • (EndDefs.endPhi1With (Is N).P EndDefs.endPsiL w.1 w.2 -
          EndDefs.endCorePull AH (phi1X (Is N).P AH) w)) 3
        (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * Scales.ε (Is N).P) := by
    intro AH hAH
    subst hAH
    intro h'
    exact hmain (Is N).P n₀ north x₀ ψ₀ s (hI.gs_eq N) h' hrY hlo
  exact key (Is N).AH (hY N) h

end Approx
end EinsteinSmallDiameter
