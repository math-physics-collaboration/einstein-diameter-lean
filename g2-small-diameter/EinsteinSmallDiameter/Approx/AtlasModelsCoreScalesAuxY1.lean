import EinsteinSmallDiameter.Approx.AtlasEndRawAux13
import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd15

/-!
# `exists_goodChartY`, helper 1: the reading of the metric `g_Y` in the unwrapped end chart

`κ⁻² g_Y(D fEndG e_a, D fEndG e_b) = Main^g_{ab} + Q^g_{ab}` on the unit ball of `E4`, with the model part
`Main^g = V ∑_j δ_{a,j+1} δ_{b,j+1} + V⁻¹ θ̂_a θ̂_b` and the exponentially small part
`Q^g = ∑_{cd} (E^P_{cd} ∘ ghF) G_{ca} G_{db}` (`E^P = pullMetric − g_TN`); `jb_SgabG`: `JB 3` jets on the unit ball,
bounded by a constant depending on `AH` only (analogue of `jb_SabG` for the triple `W_j`).
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- the model part of the metric reading. -/
noncomputable def MaingabG (P : Params) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (a b : Fin 4) (w : E4) : ℝ :=
  Vfun (ghF P north x₀ ψ₀ s w) * (∑ j : Fin 3, (if a = j.succ then (1 : ℝ) else 0) * (if b = j.succ then 1 else 0)) +
    (Vfun (ghF P north x₀ ψ₀ s w))⁻¹ * (thHatG north (x₀ + ghκ P s • ghX3 w) a * thHatG north (x₀ + ghκ P s • ghX3 w) b)

/-- the exponentially small part of the metric reading. -/
noncomputable def QgabG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ)
    (a b : Fin 4) (w : E4) : ℝ :=
  ∑ c : Fin 4, ∑ d : Fin 4, EPcd AH c d (ghF P north x₀ ψ₀ s w) * GcaG P north x₀ ψ₀ s c a w *
    GcaG P north x₀ ψ₀ s d b w

theorem main_gabG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (a b : Fin 4) :
    (ghκ P s)⁻¹ ^ 2 * gTN (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4G a))
        (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4G b)) = MaingabG P north x₀ ψ₀ s a b w := by
  have hκ := (ghκ_posG P h.1).ne'
  unfold gTN MaingabG
  simp only [ghF_dx_basisG P AH north x₀ ψ₀ s hi h hw a, ghF_dx_basisG P AH north x₀ ψ₀ s hi h hw b,
    ghF_theta_hatG P AH north x₀ ψ₀ s hi h hw a, ghF_theta_hatG P AH north x₀ ψ₀ s hi h hw b]
  have e : ∑ j : Fin 3, (ghκ P s * (if a = j.succ then (1 : ℝ) else 0)) * (ghκ P s * (if b = j.succ then 1 else 0)) =
      ghκ P s ^ 2 * ∑ j : Fin 3, (if a = j.succ then (1 : ℝ) else 0) * (if b = j.succ then 1 else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [e]
  field_simp

/-- **model + error**: the scaled reading of the metric on the basis of `E4`. -/
theorem Sgab_eqG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (a b : Fin 4) :
    (ghκ P s)⁻¹ ^ 2 * @inner ℝ (TangentSpace 𝓘₄ (fEndG P AH north x₀ ψ₀ s w)) _
        (mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) w (e4G a)) (mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) w (e4G b)) =
      MaingabG P north x₀ ψ₀ s a b w + QgabG P AH north x₀ ψ₀ s a b w := by
  have hκ := (ghκ_posG P h.1).ne'
  rw [fEnd_mfderiv_wG P AH north x₀ ψ₀ s hi h hw]
  set z := ghF P north x₀ ψ₀ s w with hz
  set Da := _root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4G a) with hDa
  set Db := _root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4G b) with hDb
  show (ghκ P s)⁻¹ ^ 2 * @inner ℝ (TangentSpace 𝓘₄ (AH.endMap z)) _ (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z Da)
    (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z Db) = _
  rw [Pz_split AH z Da Db, mul_add, main_gabG P AH north x₀ ψ₀ s hi h hw a b]
  congr 1
  unfold QgabG GcaG
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

theorem jb_EPcd_compG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {Cg B : ℝ}
    (hCg : ∀ k : ℕ, k ≤ 4 → ∀ w : E4, ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (ghF P north x₀ ψ₀ s) w‖ ≤ Cg * ghκ P s ^ k * ‖x₀‖ ^ (1 / 2 : ℝ)) (hC0 : 0 ≤ Cg)
    (hB0 : 0 ≤ B) (hB : ∀ (c d : Fin 4), ∀ k ≤ 3, ∀ z : C2,
      AH.R₁ < sqNorm z → ‖iteratedFDeriv ℝ k (EPcd AH c d) z‖ ≤ B * Real.exp (-AH.c * sqNorm z))
    (c d : Fin 4) :
    JB 3 (ball (0 : E4) 1) (fun w ↦ EPcd AH c d (ghF P north x₀ ψ₀ s w))
      ((Nat.factorial 3 : ℝ) * (B * Real.exp (-AH.c * (7 / 8 * ‖x₀‖))) *
        (max (Cg * (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ)) 1) ^ 3) := by
  have hR := AH.two_lt_R₁
  have hr := h.2.1
  have hopen : IsOpen {z : C2 | AH.R₁ < sqNorm z} := isOpen_lt continuous_const sqNorm_cont
  have hmaps : Set.MapsTo (ghF P north x₀ ψ₀ s) (ball (0 : E4) 1) {z : C2 | AH.R₁ < sqNorm z} := by
    intro w hw
    have := (ghF_sqNorm_boundsG P AH north x₀ ψ₀ s hi h (by simpa using (mem_ball_zero_iff.1 hw).le)).1
    exact (by linarith : AH.R₁ < sqNorm (ghF P north x₀ ψ₀ s w))
  have hexp : ∀ w ∈ ball (0 : E4) 1, ∀ k ≤ 3,
      ‖iteratedFDeriv ℝ k (EPcd AH c d) (ghF P north x₀ ψ₀ s w)‖ ≤ B * Real.exp (-AH.c * (7 / 8 * ‖x₀‖)) := by
    intro w hw k hk
    have hw1 : ‖w‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hw).le
    have ht := (ghF_sqNorm_boundsG P AH north x₀ ψ₀ s hi h hw1).1
    refine (hB c d k hk _ (hmaps hw)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hB0
    apply Real.exp_le_exp.2
    have := AH.c_pos
    nlinarith
  exact JB.comp (n := 3) isOpen_ball hopen (EPcd_smooth AH c d) (jb_ghFG P AH north x₀ ψ₀ s hi h hCg hC0) hmaps
    (mul_nonneg hB0 (Real.exp_pos _).le) hexp

set_option synthInstance.maxHeartbeats 400000 in
theorem jb_Qgab_universalG (AH : AtiyahHitchinData) : ∃ CQ : ℝ, 0 ≤ CQ ∧ ∀ (P : Params) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtG P AH north x₀ s hi → ∀ (a b : Fin 4),
      JB 3 (ball (0 : E4) 1) (QgabG P AH north x₀ ψ₀ s a b) CQ := by
  obtain ⟨Cg, hC0, hCg⟩ := ghF_iteratedFDeriv_leG
  obtain ⟨B, hB0, hB⟩ := EPcd_exp AH
  set Lm : Fin 4 → Fin 4 → ℝ := fun c a ↦
    ‖((ucoordCLM c).comp (ContinuousLinearMap.apply ℝ C2 (e4G a)) : (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖ with hLm
  set LL : ℝ := ∑ c : Fin 4, ∑ a : Fin 4, Lm c a with hLL
  have hLm0 : ∀ c a, 0 ≤ Lm c a := fun c a ↦ by rw [hLm]; exact ContinuousLinearMap.opNorm_nonneg _
  have hLL0 : 0 ≤ LL := Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun a _ ↦ hLm0 c a
  have hLmle : ∀ c a, Lm c a ≤ LL := fun c a ↦ by
    have h1 : Lm c a ≤ ∑ a', Lm c a' :=
      Finset.single_le_sum (f := fun a' ↦ Lm c a') (fun a' _ ↦ hLm0 c a') (Finset.mem_univ a)
    have h2 : ∑ a', Lm c a' ≤ ∑ c', ∑ a', Lm c' a' :=
      Finset.single_le_sum (f := fun c' ↦ ∑ a', Lm c' a') (fun c' _ ↦ Finset.sum_nonneg fun a' _ ↦ hLm0 c' a')
        (Finset.mem_univ c)
    linarith
  obtain ⟨K0, hK0, hK⟩ := error_universalG Cg B AH.c LL hC0 hB0 AH.c_pos hLL0
  set BM : ℝ := ‖ContinuousLinearMap.mul ℝ ℝ‖ with hBM
  refine ⟨1024 * BM ^ 2 * K0, by positivity, fun P north x₀ ψ₀ s hi h a b ↦ ?_⟩
  have hR := AH.two_lt_R₁
  have hr1 : 1 ≤ ‖x₀‖ := by have := h.2.1; linarith
  have hκ := ghκ_posG P h.1
  have hCg' := hCg P AH north x₀ ψ₀ s hi h
  have hKK := hK ‖x₀‖ (ghκ P s) hr1 hκ (ghκ_leG P AH north x₀ s hi h)
  set ρ := ‖x₀‖ ^ (1 / 2 : ℝ) with hρ
  set M := (max 1 (ghκ P s)) ^ 3 with hM
  set cE := (Nat.factorial 3 : ℝ) * (B * Real.exp (-AH.c * (7 / 8 * ‖x₀‖))) * (max (Cg * M * ρ) 1) ^ 3 with hcE
  set G := LL * Cg * M * ρ with hG
  have hρ0 : 0 ≤ ρ := by positivity
  have hM0 : 0 ≤ M := by positivity
  have hcE0 : 0 ≤ cE := by positivity
  have hG0 : 0 ≤ G := by positivity
  have hterm : ∀ c d : Fin 4, JB 3 (ball (0 : E4) 1)
      (fun w ↦ EPcd AH c d (ghF P north x₀ ψ₀ s w) * GcaG P north x₀ ψ₀ s c a w * GcaG P north x₀ ψ₀ s d b w)
      (BM * 2 ^ 3 * (BM * 2 ^ 3 * cE * G) * G) := by
    intro c d
    have hE := jb_EPcd_compG P AH north x₀ ψ₀ s hi h hCg' hC0 hB0 hB c d
    have hGl : ∀ c a, Lm c a * Cg * M * ρ ≤ G := fun c a ↦ by
      have := hLmle c a
      calc Lm c a * Cg * M * ρ ≤ LL * Cg * M * ρ := by gcongr
        _ = G := rfl
    have hG1 := (jb_GcaG P AH north x₀ ψ₀ s hi h hCg' hC0 c a).mono le_rfl (hGl c a)
    have hG2 := (jb_GcaG P AH north x₀ ψ₀ s hi h hCg' hC0 d b).mono le_rfl (hGl d b)
    have p1 := JB.bilin (n := 3) isOpen_ball hcE0 hG0 (ContinuousLinearMap.mul ℝ ℝ) hE hG1
    have p2 := JB.bilin (n := 3) isOpen_ball (by positivity) hG0 (ContinuousLinearMap.mul ℝ ℝ) p1 hG2
    refine p2.congr isOpen_ball (fun w _ ↦ ?_)
    simp only [ContinuousLinearMap.mul_apply']
  have hsum := jb_finset_sumG isOpen_ball (Finset.univ : Finset (Fin 4))
    (fun c w ↦ ∑ d : Fin 4, EPcd AH c d (ghF P north x₀ ψ₀ s w) * GcaG P north x₀ ψ₀ s c a w *
      GcaG P north x₀ ψ₀ s d b w) (fun _ ↦ ∑ _d : Fin 4, BM * 2 ^ 3 * (BM * 2 ^ 3 * cE * G) * G)
    (fun c _ ↦ jb_finset_sumG isOpen_ball (Finset.univ : Finset (Fin 4)) _ (fun _ ↦ BM * 2 ^ 3 * (BM * 2 ^ 3 * cE * G) * G)
      (fun d _ ↦ hterm c d))
  refine (hsum.mono le_rfl ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have hBM0 : 0 ≤ BM := by rw [hBM]; exact ContinuousLinearMap.opNorm_nonneg _
  have : cE * G ^ 2 ≤ K0 := hKK
  nlinarith [mul_nonneg (mul_nonneg hBM0 hBM0) (sub_nonneg.2 this)]

/-- `V⁻¹` has bounded jets along the chart (`V ∈ [1/12, 1]`). -/
theorem jb_Vinv_chartG : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtG P AH north x₀ s hi →
      JB 3 (ball (0 : E4) 1) (fun w ↦ (Vfun (ghF P north x₀ ψ₀ s w))⁻¹) C := by
  obtain ⟨CV, hCV0, hCV⟩ := jb_Vfun_chartG
  have hinv : ContDiffOn ℝ 3 (fun t : ℝ ↦ t⁻¹) (Set.Ioi (1 / 24 : ℝ)) := fun t ht ↦
    ((contDiffAt_inv ℝ (show t ≠ 0 by have : (1 / 24 : ℝ) < t := ht; linarith))).contDiffWithinAt
  obtain ⟨C0, hC00, hC0⟩ := exists_jet_bound (n := 3) isOpen_Ioi hinv (isCompact_Icc (a := (1 / 12 : ℝ)) (b := 1))
    (fun t ht ↦ by have : (1 / 12 : ℝ) ≤ t := ht.1; show (1 / 24 : ℝ) < t; linarith)
  refine ⟨(Nat.factorial 3 : ℝ) * C0 * (max CV 1) ^ 3, by positivity, fun P AH north x₀ ψ₀ s hi h ↦ ?_⟩
  have hR := AH.two_lt_R₁
  have hr := h.2.1
  have hV : ∀ w ∈ ball (0 : E4) 1, 1 / 12 ≤ Vfun (ghF P north x₀ ψ₀ s w) ∧ Vfun (ghF P north x₀ ψ₀ s w) ≤ 1 := by
    intro w hw
    have ht := (ghF_sqNorm_boundsG P AH north x₀ ψ₀ s hi h (by simpa using (mem_ball_zero_iff.1 hw).le)).1
    exact Vfun_boundsG _ (by linarith)
  exact JB.comp (n := 3) isOpen_ball isOpen_Ioi hinv (hCV P AH north x₀ ψ₀ s hi h)
    (fun w hw ↦ by have := (hV w hw).1; show (1 / 24 : ℝ) < Vfun (ghF P north x₀ ψ₀ s w); linarith) hC00
    (fun w hw i hi' ↦ hC0 _ ⟨(hV w hw).1, (hV w hw).2⟩ i hi')

theorem jb_MaingabG : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtG P AH north x₀ s hi → ∀ (a b : Fin 4),
      JB 3 (ball (0 : E4) 1) (MaingabG P north x₀ ψ₀ s a b) C := by
  obtain ⟨Cth, hCth0, hCth⟩ := jb_thHat_chartG
  obtain ⟨CV, hCV0, hCV⟩ := jb_Vfun_chartG
  obtain ⟨CI, hCI0, hCI⟩ := jb_Vinv_chartG
  set BM : ℝ := ‖ContinuousLinearMap.mul ℝ ℝ‖ with hBM
  have hBM0 : 0 ≤ BM := ContinuousLinearMap.opNorm_nonneg _
  refine ⟨CV * 3 + BM * 2 ^ 3 * CI * (BM * 2 ^ 3 * Cth * Cth), by positivity, fun P AH north x₀ ψ₀ s hi h a b ↦ ?_⟩
  have hK : |∑ j : Fin 3, (if a = j.succ then (1 : ℝ) else 0) * (if b = j.succ then 1 else 0)| ≤ 3 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin 3, |(if a = j.succ then (1 : ℝ) else 0) * (if b = j.succ then 1 else 0)| ≤ ∑ _j : Fin 3, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by split_ifs <;> simp
      _ = 3 := by simp
  have h1 := ((hCV P AH north x₀ ψ₀ s hi h).smul_const isOpen_ball
    (∑ j : Fin 3, (if a = j.succ then (1 : ℝ) else 0) * (if b = j.succ then 1 else 0))).mono le_rfl
    (show |∑ j : Fin 3, (if a = j.succ then (1 : ℝ) else 0) * (if b = j.succ then 1 else 0)| * CV ≤ CV * 3 by
      nlinarith)
  have ha := hCth P AH north x₀ ψ₀ s hi h a
  have hb := hCth P AH north x₀ ψ₀ s hi h b
  have hab := JB.bilin (n := 3) isOpen_ball hCth0 hCth0 (ContinuousLinearMap.mul ℝ ℝ) ha hb
  have hiv := hCI P AH north x₀ ψ₀ s hi h
  have h2 := JB.bilin (n := 3) isOpen_ball hCI0 (by positivity) (ContinuousLinearMap.mul ℝ ℝ) hiv hab
  have h3 := h1.add isOpen_ball h2
  refine (h3.congr isOpen_ball (fun w _ ↦ ?_)).mono le_rfl (le_of_eq (by ring))
  simp only [MaingabG, smul_eq_mul, ContinuousLinearMap.mul_apply']
  ring

/-- **The scaled reading of the metric in the end chart has bounded jets** (analogue of `jb_SabG`). -/
theorem jb_SgabG (AH : AtiyahHitchinData) : ∃ CS : ℝ, 0 ≤ CS ∧ ∀ (P : Params) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtG P AH north x₀ s hi → ∀ (a b : Fin 4),
      JB 3 (ball (0 : E4) 1) (fun w ↦ (ghκ P s)⁻¹ ^ 2 * @inner ℝ (TangentSpace 𝓘₄ (fEndG P AH north x₀ ψ₀ s w)) _
        (mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) w (e4G a))
        (mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) w (e4G b))) CS := by
  obtain ⟨CM, hCM0, hCM⟩ := jb_MaingabG
  obtain ⟨CQ, hCQ0, hCQ⟩ := jb_Qgab_universalG AH
  refine ⟨CM + CQ, by positivity, fun P north x₀ ψ₀ s hi h a b ↦ ?_⟩
  have h1 := (hCM P AH north x₀ ψ₀ s hi h a b).add isOpen_ball (hCQ P north x₀ ψ₀ s hi h a b)
  refine h1.congr isOpen_ball (fun w hw ↦ ?_)
  exact (Sgab_eqG P AH north x₀ ψ₀ s hi h (by simpa using hw) a b).symm

/-- The metric lower bound of the end chart on the unit ball of `E4` (copy of `end_metric_lowerG` with the point
in `E4` instead of `wProj p`). -/
theorem end_metric_lower_wG (AH : AtiyahHitchinData) :
    ∃ m : ℝ, 0 < m ∧ ∀ (P : Params) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ), GHPtG P AH north x₀ s hi →
      ∀ w : E4, ‖w‖ < 1 → ∀ u : E4,
        m * ghκ P s ^ 2 * ‖u‖ ^ 2 ≤ ‖(mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) w) u‖ ^ 2 := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := ghF_theta_exG
  obtain ⟨t₁, ht₁4, ht₁⟩ := exists_t1G (AH.C 0) AH.c AH.c_pos
  have hR := AH.two_lt_R₁
  obtain ⟨l, hl, hlow⟩ := pullMetric_lower_compact AH (35 * AH.R₁ / 32) t₁ (by linarith)
  have hK : 0 < 24 * (1 + C₂ ^ 2) := by positivity
  set m := min (1 / (48 * (1 + C₂ ^ 2))) (l / (4608 * t₁ * (1 + C₂ ^ 2))) with hm
  have ht1pos' : 0 < t₁ := by linarith
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  refine ⟨m, hm0, fun P north x₀ ψ₀ s hi h w hw u ↦ ?_⟩
  have hnorm : ‖(mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) w) u‖ ^ 2 =
      normSqP (pullMetric AH.endMap) (ghF P north x₀ ψ₀ s w)
        (fun a ↦ ucoord a (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u)) := by
    rw [fEnd_mfderiv_wG P AH north x₀ ψ₀ s hi h hw]
    exact endMap_norm_sq AH (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u)
  rw [hnorm]
  set z := ghF P north x₀ ψ₀ s w with hz
  set e : C2 := _root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u with he
  have hG := end_gtn_lowerG hC₂ P AH north x₀ ψ₀ s hi h hw u
  rw [← hz, ← he] at hG
  have hbd := ghF_sqNorm_boundsG P AH north x₀ ψ₀ s hi h hw.le
  rw [← hz] at hbd
  have hr2 := h.2.1
  have ht4 : 35 * AH.R₁ / 32 ≤ sqNorm z := by linarith [hbd.1]
  have htpos : 0 < sqNorm z := by linarith
  have hκ2 : 0 ≤ ghκ P s ^ 2 * ‖u‖ ^ 2 := by positivity
  by_cases hbig : t₁ ≤ sqNorm z
  · -- exponentially close to the model
    have hz4 : 4 ≤ sqNorm z := ht₁4.trans hbig
    have hclose := AH.metric_close 0 z (by linarith)
    rw [norm_iteratedFDeriv_zero] at hclose
    have hent : ∀ a b, |pullMetric AH.endMap z a b - GTN z a b| ≤ AH.C 0 * Real.exp (-AH.c * sqNorm z) := by
      intro a b
      have := (norm_le_pi_norm ((pullMetric AH.endMap z - fun a b ↦ gTN z (basis a) (basis b)) a) b).trans
        (norm_le_pi_norm (pullMetric AH.endMap z - fun a b ↦ gTN z (basis a) (basis b)) a)
      have h2 : |pullMetric AH.endMap z a b - GTN z a b| ≤
          ‖pullMetric AH.endMap z - fun a b ↦ gTN z (basis a) (basis b)‖ := by
        simpa [GTN] using this
      exact h2.trans hclose
    have hεt : AH.C 0 * Real.exp (-AH.c * sqNorm z) * sqNorm z ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left (AH.C 0) 0) (Real.exp_pos _).le)
        htpos.le).trans (ht₁ _ hbig)
    have hhalf := metric_ge_half (GTN z) (pullMetric AH.endMap z) (sqNorm z) hz4
      (fun x ↦ QG_lower z hz4 x) _ hent hεt (fun a ↦ ucoord a e)
    have hQ : QF (GTN z) (fun a ↦ ucoord a e) = normSqP GTN z (fun a ↦ ucoord a e) := rfl
    have hQP : QF (pullMetric AH.endMap z) (fun a ↦ ucoord a e) =
        normSqP (pullMetric AH.endMap) z (fun a ↦ ucoord a e) := rfl
    rw [hQ, hQP] at hhalf
    have hm1 : m ≤ 1 / (48 * (1 + C₂ ^ 2)) := min_le_left _ _
    calc m * ghκ P s ^ 2 * ‖u‖ ^ 2 = m * (ghκ P s ^ 2 * ‖u‖ ^ 2) := by ring
      _ ≤ 1 / (48 * (1 + C₂ ^ 2)) * (ghκ P s ^ 2 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_right hm1 hκ2
      _ = (ghκ P s ^ 2 * ‖u‖ ^ 2 / (24 * (1 + C₂ ^ 2))) / 2 := by field_simp; ring
      _ ≤ normSqP GTN z (fun a ↦ ucoord a e) / 2 := by linarith
      _ ≤ _ := hhalf
  · push Not at hbig
    have hz3 : 35 / 16 ≤ sqNorm z := by
      have : 35 * AH.R₁ / 32 ≥ 35 / 16 := by linarith
      linarith
    have hP := hlow z ht4 hbig.le (fun a ↦ ucoord a e)
    have hU := QG_upperG z hz3 (fun a ↦ ucoord a e)
    have ht1pos : 0 < t₁ := by linarith
    have hm2 : m ≤ l / (4608 * t₁ * (1 + C₂ ^ 2)) := min_le_right _ _
    have hGt : normSqP GTN z (fun a ↦ ucoord a e) ≤ 192 * t₁ * AHEndAux.eNorm (fun a ↦ ucoord a e) := by
      refine hU.trans ?_
      have := eNorm_nonneg (fun a ↦ ucoord a e)
      nlinarith
    have hlg : l * normSqP GTN z (fun a ↦ ucoord a e) ≤
        192 * t₁ * normSqP (pullMetric AH.endMap) z (fun a ↦ ucoord a e) := by
      have h1 := mul_le_mul_of_nonneg_left hP (show 0 ≤ 192 * t₁ by positivity)
      have h2 := mul_le_mul_of_nonneg_left hGt hl.le
      nlinarith
    have hlg' : l / (192 * t₁) * normSqP GTN z (fun a ↦ ucoord a e) ≤
        normSqP (pullMetric AH.endMap) z (fun a ↦ ucoord a e) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    calc m * ghκ P s ^ 2 * ‖u‖ ^ 2 = m * (ghκ P s ^ 2 * ‖u‖ ^ 2) := by ring
      _ ≤ l / (4608 * t₁ * (1 + C₂ ^ 2)) * (ghκ P s ^ 2 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_right hm2 hκ2
      _ = l / (192 * t₁) * (ghκ P s ^ 2 * ‖u‖ ^ 2 / (24 * (1 + C₂ ^ 2))) := by field_simp; ring
      _ ≤ l / (192 * t₁) * normSqP GTN z (fun a ↦ ucoord a e) := by
          apply mul_le_mul_of_nonneg_left hG (by positivity)
      _ ≤ _ := hlg'


end Phi1RR2
end Approx
end EinsteinSmallDiameter
