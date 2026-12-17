import EinsteinSmallDiameter.Approx.ExtGammaCoreAux10

/-!
# X3: the difference of the readings of `Ψ_L` (`Y` against Taub–NUT) is small

Coordinates `−(T_{a;bd} − T_{b;ad} + T_{d;ab})` with `T_{a;bd} = Xerr_a (Mainab_{bd} + Qab_{bd}) + Xmain_a Qab_{bd}`
(`Xi_eq`, `Sab_eq`, `Xmain_eq`, `main_ab`, `psi_expand`), then `jb_Xerr_small`, `jb_Qab_small` (bound `δ/‖x₀‖`) and `jb_Xmain` (bound `C‖x₀‖`).
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace X3e

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EGM9 EndDefs

local notation "𝓘₄" => 𝓘(ℝ, E4)
local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem tn3_coord (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (q : E7) (c : Fin 3 → Fin 7) :
    tn3 P n₀ north x₀ ψ₀ s q (fun j ↦ E7.e (c j)) =
      (ghκ P s)⁻¹ ^ 3 * (-(gTN (ghF P north x₀ ψ₀ s (wProj q)) (CoreCorrectionAux.Xz 0 (ghF P north x₀ ψ₀ s (wProj q)))
          (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c 0)))) *
        WTN 0 (ghF P north x₀ ψ₀ s (wProj q)) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c 1))))
          (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c 2)))) -
        gTN (ghF P north x₀ ψ₀ s (wProj q)) (CoreCorrectionAux.Xz 0 (ghF P north x₀ ψ₀ s (wProj q)))
          (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c 1)))) *
        WTN 0 (ghF P north x₀ ψ₀ s (wProj q)) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c 0))))
          (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c 2)))) +
        gTN (ghF P north x₀ ψ₀ s (wProj q)) (CoreCorrectionAux.Xz 0 (ghF P north x₀ ψ₀ s (wProj q)))
          (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c 2)))) *
        WTN 0 (ghF P north x₀ ψ₀ s (wProj q)) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c 0))))
          (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c 1)))))) := by
  unfold tn3
  have e : (fun j : Fin 3 ↦ Dv P n₀ north x₀ ψ₀ s q (E7.e (c j))) =
      ![Dv P n₀ north x₀ ψ₀ s q (E7.e (c 0)), Dv P n₀ north x₀ ψ₀ s q (E7.e (c 1)), Dv P n₀ north x₀ ψ₀ s q (E7.e (c 2))] := by
    funext j; fin_cases j <;> rfl
  show (ghκ P s)⁻¹ ^ 3 * (endPsiL (ghF P north x₀ ψ₀ s (wProj q))) (fun j ↦ Dv P n₀ north x₀ ψ₀ s q (E7.e (c j))) = _
  rw [e, endPsiL_ap]
  rfl

theorem tn3_coord_zero (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (q : E7) (c : Fin 3 → Fin 7)
    (h : wProj (E7.e (c 0)) = 0 ∨ wProj (E7.e (c 1)) = 0 ∨ wProj (E7.e (c 2)) = 0) :
    tn3 P n₀ north x₀ ψ₀ s q (fun j ↦ E7.e (c j)) = 0 := by
  rw [tn3_coord]
  rcases h with h | h | h <;> rw [h, map_zero] <;>
    simp [gTN_zero_right, WTN_zero_right, WTN_zero_left]

theorem d3_coord_zero (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (q : E7)
    (c : Fin 3 → Fin 7)
    (h : wProj (E7.e (c 0)) = 0 ∨ wProj (E7.e (c 1)) = 0 ∨ wProj (E7.e (c 2)) = 0) :
    (Yend P AH north x₀ ψ₀ s (psiY AH) q - tn3 P n₀ north x₀ ψ₀ s q) (fun j ↦ E7.e (c j)) = 0 := by
  rw [ContinuousAlternatingMap.sub_apply, tn3_coord_zero P n₀ north x₀ ψ₀ s q c h]
  have hY : Yend P AH north x₀ ψ₀ s (psiY AH) q (fun j ↦ E7.e (c j)) = 0 := by
    unfold Yend
    show (ghκ P s)⁻¹ ^ 3 * (psiY AH) (fEnd P AH north x₀ ψ₀ s (wProj q))
      (fun j ↦ (mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q)) (wProj (E7.e (c j)))) = 0
    have hz : ∀ j : Fin 3, wProj (E7.e (c j)) = 0 →
        (psiY AH) (fEnd P AH north x₀ ψ₀ s (wProj q))
          (fun j ↦ (mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q)) (wProj (E7.e (c j)))) = 0 := fun j hj ↦ by
      have := ((psiY AH) (fEnd P AH north x₀ ψ₀ s (wProj q))).map_coord_zero (m :=
        (fun j ↦ mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c j))))) j
        (by
          show mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c j))) = 0
          rw [hj]; exact map_zero _)
      exact this
    rcases h with h | h | h
    · rw [hz 0 h]; simp
    · rw [hz 1 h]; simp
    · rw [hz 2 h]; simp
  rw [hY]; simp

theorem d3_coord (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {q : E7} (hq : q ∈ ball (0 : E7) 1) (c : Fin 3 → Fin 7) (a b d : Fin 4)
    (ha : wProj (E7.e (c 0)) = e4 a) (hb : wProj (E7.e (c 1)) = e4 b) (hd : wProj (E7.e (c 2)) = e4 d) :
    (Yend P AH north x₀ ψ₀ s (psiY AH) q - tn3 P n₀ north x₀ ψ₀ s q) (fun j ↦ E7.e (c j)) =
      -((Xerr P AH north x₀ ψ₀ s a (wProj q) * (Mainab P north x₀ ψ₀ s 0 b d (wProj q) + Qab P AH north x₀ ψ₀ s 0 b d (wProj q)) +
          Xmain P north x₀ ψ₀ s a (wProj q) * Qab P AH north x₀ ψ₀ s 0 b d (wProj q)) -
        (Xerr P AH north x₀ ψ₀ s b (wProj q) * (Mainab P north x₀ ψ₀ s 0 a d (wProj q) + Qab P AH north x₀ ψ₀ s 0 a d (wProj q)) +
          Xmain P north x₀ ψ₀ s b (wProj q) * Qab P AH north x₀ ψ₀ s 0 a d (wProj q)) +
        (Xerr P AH north x₀ ψ₀ s d (wProj q) * (Mainab P north x₀ ψ₀ s 0 a b (wProj q) + Qab P AH north x₀ ψ₀ s 0 a b (wProj q)) +
          Xmain P north x₀ ψ₀ s d (wProj q) * Qab P AH north x₀ ψ₀ s 0 a b (wProj q))) := by
  have hw : ‖wProj q‖ < 1 := (prc_wProj_norm_le q).trans_lt (by simpa using hq)
  have hu : (fun j : Fin 3 ↦ mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (wProj (E7.e (c j)))) =
      ![mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 a), mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 b),
        mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 d)] := by
    funext j; fin_cases j
    · simp [ha]
    · simp [hb]
    · simp [hd]
  have hY : Yend P AH north x₀ ψ₀ s (psiY AH) q (fun j ↦ E7.e (c j)) =
      (ghκ P s)⁻¹ ^ 3 * (psiY AH) (fEnd P AH north x₀ ψ₀ s (wProj q))
        ![mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 a), mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 b),
          mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 d)] := by
    unfold Yend
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
    rw [← hu]
    rfl
  rw [ContinuousAlternatingMap.sub_apply, hY, tn3_coord, ha, hb, hd,
    psi_expand AH (ghκ P s) _ ![mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 a),
      mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 b), mfderiv 𝓘₄ 𝓘₄ (fEnd P AH north x₀ ψ₀ s) (wProj q) (e4 d)]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have xi := fun a ↦ Xi_eq P AH north x₀ ψ₀ s hi h hw a
  have sab := fun a b ↦ Sab_eq P AH north x₀ ψ₀ s hi h hw 0 a b
  have xm := fun a ↦ Xmain_eq P AH north x₀ ψ₀ s hi h hw a
  have mn := fun a b ↦ main_ab P AH north x₀ ψ₀ s hi h hw 0 a b
  have hκ := (ghκ_pos P h.1).ne'
  -- the model side
  have m1 : (ghκ P s)⁻¹ ^ 3 * (-(gTN (ghF P north x₀ ψ₀ s (wProj q)) (CoreCorrectionAux.Xz 0 (ghF P north x₀ ψ₀ s (wProj q)))
          (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (e4 a)) *
        WTN 0 (ghF P north x₀ ψ₀ s (wProj q)) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (e4 b))
          (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (e4 d)) -
        gTN (ghF P north x₀ ψ₀ s (wProj q)) (CoreCorrectionAux.Xz 0 (ghF P north x₀ ψ₀ s (wProj q)))
          (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (e4 b)) *
        WTN 0 (ghF P north x₀ ψ₀ s (wProj q)) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (e4 a))
          (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (e4 d)) +
        gTN (ghF P north x₀ ψ₀ s (wProj q)) (CoreCorrectionAux.Xz 0 (ghF P north x₀ ψ₀ s (wProj q)))
          (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (e4 d)) *
        WTN 0 (ghF P north x₀ ψ₀ s (wProj q)) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (e4 a))
          (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj q) (e4 b)))) =
      -(Xmain P north x₀ ψ₀ s a (wProj q) * Mainab P north x₀ ψ₀ s 0 b d (wProj q) -
        Xmain P north x₀ ψ₀ s b (wProj q) * Mainab P north x₀ ψ₀ s 0 a d (wProj q) +
        Xmain P north x₀ ψ₀ s d (wProj q) * Mainab P north x₀ ψ₀ s 0 a b (wProj q)) := by
    rw [← xm a, ← xm b, ← xm d]
    unfold Mainab
    rw [← mn b d, ← mn a d, ← mn a b]
    field_simp
  rw [m1]
  rw [xi a, xi b, xi d, sab b d, sab a d, sab a b]
  ring

theorem jb_d3_small (AH : AtiyahHitchinData) : ∃ K3 : ℝ, 0 ≤ K3 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → R₀ ≤ ‖x₀‖ →
      JB 3 (ball (0 : E7) 1) (fun q ↦ Yend P AH north x₀ ψ₀ s (psiY AH) q - tn3 P n₀ north x₀ ψ₀ s q) (K3 * δ) := by
  obtain ⟨K, hK0, hKalt⟩ := Phi1RRAux.alt_jb_of_coords 3 3
  obtain ⟨CM, hCM0, hCM⟩ := jb_Mainab
  obtain ⟨CX, hCX0, hCX⟩ := jb_Xmain
  set BM : ℝ := ‖ContinuousLinearMap.mul ℝ ℝ‖ with hBM
  have hBM0 : 0 ≤ BM := by rw [hBM]; exact ContinuousLinearMap.opNorm_nonneg _
  refine ⟨K * (6 * (3 * (BM * 2 ^ 3 * (CM + 1) + BM * 2 ^ 3 * CX))), by positivity, fun δ hδ hδ1 ↦ ?_⟩
  obtain ⟨R₁, hR11, hR1⟩ := jb_Xerr_small AH δ hδ
  obtain ⟨R₂, hR21, hR2⟩ := jb_Qab_small AH δ hδ
  refine ⟨max R₁ R₂, le_max_of_le_left hR11, fun P n₀ north x₀ ψ₀ s hi h hr ↦ ?_⟩
  have hrr1 : R₁ ≤ ‖x₀‖ := (le_max_left _ _).trans hr
  have hrr2 : R₂ ≤ ‖x₀‖ := (le_max_right _ _).trans hr
  have hx1 : 1 ≤ ‖x₀‖ := hR11.trans hrr1
  have hx0 : 0 < ‖x₀‖ := by linarith
  set Bt : ℝ := BM * 2 ^ 3 * δ * (CM + 1) + BM * 2 ^ 3 * CX * δ with hBt
  have hBt0 : 0 ≤ Bt := by positivity
  have hS : ∀ b d : Fin 4, JB 3 (ball (0 : E4) 1)
      (fun w ↦ Mainab P north x₀ ψ₀ s 0 b d w + Qab P AH north x₀ ψ₀ s 0 b d w) (CM + 1) := fun b d ↦ by
    have h1 := (hCM P AH north x₀ ψ₀ s hi h 0 b d).add isOpen_ball (hR2 P north x₀ ψ₀ s hi h hrr2 0 b d)
    refine h1.mono le_rfl ?_
    have : δ / ‖x₀‖ ≤ 1 := by
      rw [div_le_one hx0]; linarith
    linarith
  have hT : ∀ a b d : Fin 4, JB 3 (ball (0 : E4) 1)
      (fun w ↦ Xerr P AH north x₀ ψ₀ s a w * (Mainab P north x₀ ψ₀ s 0 b d w + Qab P AH north x₀ ψ₀ s 0 b d w) +
        Xmain P north x₀ ψ₀ s a w * Qab P AH north x₀ ψ₀ s 0 b d w) Bt := fun a b d ↦ by
    have p1 := jb_mul' hδ.le (by positivity : (0 : ℝ) ≤ CM + 1) (hR1 P north x₀ ψ₀ s hi h hrr1 a) (hS b d)
    have p2 := jb_mul' (by positivity : 0 ≤ CX * ‖x₀‖) (by positivity : 0 ≤ δ / ‖x₀‖)
      (hCX P AH north x₀ ψ₀ s hi h a) (hR2 P north x₀ ψ₀ s hi h hrr2 0 b d)
    refine ((p1.add isOpen_ball p2).mono le_rfl (le_of_eq ?_))
    rw [hBt]
    field_simp
    exact hBM.symm
  have hG : ∀ a b d : Fin 4, JB 3 (ball (0 : E4) 1)
      (fun w ↦ -((Xerr P AH north x₀ ψ₀ s a w * (Mainab P north x₀ ψ₀ s 0 b d w + Qab P AH north x₀ ψ₀ s 0 b d w) +
          Xmain P north x₀ ψ₀ s a w * Qab P AH north x₀ ψ₀ s 0 b d w) -
        (Xerr P AH north x₀ ψ₀ s b w * (Mainab P north x₀ ψ₀ s 0 a d w + Qab P AH north x₀ ψ₀ s 0 a d w) +
          Xmain P north x₀ ψ₀ s b w * Qab P AH north x₀ ψ₀ s 0 a d w) +
        (Xerr P AH north x₀ ψ₀ s d w * (Mainab P north x₀ ψ₀ s 0 a b w + Qab P AH north x₀ ψ₀ s 0 a b w) +
          Xmain P north x₀ ψ₀ s d w * Qab P AH north x₀ ψ₀ s 0 a b w))) (3 * Bt) := fun a b d ↦ by
    have t := (((hT a b d).sub isOpen_ball (hT b a d)).add isOpen_ball (hT d a b)).smul_const isOpen_ball (-1 : ℝ)
    refine (t.mono le_rfl ?_).congr isOpen_ball (fun w _ ↦ by simp)
    simp only [abs_neg, abs_one, one_mul]
    linarith
  have hGq : ∀ a b d : Fin 4, JB 3 (ball (0 : E7) 1)
      (fun q ↦ -((Xerr P AH north x₀ ψ₀ s a (wProj q) * (Mainab P north x₀ ψ₀ s 0 b d (wProj q) + Qab P AH north x₀ ψ₀ s 0 b d (wProj q)) +
          Xmain P north x₀ ψ₀ s a (wProj q) * Qab P AH north x₀ ψ₀ s 0 b d (wProj q)) -
        (Xerr P AH north x₀ ψ₀ s b (wProj q) * (Mainab P north x₀ ψ₀ s 0 a d (wProj q) + Qab P AH north x₀ ψ₀ s 0 a d (wProj q)) +
          Xmain P north x₀ ψ₀ s b (wProj q) * Qab P AH north x₀ ψ₀ s 0 a d (wProj q)) +
        (Xerr P AH north x₀ ψ₀ s d (wProj q) * (Mainab P north x₀ ψ₀ s 0 a b (wProj q) + Qab P AH north x₀ ψ₀ s 0 a b (wProj q)) +
          Xmain P north x₀ ψ₀ s d (wProj q) * Qab P AH north x₀ ψ₀ s 0 a b (wProj q))))
      ((Nat.factorial 3 : ℝ) * (3 * Bt)) := fun a b d ↦
    EGM9.jb_wProj (by positivity) (hG a b d)
  have hBq0 : 0 ≤ (Nat.factorial 3 : ℝ) * (3 * Bt) := by positivity
  refine (hKalt (ball (0 : E7) 1) isOpen_ball _ _ hBq0 (fun c ↦ ?_)).mono le_rfl (le_of_eq ?_)
  swap
  · rw [hBt]; simp [Nat.factorial]; ring
  have hz0 : JB 3 (ball (0 : E7) 1) (fun _ : E7 ↦ (0 : ℝ)) ((Nat.factorial 3 : ℝ) * (3 * Bt)) := by
    simpa using (JB.const (n := 3) (ball (0 : E7) 1) (0 : ℝ)).mono le_rfl (by simp; exact hBq0)
  rcases wProj_e (c 0) with h0 | ⟨a, h0⟩
  · exact hz0.congr isOpen_ball (fun q _ ↦ d3_coord_zero P AH n₀ north x₀ ψ₀ s q c (Or.inl h0) |>.symm)
  rcases wProj_e (c 1) with h1 | ⟨b, h1⟩
  · exact hz0.congr isOpen_ball (fun q _ ↦ d3_coord_zero P AH n₀ north x₀ ψ₀ s q c (Or.inr (Or.inl h1)) |>.symm)
  rcases wProj_e (c 2) with h2 | ⟨d, h2⟩
  · exact hz0.congr isOpen_ball (fun q _ ↦ d3_coord_zero P AH n₀ north x₀ ψ₀ s q c (Or.inr (Or.inr h2)) |>.symm)
  refine (hGq a b d).congr isOpen_ball (fun q hq ↦ ?_)
  exact (d3_coord P AH n₀ north x₀ ψ₀ s hi h hq c a b d h0 h1 h2).symm

end X3e
end Approx
end EinsteinSmallDiameter
