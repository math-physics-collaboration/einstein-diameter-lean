import EinsteinSmallDiameter.Approx.ExtGammaMatchAux38

/-!
# `ExtGammaMatchAux39`: `endMatchA_readU` (the matching identity, Taub–NUT part)
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

theorem jb_Rres : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → Scales.mt P * (P.gs * ‖x₀‖) ≤ 1 →
      JB 3 (ball (0 : E7) 1) (Rres P north x₀ s)
        (C * (Scales.mt P * P.gs + Scales.mt P ^ 2 * (P.gs * ‖x₀‖) ^ 2)) := by
  obtain ⟨CX, hCX0, hCX⟩ := jb_Xa
  obtain ⟨Ct, hCt0, hCt⟩ := jb_taux
  obtain ⟨Ca, hCa0, hCa⟩ := jb_alx
  have hCc : 0 ≤ ‖(E7.coord 2 : E7 →L[ℝ] ℝ)‖ := norm_nonneg _
  refine ⟨CTres (6 * CX) (6 * Ct) (6 * Ca) ‖(E7.coord 2 : E7 →L[ℝ] ℝ)‖,
    CTres_nonneg _ _ _ _ (by positivity) (by positivity) (by positivity) hCc, fun P AH north x₀ ψ₀ s hi h hm ↦ ?_⟩
  have hmu := mt_nonneg' P
  have hg := P.gs_pos
  have hx1 := one_le_norm_x0 P AH north x₀ s hi h
  have hr : 0 ≤ P.gs * ‖x₀‖ := by positivity
  have h6 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  have hX : ∀ a : Fin 3, JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ Xa P x₀ s (wProj v) a) (6 * CX * (P.gs * ‖x₀‖)) := fun a ↦ by
    have := jb_wProj (by positivity) (hCX P AH north x₀ ψ₀ s hi h a)
    rw [h6] at this
    exact this.mono le_rfl (le_of_eq (by ring))
  have hT : ∀ m : Fin 3, JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ taux P x₀ s m (wProj v)) (6 * Ct) := fun m ↦ by
    have := jb_wProj hCt0 (hCt P AH north x₀ ψ₀ s hi h m)
    rw [h6] at this
    exact this
  have hA : ∀ i : Fin 3, JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ alx P north x₀ s i (wProj v)) (6 * Ca) := fun i ↦ by
    have := jb_wProj hCa0 (hCa P AH north x₀ ψ₀ s hi h i)
    rw [h6] at this
    exact this
  exact jb_ResF2 (Scales.mt P) P.gs s (P.gs * ‖x₀‖) (6 * CX) (6 * Ct) (6 * Ca) ‖(E7.coord 2 : E7 →L[ℝ] ℝ)‖
    (fun v ↦ E7.coord 2 v) (fun v ↦ Xa P x₀ s (wProj v) 0) (fun v ↦ Xa P x₀ s (wProj v) 1)
    (fun v ↦ Xa P x₀ s (wProj v) 2) (fun v ↦ taux P x₀ s 0 (wProj v)) (fun v ↦ taux P x₀ s 1 (wProj v))
    (fun v ↦ taux P x₀ s 2 (wProj v)) (fun v ↦ alx P north x₀ s 0 (wProj v)) (fun v ↦ alx P north x₀ s 1 (wProj v))
    (fun v ↦ alx P north x₀ s 2 (wProj v)) hmu hg.le h.1.le hr (by positivity) (by positivity) (by positivity) hCc hm
    h.2.2.1 (jb_const7 _ hmu) (jb_const7 _ hg.le) (jb_const7 _ h.1.le) (hX 0) (hX 1) (hX 2) (hT 0) (hT 1) (hT 2)
    (hA 0) (hA 1) (hA 2) (jb_clm_ball_gen (E7.coord 2 : E7 →L[ℝ] ℝ))

/-- **`endMatchA_readU` (X2).** The matching identity (Taub–NUT part): `D_A = φ_A − φ_prod^TN − m̃φ₁^TN(Ψ_P) − dγ_A` reads
`≲ m̃g_s + m̃²r²`. -/
theorem endMatchA_readU_X2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → Scales.mt P * (P.gs * ‖x₀‖) ≤ 1 →
    EndReadU P n₀ north x₀ ψ₀ s (k := 3)
      (fun w ↦ endPhiA P w.1 w.2 - endPhiTN P w.1 w.2 - Scales.mt P • endPhi1With P endPsiP w.1 w.2 -
        extDeriv (fun w' : W ↦ endGammaA P w'.1 w'.2) w) 3
      (C * (Scales.mt P * P.gs + Scales.mt P ^ 2 * (P.gs * ‖x₀‖) ^ 2)) := by
  obtain ⟨C, hC0, hC⟩ := jb_Rres
  refine ⟨6 * C, by positivity, fun P AH n₀ north x₀ ψ₀ s hi h hm ↦ ?_⟩
  have hmu := mt_nonneg' P
  have hg := P.gs_pos
  have hQ : 0 ≤ Scales.mt P * P.gs + Scales.mt P ^ 2 * (P.gs * ‖x₀‖) ^ 2 := by positivity
  refine endReadU_of_JB P n₀ north x₀ ψ₀ s _ (Rres P north x₀ s) _ _ (by positivity) (le_of_eq (by ring)) ?_
    (hC P AH north x₀ ψ₀ s hi h hm)
  intro v hv
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  have hn := norm_xw_gt P AH north x₀ ψ₀ s hi h hw
  rw [read_matchA P AH n₀ north x₀ ψ₀ s hi h hv]
  exact resid_identity P north x₀ s v (by linarith) (by linarith)

end EGM9
end Approx
end EinsteinSmallDiameter
