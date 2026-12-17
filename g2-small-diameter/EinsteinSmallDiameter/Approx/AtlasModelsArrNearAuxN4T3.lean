import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN4Defs

/-!
# `arrN_GE`, term (c): the reading of `m̃φ₁^TN(Ψ_P)`

`n4_phi1`: for every `GHPt` centre (any upper radius) with `m̃g_s|x₀| ≤ 1`, `m̃φ₁^TN(Ψ_P)` reads `≤ C m̃ g_s|x₀|` with three
derivatives: its reading is `m̃g_s·Phi1hat` (`read_phi1`) and `Phi1hat` has jets `≤ C|x₀|` (`jb_IwC`, `jb_aHat`, `jb_LamC`).
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN4

open Construction Existence Nil AHEndModel Models EndDefs ShellReduceAux Phi1RR2 EGM9

theorem n4_read_phi1 (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    ghReadW P n₀ north x₀ ψ₀ s (k := 3) (fun w ↦ Scales.mt P • endPhi1With P endPsiP w.1 w.2) v =
      (Scales.mt P * P.gs) • Phi1hat P north x₀ s v := by
  have hs : s ≠ 0 := h.1.ne'
  unfold ghReadW
  beta_reduce
  rw [fderiv_ghChartW P AH n₀ north x₀ ψ₀ s hi h hv]
  have a3 := read_phi1 P AH n₀ north x₀ ψ₀ s hi h hv
  have b1 : (ghChartW P n₀ north x₀ ψ₀ s v).1 = n₀ + chartT P n₀ s v := rfl
  have b2 : (ghChartW P n₀ north x₀ ψ₀ s v).2 = ghF P north x₀ ψ₀ s (wProj v) := rfl
  rw [b1, b2, a3, smul_smul]
  have e3' : s⁻¹ ^ 3 * s ^ 3 = 1 := by field_simp
  rw [e3', one_smul]

theorem n4_jb_Phi1hat : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → Scales.mt P * (P.gs * ‖x₀‖) ≤ 1 →
      JB 3 (ball (0 : E7) 1) (Phi1hat P north x₀ s) (C * ‖x₀‖) := by
  obtain ⟨Ci, hCi0, hCi⟩ := jb_IwC
  obtain ⟨Ca, hCa0, hCa⟩ := jb_aHat
  obtain ⟨K, hK0, hK⟩ := jb_wedge_oc_oc2
  set CL : ℝ := 1 + 2 * ‖(E7.coord 2 : E7 →L[ℝ] ℝ)‖ with hCL
  have hCL0 : 0 ≤ CL := by positivity
  refine ⟨2 * (1 / 4 * (K * (Ci * 1) * (8 * CL * CL))) + 1 / 512 * (17 * Ca), by positivity,
    fun P AH north x₀ ψ₀ s hi h hm ↦ ?_⟩
  have hx1 := one_le_norm_x0 P AH north x₀ s hi h
  have hc := c_le_two P s x₀ h.2.2.1 h.1 hm
  set c := s * P.LT / (P.L2 * P.L3) with hcdef
  have hL : ∀ (j : Fin 3) (k : Fin 7), JB 3 (ball (0 : E7) 1) (fun v ↦ EGM9.LamC c j v k) CL := fun j k ↦ jb_LamC c hc j k
  have hMu : ∀ (i : Fin 3) (k : Fin 7), JB 3 (ball (0 : E7) 1) (fun v ↦ MuC P north x₀ s i v k) (Ci * ‖x₀‖) := by
    intro i k
    have t1 := (hCi P AH north x₀ ψ₀ s hi h (i + 1) (i + 2) k).smul_const isOpen_ball (1 / 2 : ℝ)
    have t2 := (hCi P AH north x₀ ψ₀ s hi h (i + 2) (i + 1) k).smul_const isOpen_ball (-(1 / 2) : ℝ)
    refine ((t1.add isOpen_ball t2).mono le_rfl (le_of_eq ?_)).congr isOpen_ball (fun v _ ↦ ?_)
    · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_neg (by norm_num : (-(1 / 2) : ℝ) < 0)]; ring
    · simp [MuC, smul_eq_mul]
  have hW : ∀ (i a b : Fin 3), JB 3 (ball (0 : E7) 1)
      (fun v ↦ ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (MuC P north x₀ s i v))
        (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (oc (EGM9.LamC c a v)) (oc (EGM9.LamC c b v))))
      (K * (Ci * ‖x₀‖) * (8 * CL * CL)) := by
    intro i a b
    have := hK isOpen_ball (fun k v ↦ MuC P north x₀ s i v k) (fun k l v ↦ EGM9.LamC c a v k * EGM9.LamC c b v l)
      (Ci * ‖x₀‖) (8 * CL * CL) (by positivity) (by positivity) (fun k ↦ hMu i k)
      (fun k l ↦ jb_mul3 isOpen_ball hCL0 hCL0 (hL a k) (hL b l))
    refine this.congr isOpen_ball (fun v _ ↦ ?_)
    show ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (fun k ↦ MuC P north x₀ s i v k))
      (oc2 (fun k l ↦ EGM9.LamC c a v k * EGM9.LamC c b v l)) = _
    rw [← wedge_oc_oc]
  have hA := fun j : Fin 3 ↦ hCa P AH north x₀ ψ₀ s hi h j
  have t1 := (hW 1 2 0).smul_const isOpen_ball (-(1 / 4) : ℝ)
  have t2 := (hW 2 0 1).smul_const isOpen_ball (-(1 / 4) : ℝ)
  have t3 := ((((hA 0).smul_const isOpen_ball (-9 : ℝ)).add isOpen_ball ((hA 1).smul_const isOpen_ball (4 : ℝ))).add
    isOpen_ball ((hA 2).smul_const isOpen_ball (4 : ℝ))).smul_const isOpen_ball (1 / 512 : ℝ)
  refine (((t1.add isOpen_ball t2).add isOpen_ball t3).mono le_rfl ?_).congr isOpen_ball (fun v _ ↦ rfl)
  have e1 : |(-(1 / 4) : ℝ)| = 1 / 4 := by norm_num
  have e2 : |(-9 : ℝ)| = 9 := by norm_num
  have e3 : |(4 : ℝ)| = 4 := by norm_num
  have e4 : |(1 / 512 : ℝ)| = 1 / 512 := by norm_num
  rw [e1, e2, e3, e4]
  exact le_of_eq (by ring)

/-- **Term (c).** -/
theorem n4_phi1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → Scales.mt P * (P.gs * ‖x₀‖) ≤ 1 →
    EndReadU P n₀ north x₀ ψ₀ s (k := 3) (fun w ↦ Scales.mt P • endPhi1With P endPsiP w.1 w.2) 3
      (C * (Scales.mt P * (P.gs * ‖x₀‖))) := by
  obtain ⟨C, hC0, hC⟩ := n4_jb_Phi1hat
  refine ⟨6 * C, by positivity, fun P AH n₀ north x₀ ψ₀ s hi h hm ↦ ?_⟩
  have hmt := mt_nonneg' P
  have hg := P.gs_pos
  have t := (hC P AH north x₀ ψ₀ s hi h hm).smul_const isOpen_ball (Scales.mt P * P.gs)
  refine endReadU_of_JB P n₀ north x₀ ψ₀ s _ _ _ _ (by positivity) ?_
    (fun v hv ↦ n4_read_phi1 P AH n₀ north x₀ ψ₀ s hi h hv) t
  rw [abs_of_nonneg (by positivity)]
  exact le_of_eq (by ring)

end ArrNearN4
end Approx
end EinsteinSmallDiameter
