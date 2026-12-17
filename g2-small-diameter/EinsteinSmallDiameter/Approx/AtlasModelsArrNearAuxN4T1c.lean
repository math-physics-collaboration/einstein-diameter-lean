import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN4T1b

/-!
# `arrN_GE`, term (a), part 3: bounded centres

`n4a_bdd`: for every centre `GHPt … (2r_c)` the reading of `endCorePull φ_prodX − endPhiTN` is `≤ C` (`phiProdX_end_main`
through `bridge_amb`; `read_phiTN` and jets of `PhiPhat` from `jb_LamC`, `jb_W2q`, `jb_wedge_oc_oc2`).
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN4

open Construction Existence Nil AHEndModel Models EndDefs ShellReduceAux Phi1RR2 EGM9 X3e

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem n4a_jb_PhiPhat : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → |s * P.LT / (P.L2 * P.L3)| ≤ 2 →
    JB 3 (ball (0 : E7) 1) (PhiPhat P north x₀ s) C := by
  obtain ⟨Kw, hKw0, hKw⟩ := jb_wedge_oc_oc2
  obtain ⟨Cq, hCq0, hCq⟩ := jb_W2q
  set CL : ℝ := 1 + 2 * ‖(E7.coord 2 : E7 →L[ℝ] ℝ)‖ with hCL
  have hCL0 : 0 ≤ CL := by positivity
  refine ⟨Kw * CL * (8 * CL * CL) + (|(1 / 64 : ℝ)| * (Kw * CL * Cq) + |(1 / 64 : ℝ)| * (Kw * CL * Cq) +
    |(1 / 64 : ℝ)| * (Kw * CL * Cq)), by positivity, fun P AH north x₀ ψ₀ s hi h hc ↦ ?_⟩
  set c := s * P.LT / (P.L2 * P.L3) with hcdef
  have hL : ∀ (j : Fin 3) (k : Fin 7), JB 3 (ball (0 : E7) 1) (fun v ↦ EGM9.LamC c j v k) CL := fun j k ↦ jb_LamC c hc j k
  have t0 := hKw isOpen_ball (fun j v ↦ EGM9.LamC c 0 v j) (fun i j v ↦ EGM9.LamC c 1 v i * EGM9.LamC c 2 v j) CL (8 * CL * CL)
    hCL0 (by positivity) (hL 0) (fun i j ↦ jb_mul3 isOpen_ball hCL0 hCL0 (hL 1 i) (hL 2 j))
  have ti : ∀ i : Fin 3, JB 3 (ball (0 : E7) 1) (fun v ↦ (1 / 64 : ℝ) •
      ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (fun j ↦ EGM9.LamC c i v j))
        (oc2 (fun a b ↦ ThC P north x₀ s v a * DxC i b - Vx P x₀ s (wProj v) * (DxC (i + 1) a * DxC (i + 2) b))))
      (|(1 / 64 : ℝ)| * (Kw * CL * Cq)) := fun i ↦
    (hKw isOpen_ball (fun j v ↦ EGM9.LamC c i v j) (fun a b v ↦ ThC P north x₀ s v a * DxC i b -
      Vx P x₀ s (wProj v) * (DxC (i + 1) a * DxC (i + 2) b)) CL Cq hCL0 hCq0 (hL i)
      (fun a b ↦ hCq P AH north x₀ ψ₀ s hi h i a b)).smul_const isOpen_ball (1 / 64 : ℝ)
  have tot := t0.add isOpen_ball (((ti 0).add isOpen_ball (ti 1)).add isOpen_ball (ti 2))
  refine tot.congr isOpen_ball (fun v _ ↦ ?_)
  unfold PhiPhat W2Hat
  rw [wedge_oc_oc]
  simp only [ContinuousAlternatingMap.wedge_smul_right]
  rfl

/-- A Hölder bound `≤ A` bounds every jet (copy of `n4a_jets_of_holder`). -/
theorem n4a_jets_of_holder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E7} {f : E7 → F} {j : ℕ}
    {A : ℝ} (hA : 0 ≤ A) (h : holderENormOn j 0 s f ≤ ENNReal.ofReal A) :
    ∀ i ≤ j, ∀ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ ≤ A := by
  intro i hi x hx
  have h1 : ‖iteratedFDeriv ℝ i f x‖ₑ ≤ ENNReal.ofReal A := by
    refine le_trans ?_ h
    unfold holderENormOn
    refine le_trans ?_ le_self_add
    refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ ⨆ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ₑ)
      (fun _ _ ↦ bot_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
    exact le_iSup₂ (f := fun x (_ : x ∈ s) ↦ ‖iteratedFDeriv ℝ i f x‖ₑ) x hx
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hA).1 h1

theorem n4a_read_TN (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    ghReadW P n₀ north x₀ ψ₀ s (k := 3) (fun w ↦ endPhiTN P w.1 w.2) v = PhiPhat P north x₀ s v := by
  have hs : s ≠ 0 := h.1.ne'
  unfold ghReadW
  beta_reduce
  rw [fderiv_ghChartW P AH n₀ north x₀ ψ₀ s hi h hv]
  have a2 := read_phiTN P AH n₀ north x₀ ψ₀ s hi h hv
  have b1 : (ghChartW P n₀ north x₀ ψ₀ s v).1 = n₀ + chartT P n₀ s v := rfl
  have b2 : (ghChartW P n₀ north x₀ ψ₀ s v).2 = ghF P north x₀ ψ₀ s (wProj v) := rfl
  rw [b1, b2, a2, smul_smul]
  have e : s⁻¹ ^ 3 * s ^ 3 = 1 := by field_simp
  rw [e, one_smul]

theorem n4a_bdd (AH : AtiyahHitchinData) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s : ℝ), GHPt P AH north x₀ s (2 * Scales.rc P) →
    EndReadU P n₀ north x₀ ψ₀ s (k := 3)
      (fun w ↦ endCorePull AH (phiProdX P AH) w - endPhiTN P w.1 w.2) 3 C := by
  obtain ⟨A₀, hA, hφ⟩ := phiProdX_end_main AH
  obtain ⟨CT, hCT0, hCT⟩ := n4a_jb_PhiPhat
  refine ⟨6 * (A₀ + CT), by positivity, fun P n₀ north x₀ ψ₀ s h ↦ ?_⟩
  have hR : RefPhi (phiProdX P AH) (endChartU P AH n₀ north x₀ ψ₀ s) s A₀ := hφ P n₀ north x₀ ψ₀ s h
  have hJ1 : JB 3 (ball (0 : E7) 1)
      (fun y ↦ s⁻¹ ^ 3 • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (phiProdX P AH) y) A₀ :=
    ⟨hR.1, n4a_jets_of_holder hA.le hR.2.1⟩
  have hc : |s * P.LT / (P.L2 * P.L3)| ≤ 2 := (end_c_bound P AH north x₀ s h).trans (by norm_num)
  have hJ2 : JB 3 (ball (0 : E7) 1) (PhiPhat P north x₀ s) CT := hCT P AH north x₀ ψ₀ s _ h hc
  have hJ : JB 3 (ball (0 : E7) 1)
      (fun y ↦ s⁻¹ ^ 3 • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (phiProdX P AH) y - PhiPhat P north x₀ s y)
      (A₀ + CT) := hJ1.sub isOpen_ball hJ2
  refine endReadU_of_JB P n₀ north x₀ ψ₀ s (k := 3)
    (fun w ↦ endCorePull AH (phiProdX P AH) w - endPhiTN P w.1 w.2)
    (fun y ↦ s⁻¹ ^ 3 • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (phiProdX P AH) y - PhiPhat P north x₀ s y)
    (A₀ + CT) (6 * (A₀ + CT)) (by positivity) le_rfl ?_ hJ
  intro v hv
  have e1 := n4a_ghReadW_sub P n₀ north x₀ ψ₀ s (endCorePull AH (phiProdX P AH)) (fun w ↦ endPhiTN P w.1 w.2) v
  have e2 : ghReadW P n₀ north x₀ ψ₀ s (endCorePull AH (phiProdX P AH)) v =
      s⁻¹ ^ 3 • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (phiProdX P AH) v :=
    bridge_amb P AH n₀ north x₀ ψ₀ s _ h (phiProdX P AH) hv
  have e3 := n4a_read_TN P AH n₀ north x₀ ψ₀ s _ h hv
  rw [e2, e3] at e1
  exact e1

end ArrNearN4
end Approx
end EinsteinSmallDiameter
