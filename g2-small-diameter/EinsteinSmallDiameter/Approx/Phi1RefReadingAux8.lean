import EinsteinSmallDiameter.Approx.Phi1RefReadingAux6
import EinsteinSmallDiameter.Approx.Phi1RefReadingAux7

/-!
# Phi1RefReadingAux8: explicit scaled reading of `φ_prod` in a compact-part chart
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- the form `om` of `Y` read in the chart `cptChart … a κ`, up to the factor `κᵏ`:
`p ↦ (ycoef (a + κ wProj p)) ∘ wProj`. -/
noncomputable def Ycf (AH : AtiyahHitchinData) (i : AH.Y) {k : ℕ} (om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k)
    (a : E4) (κ : ℝ) (p : E7) : Alt k :=
  (ycoef AH i om (a + κ • wProj p)).compContinuousLinearMap (wProj : E7 →L[ℝ] E4)

/-- `dt² ∧ dt³`. -/
noncomputable def W23 : Alt 2 := ContinuousAlternatingMap.wedge (tfm 2) (tfm 3)
/-- `dt¹ ∧ dt² ∧ dt³`. -/
noncomputable def A0 : Alt 3 := ContinuousAlternatingMap.wedge (tfm 1) W23
/-- `dt³ ∧ dt² ∧ dt³` (zero; its value is irrelevant). -/
noncomputable def A1 : Alt 3 := ContinuousAlternatingMap.wedge (tfm 3) W23

/-- the explicit scaled reading of `φ_prod` (the product form `T1 + ρ'² T2` of `reading_phiProdX_cpt`, expanded
in the constant forms `dtⁱ`; `k = c t²`). -/
noncomputable def PhiS (c ρ' : ℝ) (Y : Fin 3 → E7 → Alt 2) (p : E7) : Alt 3 :=
  (A0 + (-(c * E7.coord 2 p)) • A1) +
    ρ' ^ 2 • (((ContinuousAlternatingMap.wedge (tfm 1) (Y 0 p) +
      (-(c * E7.coord 2 p)) • ContinuousAlternatingMap.wedge (tfm 3) (Y 0 p)) +
      ContinuousAlternatingMap.wedge (tfm 2) (Y 1 p)) + ContinuousAlternatingMap.wedge (tfm 3) (Y 2 p))

theorem reading_lam_chart (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (i : AH.Y) {a : E4}
    (ha : a ∈ ball (atlasC AH i) (atlasρ AH i)) {κ s : ℝ} (hκ : 0 < κ) (hκl : κ ≤ atlasρ AH i / 2)
    {p : E7} (hp : p ∈ ball (0 : E7) 1) (j : Fin 3) :
    chartReading (cptChart P AH n₀ i a κ s) (LamX P AH j) p = s • lamS (s * P.LT / (P.L2 * P.L3)) j p := by
  have hmem := cpt_mem AH i ha hκ hκl hp
  have hg : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (atlasχ AH i) (a + κ • wProj p) :=
    (atlas_smooth AH i).contMDiffAt (isOpen_ball.mem_nhds hmem)
  have hf : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (affF (atlasχ AH i) a (κ • ContinuousLinearMap.id ℝ E4)) (wProj p) :=
    affF_contMDiffAt _ _ _ _ (by simpa using hg)
  show chartReading (rawChart AH n₀ (chartT P n₀ s) _) (LamX P AH j) p = _
  rw [pr2_reading_LamX P AH n₀ (chartT P n₀ s) _ p hf j]
  exact reading_lam_cpt P n₀ s p j

theorem reading_phiProdX_cpt (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (i : AH.Y) {a : E4}
    (ha : a ∈ ball (atlasC AH i) (atlasρ AH i)) {κ s ρ' : ℝ} (hκ : 0 < κ) (hκl : κ ≤ atlasρ AH i / 2)
    (hs : 0 < s) (hρ : P.gs * κ = ρ' * s) {p : E7} (hp : p ∈ ball (0 : E7) 1) :
    s⁻¹ ^ 3 • chartReading (cptChart P AH n₀ i a κ s) (phiProdX P AH) p =
      PhiS (s * P.LT / (P.L2 * P.L3)) ρ' (fun j q ↦ Ycf AH i (AH.W j).val a κ q) p := by
  have hL := fun j ↦ reading_lam_chart P AH n₀ i ha hκ hκl hp (s := s) j
  have hW : ∀ j : Fin 3, chartReading (cptChart P AH n₀ i a κ s) (WcX P AH j) p =
      (P.gs ^ 2 * κ ^ 2) • Ycf AH i (AH.W j).val a κ p := fun j ↦ by
    unfold WcX
    rw [chartReading_smul, reading_YFX_cpt P AH n₀ i ha hκ hκl _ hp, smul_smul]
    rfl
  set c := s * P.LT / (P.L2 * P.L3) with hc
  set T1 : Alt 3 := ContinuousAlternatingMap.wedge (lamS c 0 p)
    (ContinuousAlternatingMap.wedge (lamS c 1 p) (lamS c 2 p)) with hT1
  set T2 : Alt 3 := (ContinuousAlternatingMap.wedge (lamS c 0 p) (Ycf AH i (AH.W 0).val a κ p) +
    ContinuousAlternatingMap.wedge (lamS c 1 p) (Ycf AH i (AH.W 1).val a κ p)) +
    ContinuousAlternatingMap.wedge (lamS c 2 p) (Ycf AH i (AH.W 2).val a κ p) with hT2
  have hsum : chartReading (cptChart P AH n₀ i a κ s) (phiProdX P AH) p =
      s ^ 3 • T1 + (s * (P.gs ^ 2 * κ ^ 2)) • T2 := by
    unfold phiProdX
    simp only [chartReading_add, chartReading_wedge, hL, hW]
    simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right, hT1, hT2]
    module
  have e1 : s⁻¹ ^ 3 * s ^ 3 = 1 := by field_simp
  have e2 : s⁻¹ ^ 3 * (s * (P.gs ^ 2 * κ ^ 2)) = ρ' ^ 2 := by
    have : P.gs ^ 2 * κ ^ 2 = ρ' ^ 2 * s ^ 2 := by rw [← mul_pow, hρ, mul_pow]
    rw [this]; field_simp
  rw [hsum, smul_add, smul_smul, smul_smul, e1, e2, one_smul]
  simp only [PhiS, A0, A1, W23, hT1, hT2, lamS, ContinuousAlternatingMap.wedge_add_left,
    ContinuousAlternatingMap.wedge_smul_left]

end Phi1RR2
end Approx
end EinsteinSmallDiameter
