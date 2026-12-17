import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAuxW2c
import EinsteinSmallDiameter.Approx.AtlasModelsCoreBaseAux2
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAux0

/-!
# AtlasModelsCoreReadingCrudeAuxW6b: the W-term vanishes through a curve (for CR2)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CrudeW6

open Construction Existence Nil Models Construction.AHEndModel Phi1RR2 CoreReadingW2 CoreBaseAux CoreReadingA2

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem zTerm_collapse (AH : AtiyahHitchinData) (z : C2) (hz : 0 < sqNorm z) {lam : ℝ} (hlam : 1 ≤ lam)
    (χ : E4 → AH.Y) (hχ : ContMDiff 𝓘₄ 𝓘₄ ∞ χ) (j : Fin 3) (p : E7) :
    zTerm AH (fun w => yCollapse AH z lam (χ w)) j p = 0 := by
  set ρf : E4 → ℝ := fun w => lam * hHat AH (AH.r (χ w)) with hρf
  have hρ : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ ρf :=
    contMDiff_const.mul ((hHat_r_contMDiff AH).comp hχ)
  set w0 : E4 := wProj p with hw0
  have hge : AH.R₁ < ρf w0 := by
    have := hHat_ge AH (AH.r (χ w0))
    have := mul_le_mul_of_nonneg_right hlam (by linarith [AH.two_lt_R₁] : (0:ℝ) ≤ hHat AH (AH.r (χ w0)))
    show AH.R₁ < lam * hHat AH (AH.r (χ w0))
    linarith [AH.two_lt_R₁]
  have hC : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘₄ (yRay AH z) (ρf w0) :=
    (yRay_contMDiffAt AH z hz hge).mdifferentiableAt (by simp)
  have hρd : MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ) ρf w0 := (hρ w0).mdifferentiableAt (by simp)
  have hfe : (fun w => yCollapse AH z lam (χ w)) = (yRay AH z) ∘ ρf := rfl
  have hcomp := mfderiv_comp w0 hC hρd
  rw [hfe]
  unfold zTerm
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  set A := mfderiv 𝓘(ℝ, ℝ) 𝓘₄ (yRay AH z) (ρf w0) with hA
  set B := mfderiv 𝓘₄ 𝓘(ℝ, ℝ) ρf w0 with hB
  set T : TangentSpace 𝓘₄ ((yRay AH z) (ρf w0)) := A (1 : ℝ) with hT
  have key : ∀ i, ((mfderiv 𝓘₄ 𝓘₄ (yRay AH z ∘ ρf) w0).comp wProj) (v i) =
      (show ℝ from B (wProj (v i))) • T := by
    intro i
    rw [hcomp]
    show A (B (wProj (v i))) = _
    calc A (B (wProj (v i))) = A ((show ℝ from B (wProj (v i))) • (1 : ℝ)) :=
        congrArg A (mul_one (show ℝ from B (wProj (v i)))).symm
      _ = _ := A.map_smul _ _
  have hfun : (⇑((mfderiv 𝓘₄ 𝓘₄ (yRay AH z ∘ ρf) (wProj p)).comp wProj) ∘ v) =
      fun i => (show ℝ from B (wProj (v i))) • T := funext key
  rw [hfun]
  set om := (AH.W j).val ((yRay AH z ∘ ρf) (wProj p)) with hom
  have h0 : om (fun _ : Fin 2 => T) = 0 :=
    om.map_eq_zero_of_eq (fun _ : Fin 2 => T) (i := 0) (j := 1) rfl (by decide)
  have h1 : om (fun i => (show ℝ from B (wProj (v i))) • T) =
      (∏ i, (show ℝ from B (wProj (v i)))) • om (fun _ : Fin 2 => T) :=
    om.toMultilinearMap.map_smul_univ (fun i => (show ℝ from B (wProj (v i)))) (fun _ => T)
  rw [h1, h0, smul_zero]
  rfl

variable {Is : ℕ → ConstructionInput}

/-- **CR2 `coC_prod_exact`**: `s⁻³Φ̂^*φ_prod = dt¹²³` exactly. -/
theorem coC_prod_exact' (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah)
    {Cy : ℝ} (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY)
    (k : ℕ) (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
    (hq : (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32)
    (R : ℝ) (hR : modelRlo Yc.ah ≤ R) (hκR : coK hI Sf k F q * R < 1)
    (t₀ : EuclideanSpace ℝ (Fin 3)) (_ht₀ : ‖t₀‖ ≤ R) (y : Yc.ah.Y) (hy : Yc.ah.r y ≤ R) :
    ∀ p ∈ ball (0 : E7) 1, (coS hI Sf k F q)⁻¹ ^ 3 •
      chartReading (coPhiHatC hI Sf Yc hY k F q R chartY t₀ y) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p =
        elemForm ![1, 2, 3] := by
  intro p _
  have h2 := Yc.ah.two_lt_R₁
  have hR0 : 0 < R := by unfold modelRlo at hR; linarith
  obtain ⟨hz1, hz2, hz3⟩ := crude_z hI Sf Yc hY k F q hq hR hκR
  have hzpos : 0 < sqNorm (coZ Sf Yc hY k q) := by linarith
  have hKpos : 0 < coK hI Sf k F q := by
    rw [coK_eq hI Sf k F q hq]
    exact one_div_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hlam : 1 ≤ 1 / (coK hI Sf k F q * R) :=
    (one_lt_one_div (mul_pos hKpos hR0) hκR).le
  have hs0 : 0 < coS hI Sf k F q := (Sf.datum hI k).ρ_pos _
  set g : E4 → (Is (k + Sf.N₀)).AH.Y := fun w =>
    ycast (hY (k + Sf.N₀)).symm (yCollapse Yc.ah (coZ Sf Yc hY k q) (1 / (coK hI Sf k F q * R)) (chartY y w)) with hg
  have hgsm : ContMDiff 𝓘₄ 𝓘₄ ∞ g :=
    (ycast_smooth (hY (k + Sf.N₀)).symm).comp
      ((yCollapse_contMDiff Yc.ah _ hzpos hlam).comp (hc.1 y))
  have hr : ∀ w, (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (g w) < (Is (k + Sf.N₀)).P.r1 := by
    intro w
    refine (coC_mem hI Sf Yc hY k F q hq hR hκR q.1.1 (chartY y w) ?_).1
    have := (abs_le.1 (hc.2.2.2.2.1 y w)).2
    linarith
  have hchart : coPhiHatC hI Sf Yc hY k F q R chartY t₀ y =
      coRA_chart (Is (k + Sf.N₀)) q q.1.1 (coS hI Sf k F q) t₀ g := rfl
  have hz : ∀ j, zTerm (Is (k + Sf.N₀)).AH g j p = 0 := fun j => by
    have h1 := zTerm_cast (hY (k + Sf.N₀)) (fun w =>
      yCollapse Yc.ah (coZ Sf Yc hY k q) (1 / (coK hI Sf k F q * R)) (chartY y w)) j p
    rw [hg]
    rw [h1]
    exact zTerm_collapse Yc.ah _ hzpos hlam (chartY y) (hc.1 y) j p
  rw [hchart, w2_reading_core (Is (k + Sf.N₀)) q q.1.1 hs0 t₀ g hgsm hr p, hz 0, hz 1, hz 2]
  simp

end CrudeW6
end Approx
end EinsteinSmallDiameter
