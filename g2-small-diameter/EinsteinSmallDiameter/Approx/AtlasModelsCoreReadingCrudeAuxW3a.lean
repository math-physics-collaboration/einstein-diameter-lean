import EinsteinSmallDiameter.Approx.AtlasModelsCoreBaseAux2
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAux0

/-!
# AtlasModelsCoreReadingCrudeAuxW3a: CR3c `crC_hat_smooth`
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CrudeW3

open Construction Existence Nil Models Construction.AHEndModel CoreBaseAux

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- Smoothness into the core cover of `p ↦ toCoreCover d (g p, h p)` when the points stay in the cover. -/
theorem toCoreCover_smooth (I : ConstructionInput) (d : CoreCover I.P I.AH) {g : E7 → E3}
    {h : E7 → I.AH.Y} (hg : ContDiff ℝ ∞ g) (hh : ContMDiff 𝓘₇ 𝓘(ℝ, E4) ∞ h)
    (hin : ∀ p, (g p, h p) ∈ coreCoverOpens I.P I.AH) :
    ContMDiff 𝓘₇ 𝓘₇ ∞ (fun p => toCoreCover I d (g p, h p)) := by
  have hy : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun p => (g p, h p) : E7 → E3 × I.AH.Y) := by
    intro x
    rw [core_contMDiffAt_iff']
    exact hg.contMDiff.contMDiffAt.prodMk (hh x)
  let f : E7 → CoreCover I.P I.AH := fun p => ⟨_, hin p⟩
  have hf : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ f :=
    (ContMDiff.subtypeVal_comp_iff (coreCoverOpens I.P I.AH) f).1 hy
  have : (fun p => toCoreCover I d (g p, h p)) = f := by
    funext p
    simp only [toCoreCover]
    rw [dif_pos (hin p)]
  rw [this]
  exact hf

theorem crC_hat_smooth_pf (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah)
    {Cy : ℝ} (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY)
    (k : ℕ) (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
    (hq : (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32)
    (R : ℝ) (hR : modelRlo Yc.ah ≤ R) (hκR : coK hI Sf k F q * R < 1)
    (t₀ : EuclideanSpace ℝ (Fin 3)) (y : Yc.ah.Y) (hy : Yc.ah.r y ≤ R) :
    ContMDiff 𝓘₇ 𝓘₇ ∞ (coPhiHatC hI Sf Yc hY k F q R chartY t₀ y) := by
  have h2 := Yc.ah.two_lt_R₁
  have hR0 : 0 < R := by unfold modelRlo at hR; linarith
  obtain ⟨hz1, hz2, hz3⟩ := crude_z hI Sf Yc hY k F q hq hR hκR
  have hzpos : 0 < sqNorm (coZ Sf Yc hY k q) := by linarith
  have hKpos : 0 < coK hI Sf k F q := by
    rw [coK_eq hI Sf k F q hq]
    exact one_div_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hlam : 1 ≤ 1 / (coK hI Sf k F q * R) :=
    (one_lt_one_div (mul_pos hKpos hR0) hκR).le
  unfold coPhiHatC
  refine toCoreCover_smooth (Is (k + Sf.N₀)) q (nArg_contDiff _ _ _ _) ?_ ?_
  · exact (ycast_smooth (hY (k + Sf.N₀)).symm).comp
      ((yCollapse_contMDiff Yc.ah _ hzpos hlam).comp ((hc.1 y).comp wProj.contDiff.contMDiff))
  · intro p
    refine (coC_mem hI Sf Yc hY k F q hq hR hκR _ _ ?_).1
    have := hc.2.2.2.2.1 y (wProj p)
    have := (abs_le.1 this).2
    linarith

end CrudeW3
end Approx
end EinsteinSmallDiameter
