import EinsteinSmallDiameter.Existence.BlowupCoreSplit2
import EinsteinSmallDiameter.Existence.BlowupFlat
import EinsteinSmallDiameter.Existence.BlowupFlatAuxA1

/-!
# Helpers of `BlowupCoreSplit3.lean` (2): generic limit of the weighted pointwise norm
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence
open Models Construction ContinuousAlternatingMap
local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Generic limit of the weighted pointwise norm (the tail of `bfA_limit`): see `bcs3_formNorm_limit`. -/
theorem bcs3b_formNorm_limit {Dn : ℕ → G2Datum} (δ : ℝ) (xn : ∀ n, (Dn n).M)
    (Φ : ∀ n, E7 → (Dn n).M) (pn : ℕ → E7) (η : ∀ n, TauCeti.RoughForm 𝓘₇ (Dn n).M ℝ 3)
    {P v : Alt 3} (hP : IsPositive P)
    (h1 : Tendsto (fun n => ((Dn n).ρ (xn n))⁻¹ ^ 3 • chartReading (Φ n) (Dn n).φ (pn n)) atTop
      (𝓝 P))
    (h2 : Tendsto (fun n => rescRead (Dn n) δ (xn n) (Φ n) (η n) (pn n)) atTop (𝓝 v)) :
    Tendsto (fun n => ((Dn n).w δ (xn n))⁻¹ * formNorm ((Dn n).φ (Φ n (pn n))) (η n (Φ n (pn n))))
      atTop (𝓝 (formNorm P v)) := by
  set g1 : ℕ → Alt 3 := fun n => ((Dn n).ρ (xn n))⁻¹ ^ 3 •
    chartReading (Φ n) (Dn n).φ (pn n) with hg1def
  set g2 : ℕ → Alt 3 := fun n => rescRead (Dn n) δ (xn n) (Φ n) (η n) (pn n) with hg2def
  have hpos : ∀ᶠ n in atTop, IsPositive (g1 n) :=
    h1.eventually (isOpen_setOf_isPositive.mem_nhds hP)
  have hcont := (bfA_continuousOn_formNorm (k := 3)) (P, v, v) hP
  have hT : Tendsto (fun n => (g1 n, g2 n, g2 n)) atTop
      (𝓝[{q : Alt 3 × Alt 3 × Alt 3 | IsPositive q.1}] (P, v, v)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨h1.prodMk_nhds (h2.prodMk_nhds h2), hpos⟩
  have hlim := hcont.tendsto.comp hT
  refine hlim.congr' ?_
  filter_upwards [hpos] with n hpn
  simp only [Function.comp]
  have hs := (Dn n).ρ_pos (xn n)
  have hW : 0 < ((Dn n).w δ (xn n))⁻¹ := inv_pos.2 (bfA_w_pos _ _ _)
  have := bfA_reading_formNorm (Dn n) (Φ n) (pn n)
    (W := ((Dn n).w δ (xn n))⁻¹) hs (η n) hpn
  rw [abs_of_pos hW] at this
  exact this

end Existence
end EinsteinSmallDiameter
