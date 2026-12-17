import EinsteinSmallDiameter.Approx.CurvatureSmoothAux

/-!
# Stage 1 of `curvF_chargeForm`/`curvRough_smooth`: smoothness of `Gsigma` off the planes of `σ`
-/

open scoped ContDiff Manifold
namespace EinsteinSmallDiameter
namespace Approx
open Construction Nil Curv

/-- The union of the planes of the family `σ` (`y⁴, y⁵, y⁶` all even integers). -/
def planeSigma : Set H := {y | ∃ a b c : ℤ, Fam.par Fam.F0 a b c ∧ y ∈ plane Fam.F0 a b c}

/-- **Stage 1.** `Gsigma` is smooth on `H ∖ (planes of σ)`, in the chart `toE6`.
Plan: `hbarReg_contDiff`; `chiB • starXdh` smooth because `hArr` is smooth off the charges (`arrayPot_props`) and
`chiB` is locally finite (at most one `b` with `ρ_b < 2ρ₀`, `finite_near`); the terms with `dχ_b` vanish on `ρ_b < ρ₀`
(junk of `log ρ_b` irrelevant) and live on `ρ₀ ≤ ρ_b ≤ 2ρ₀` where `osc`, `log` are smooth and `aB` is an integral of a
smooth function. -/
theorem gsigma_smoothOff (P : Params) (h23 : P.L2 = P.L3) :
    ContDiffOn ℝ ∞ (fun z : E6 => Gsigma P (toE6.symm z)) (toE6 '' planeSigmaᶜ) := by
  rintro z ⟨y, hy, rfl⟩
  refine (Curv.CS.contDiffAt_Gsigma P h23 (toE6 y) ?_).contDiffWithinAt
  rintro mn ⟨h4, h5, j, h6⟩
  apply hy
  simp only [Equiv.symm_apply_apply] at h4 h5 h6
  refine ⟨2 * mn.1, 2 * mn.2, 2 * j, ⟨by omega, by omega, by omega⟩, ?_⟩
  simp only [plane, Set.mem_setOf_eq]
  push_cast
  exact ⟨h4, h5, h6⟩

end Approx
end EinsteinSmallDiameter
