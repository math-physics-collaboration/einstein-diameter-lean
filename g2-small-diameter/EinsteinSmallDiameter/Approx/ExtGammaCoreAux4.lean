import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux4
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux2

/-!
# X3: smoothness of the radial homotopy `K φe` and of basic forms (for `endGammaW_smooth`)

`endRadialK_contDiffOn_X3`: `K om` is smooth on `{‖X‖ < ρ}` when `om` is (cylinder-homotopy operator of Tau Ceti,
`Convex.contDiffOn_cylinderHomotopy`, with `omgK_X1`); `basicPull_contDiffOn_X3`: `basicPull P ψ` is smooth where `ψ` is.
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric Set TauCeti

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models
open EndDefs
open NPD6

theorem omgK_contDiffOn_inf_X3 {k : ℕ} (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (ρ : ℝ)
    (hom : ContDiffOn ℝ ∞ om (sBall E3 E3 ρ)) :
    ContDiffOn ℝ ∞ (omgK_X1 om) (sBall E3 E3 ρ ×ˢ Icc (0 : ℝ) 1) := by
  have hmaps : MapsTo Hm (sBall E3 E3 ρ ×ˢ Icc (0 : ℝ) 1) (sBall E3 E3 ρ) := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    simp only [sBall, Hm, Set.mem_ofPred_eq, norm_smul] at hp ⊢
    have h0 : 0 ≤ ‖p.2‖ := norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [ht.2, ht.1]
  have h1 := ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (𝕜 := ℝ) (E := NX × ℝ) (F := NX)
    (G := ℝ) (ι := Fin k) ∞).comp (contDiff_Hlin.of_le (by simp) : ContDiff ℝ ∞ (Hlin : NX × ℝ → _)))
  have h2 : ContDiffOn ℝ ∞ (fun q : NX × ℝ => om (Hm q)) (sBall E3 E3 ρ ×ˢ Icc (0 : ℝ) 1) :=
    hom.comp (contDiff_Hm.of_le (by simp) : ContDiff ℝ ∞ (Hm : NX × ℝ → NX)).contDiffOn hmaps
  exact h1.contDiffOn.clm_apply h2

/-- `K om` is smooth on `{‖X‖ < ρ}` when `om` is. -/
theorem endRadialK_contDiffOn_X3 {k : ℕ} (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (ρ : ℝ)
    (hom : ContDiffOn ℝ ∞ om {p : NX | ‖p.2‖ < ρ}) :
    ContDiffOn ℝ ∞ (endRadialK om) {p : NX | ‖p.2‖ < ρ} := by
  have hs : sBall E3 E3 ρ = {p : NX | ‖p.2‖ < ρ} := rfl
  rw [← cyl_eq_K_X1]
  exact Convex.contDiffOn_cylinderHomotopy (convex_sBall (V := E3) (W := E3) ρ) (isOpen_sBall ρ).uniqueDiffOn
    (omgK_contDiffOn_inf_X3 om ρ hom)

/-- smoothness of a basic form on the region where the base form is smooth -/
theorem basicPull_contDiffOn_X3 (P : Params) {k : ℕ} (ψ : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (ρ : ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ {p : NX | ‖p.2‖ < ρ}) :
    ContDiffOn ℝ ∞ (basicPull P ψ) {w : W | endXmap P w ∈ {p : NX | ‖p.2‖ < ρ}} := by
  have hE := contDiff_endXmap_X1 P
  have h1 := ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (𝕜 := ℝ) (E := W) (F := NX)
    (G := ℝ) (ι := Fin k) ∞).comp (hE.fderiv_right (m := ∞) le_rfl))
  have h2 : ContDiffOn ℝ ∞ (fun w : W => ψ (endXmap P w)) {w : W | endXmap P w ∈ {p : NX | ‖p.2‖ < ρ}} :=
    hψ.comp hE.contDiffOn (fun w hw => hw)
  exact h1.contDiffOn.clm_apply h2

end Approx
end EinsteinSmallDiameter
