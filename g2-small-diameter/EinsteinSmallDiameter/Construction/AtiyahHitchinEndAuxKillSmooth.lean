import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxSmooth

/-!
# Smoothness of the pulled-back Kähler forms on the end (helper file for the C³ bounds of `φ₁`)

`pullW_smooth_aux`: the coefficients `z ↦ pullW (W k) endMap z a b` are `C^∞` on `{R₁ < |z|²}`
(`SmoothBundleForm.contMDiffAt_eval₂` on the sections `d endMap e_a` of `endMap_section_smooth`).
-/

open scoped ContDiff ComplexConjugate Matrix Manifold
open Bundle

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

variable (AH : AtiyahHitchinData)

theorem pullW_smooth_aux (k : Fin 3) (a b : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => pullW (AH.W k) AH.endMap z a b) {z | AH.R₁ < sqNorm z} := by
  have hopen : IsOpen {z : C2 | AH.R₁ < sqNorm z} := isOpen_lt continuous_const sqNorm_cont
  rw [← contMDiffOn_iff_contDiffOn]
  intro z hz
  have h := TauCeti.SmoothBundleForm.contMDiffAt_eval₂ (AH.W k) (n := ∞) (I' := 𝓘(ℝ, C2))
    (b := AH.endMap)
    (U := fun z => mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis a))
    (W := fun z => mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis b)) (y₀ := z)
    ((endMap_section_smooth AH a).contMDiffAt (hopen.mem_nhds hz))
    ((endMap_section_smooth AH b).contMDiffAt (hopen.mem_nhds hz))
  rw [contMDiffAt_totalSpace_iff] at h
  have h2 := h.2
  refine (h2.contMDiffWithinAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => rfl) rfl

end EinsteinSmallDiameter.Construction.AHEndAux
