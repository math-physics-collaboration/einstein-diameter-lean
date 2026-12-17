import EinsteinSmallDiameter.Existence.SolvInstL2TransposeAux4

/-!
# Helpers for `l2_transpose` (part 5): the test `ψ` as a `BundleTest`, with its integral identity
-/

open scoped Manifold ContDiff
open Bundle TauCeti MeasureTheory

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace L2TAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

set_option maxRecDepth 200000 in
/-- **The test section of `l2_transpose`.** For a smooth `k`-form `w'` there is a smooth test `ψ` of
`TestBundle D k` with `∫ ψ(u) = ∫ ⟨u, w'⟩_{g_φ} d normVol` for every smooth `k`-form `u`
(`ψ = c ⟨·, w'⟩_{g_φ} ν(vol_{g_φ})`, `c = vol(M)⁻¹`). -/
theorem exists_psi (D : G2Datum) {k : ℕ} (w' : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hw' : TauCeti.IsSmoothForm 𝓘₇ ∞ w') :
    ∃ ψ : TauCeti.BundleTest 𝓘(ℝ, CoordinateSpace 7) (FormFibre k →L[ℝ] ℝ)
        (TestBundle D.toSevenManifold k),
      ∀ u : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ u →
        TauCeti.integralDensity (fun x => ψ x (u x : FormBundle D.toSevenManifold k x)) =
          ∫ z, pairK D u w' z ∂Models.normVol D := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨c, hc⟩ := density_volG D o
  have hs : (fun x => psiSec D o w' c x : (x : D.M) → TestBundle D.toSevenManifold k x) ∈
      SolvOpsAux.SmoothSec 7 (FormFibre k →L[ℝ] ℝ) (TestBundle D.toSevenManifold k) :=
    psiSec_smooth D o w' hw' c
  let sec : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre k →L[ℝ] ℝ, TestBundle D.toSevenManifold k⟯ :=
    ⟨fun x => psiSec D o w' c x, hs⟩
  have hcomp : sec ∈ ContMDiffSection.compactlySupported 𝓘(ℝ, CoordinateSpace 7)
      (FormFibre k →L[ℝ] ℝ) ∞ (TestBundle D.toSevenManifold k) :=
    isCompact_univ.of_isClosed_subset sec.isClosed_tsupport (Set.subset_univ _)
  refine ⟨TauCeti.BundleTest.ofCompactlySupported _ _ _ ⟨sec, hcomp⟩, fun u hu => ?_⟩
  have hf := contMDiff_innerKφ_forms D u w' hu hw'
  have h1 : (fun x => (TauCeti.BundleTest.ofCompactlySupported _ _ _ ⟨sec, hcomp⟩) x
      (u x : FormBundle D.toSevenManifold k x)) =
      fun x => SolvOpsAux.nuC o x ((c * innerKφ (D.φ x) (u x) (w' x)) • volG D o x) := by
    funext x
    exact (psiSec_apply D o w' c x (u x)).trans (map_smul _ _ _).symm
  rw [h1]
  exact hc _ hf

end L2TAux
end Existence
end EinsteinSmallDiameter
