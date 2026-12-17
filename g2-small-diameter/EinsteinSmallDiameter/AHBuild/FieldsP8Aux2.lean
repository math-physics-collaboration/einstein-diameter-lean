import EinsteinSmallDiameter.AHBuild.Space
import TauCeti.Geometry.Manifold.Orientation.OpenSubset
import EinsteinSmallDiameter.AHBuild.FieldsP8Aux1

/-!
# L7, lemma P8 (`metric_eq`), part 2: from `pullMetric` on `AHY` to `gField` on `E4`

For any `f : C2 → AHY` that agrees with `paramE4` on `{|z|² > π}` (as `paramY` does),
`mfderiv f z = fderiv paramE4 z` (chain rule through `Subtype.val`, Tau Ceti
`TauCeti.Manifold.mfderiv_subtype_val`), and the inner product of `AHY` is `gField` read through the
identity `tangentSpaceOpenEquiv`; part 1 (`FieldsP8Aux1.gField_paramE4_eq`) finishes.
-/

open scoped ContDiff Manifold Topology
open Bundle EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHClassical TopologicalSpace

namespace EinsteinSmallDiameter.AHBuild.FieldsP8Aux2

/-- The manifold derivative of a map that agrees with `paramE4` near `z` is `fderiv paramE4 z`. -/
theorem mfderiv_eq_fderiv_paramE4 (f : C2 → AHY)
    (hf : ∀ z', Real.pi < sqNorm z' → toE4 (f z') = paramE4 z') {z : C2} (ht : Real.pi < sqNorm z)
    (v : C2) : mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) f z v = fderiv ℝ paramE4 z v := by
  let g : C2 → ↥Yset := f
  have hev : (Subtype.val ∘ g) =ᶠ[𝓝 z] paramE4 := by
    filter_upwards [FieldsP8Aux1.isOpen_pi_lt.mem_nhds ht] with z' hz'
    exact hf z' hz'
  have hd := FieldsP8Aux1.contDiffAt_paramE4 ht
  have hg : ContMDiffAt 𝓘(ℝ, C2) 𝓘(ℝ, E4) ∞ g z := by
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    exact hd.contMDiffAt.congr_of_eventuallyEq hev
  have h1 : HasMFDerivAt 𝓘(ℝ, C2) 𝓘(ℝ, E4) (Subtype.val ∘ g) z (fderiv ℝ paramE4 z) :=
    ((hd.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq hev).hasMFDerivAt
  have hval : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) (Subtype.val : ↥Yset → E4) (g z) :=
    contMDiff_subtypeVal.mdifferentiableAt (n := ∞) (by simp)
  have h2 := hval.hasMFDerivAt.comp z (hg.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := hasMFDerivAt_unique h1 h2
  rw [TauCeti.Manifold.mfderiv_subtype_val] at h3
  have h4 := congrArg (fun L => L v) h3
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe] at h4
  exact h4.symm

/-- **Lemma P8, general form**: for any `f : C2 → AHY` agreeing with `paramE4` on `{|z|² > π}`. -/
theorem metric_eq_of (f : C2 → AHY)
    (hf : ∀ z', Real.pi < sqNorm z' → toE4 (f z') = paramE4 z')
    (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) (z : C2) (hz : sqNorm z = 2 * ellipticK k) (a b : Fin 4) :
    pullMetric f z a b = classicalMetric (ellipticE k) (1 - k ^ 2) z (basis a) (basis b) := by
  have ht : Real.pi < sqNorm z := hz ▸ pi_lt_two_mul_ellipticK hk0 hk1
  have hbase : toE4 (f z) = paramE4 z := hf z ht
  unfold pullMetric
  rw [inner_eq_bilY]
  unfold bilY
  change gField (toE4 (f z)) (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) f z (basis a))
    (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) f z (basis b)) = _
  rw [mfderiv_eq_fderiv_paramE4 f hf ht, mfderiv_eq_fderiv_paramE4 f hf ht, hbase]
  exact FieldsP8Aux1.gField_paramE4_eq k hk0 hk1 z hz _ _

end EinsteinSmallDiameter.AHBuild.FieldsP8Aux2
