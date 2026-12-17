import EinsteinSmallDiameter.AHL2.AlgebraLeaves

/-!
# Lemma GE4 (`GeomLeaves.r_smooth`): the radial function is smooth on the principal set

Near a principal point `y = param z` the radial function is `r = sqNorm ∘ param⁻¹`, because
`r ∘ param = sqNorm` on the open set `{|z|² > π}` (`r_param`) and `param` is a local diffeomorphism there
(`param_localDiffeo`). So `r` is smooth at `y` (`IsLocalDiffeomorphAt.contMDiffAt_comp_iff`, as in
`Construction.AHEndFacts.r_smooth_of_end`) and, by the chain rule, `dr_y ∘ d param_z = d(sqNorm)_z = dt_z`.
-/

open scoped ContDiff Manifold ComplexConjugate
open Bundle

namespace EinsteinSmallDiameter.AHL2.GeomGE4Aux1

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The derivative of `t = |z|² = ‖z₁‖² + ‖z₂‖²` at `z`, as a continuous linear form on `ℂ²`. -/
noncomputable def dSq (z : C2) : C2 →L[ℝ] ℝ :=
  (2 • innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    (2 • innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

/-- `sqNorm` has derivative `dSq z` at `z`. -/
theorem hasFDerivAt_sqNorm (z : C2) : HasFDerivAt sqNorm (dSq z) z := by
  have h1 : HasFDerivAt (fun w : C2 ↦ ‖w.1‖ ^ 2)
      ((2 • innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) z :=
    (hasStrictFDerivAt_norm_sq z.1).hasFDerivAt.comp z (hasFDerivAt_fst)
  have h2 : HasFDerivAt (fun w : C2 ↦ ‖w.2‖ ^ 2)
      ((2 • innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) z :=
    (hasStrictFDerivAt_norm_sq z.2).hasFDerivAt.comp z (hasFDerivAt_snd)
  have he : sqNorm = (fun w : C2 ↦ ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) := by
    funext w; unfold sqNorm; rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  rw [he]
  exact h1.add h2

/-- `dSq z v = dtF z v` (the explicit formula of `AHClassical/Package.lean`). -/
theorem dSq_apply (z v : C2) : dSq z v = dtF z v := by
  simp only [dSq, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, innerSL_apply_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.inner, dtF, nsmul_eq_mul, Nat.cast_ofNat, Complex.add_re]
  ring_nf

/-- `sqNorm` is smooth. -/
theorem sqNorm_contMDiff : ContMDiff 𝓘(ℝ, C2) 𝓘(ℝ, ℝ) ∞ sqNorm := by
  rw [contMDiff_iff_contDiff]
  exact contDiff_iff_contDiffAt.2 fun z ↦ by
    have he : sqNorm = fun w : C2 ↦ ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by
      funext w; unfold sqNorm; rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    rw [he]
    exact ((contDiff_norm_sq ℝ).comp contDiff_fst).contDiffAt.add
      ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffAt

/-- **GE4.** `r` is smooth at principal points and `dr_y (d param_z v) = dtF z v` for every `z` over `y`. -/
theorem r_smooth' (G : AtiyahHitchinGeometry) {y : G.Y} (hy : Real.pi < G.r y) :
    ContMDiffAt 𝓘₄ 𝓘(ℝ, ℝ) ∞ G.r y ∧
    ∀ z, Real.pi < sqNorm z → G.param z = y → ∀ v : C2,
      mfderiv 𝓘₄ 𝓘(ℝ, ℝ) G.r y (mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z v) = dtF z v := by
  have hopen : IsOpen {z : C2 | Real.pi < sqNorm z} :=
    isOpen_lt continuous_const sqNorm_contMDiff.continuous
  -- smoothness at a point `param z`
  have hsm : ∀ z, Real.pi < sqNorm z → ContMDiffAt 𝓘₄ 𝓘(ℝ, ℝ) ∞ G.r (G.param z) := by
    intro z hz
    have hloc := G.param_localDiffeo ⟨z, hz⟩
    refine (hloc.contMDiffAt_comp_iff (m := ∞) le_rfl (g := G.r)).1 ?_
    refine sqNorm_contMDiff.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact G.r_param w hw
  obtain ⟨z₀, hz₀, rfl⟩ := G.param_surj y hy
  refine ⟨hsm z₀ hz₀, ?_⟩
  intro z hz hzy v
  rw [← hzy]
  have hdr : MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ) G.r (G.param z) :=
    (hsm z hz).mdifferentiableAt (by simp)
  have hdp : MDifferentiableAt 𝓘(ℝ, C2) 𝓘₄ G.param z :=
    ((G.param_smooth.contMDiffAt (hopen.mem_nhds hz))).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp z hdr hdp
  have heq : (G.r ∘ G.param) =ᶠ[nhds z] sqNorm := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact G.r_param w hw
  have h1 : mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, ℝ) (G.r ∘ G.param) z v = dtF z v := by
    rw [heq.mfderiv_eq, mfderiv_eq_fderiv, (hasFDerivAt_sqNorm z).fderiv]
    exact dSq_apply z v
  rw [hcomp] at h1
  exact h1

end EinsteinSmallDiameter.AHL2.GeomGE4Aux1
