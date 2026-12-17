import EinsteinSmallDiameter.Existence.SolvInstSpaces
import EinsteinSmallDiameter.Existence.SolvInstL2Aux
import EinsteinSmallDiameter.Existence.SolvInstL2FormsAux
import EinsteinSmallDiameter.Existence.SolvInstL2FormsAux3
import EinsteinSmallDiameter.Existence.SolvInstL2FormsAux7
import EinsteinSmallDiameter.Existence.SolvInstOpsAux6
import EinsteinSmallDiameter.Existence.SolvInstL2TransposeAux6

/-!
# The `L²` structure of `g_φ` on forms of every degree

**What the linear steps need.** Every duality step of the fixed-index proof (maximality of the
compressed operator, the orthogonal projection `Π` onto `𝒮²`, the Lax–Milgram constructions of
`W_η`, `G_𝖳`, `(𝒟*𝒟 + 1)⁻¹`, the symmetric part in the ellipticity lemma for `𝔻^(t)`) uses a Hilbert inner product on
`H⁰(Λᵏ)` whose value on two smooth forms is the `g_φ`-pairing `∫ ⟨w, w'⟩_{g_φ} dμ`, and whose norm
is equivalent to the `H⁰` norm of Tau Ceti (the norm in which `SolvOps`, Rellich and the regularity
theorems live). The second property restricted to smooth forms *is* the two-sided comparison
`c‖[w]‖² ≤ ∫|w|²_{g_φ} ≤ C‖[w]‖²`; the converse direction is `exists_L2Data` below (density + extension). So the comparison is needed, in both
directions, but **only on smooth forms**; degrees `0, 1, 3, 4, 5` occur, hence one generic lemma.
No `L²` structure on vector fields is needed (they are paired through `♭` with 1-forms).

Main statements: `pairK_integrable`, `l2form_comparison` `exists_L2Data`, `l2_transpose`.
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM RealInnerProductSpace
open Bundle TauCeti MeasureTheory

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

/-- **Lemma.** The `g_φ`-pairing of two smooth `k`-forms is `normVol`-integrable.
Proof plan: `normVol` is finite
(`Models.normVol`, a normalised Riemannian volume on the compact `M`), the integrand is continuous
(`GL(7)`-equivariance of `innerKφ` makes it a continuous function of the chart readings of `φ`, `w`,
`w'`; `contDiffOn_frame`-type smoothness of `frame` on positive forms), hence bounded. -/
theorem pairK_integrable (D : G2Datum) {k : ℕ} (w w' : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) (hw' : TauCeti.IsSmoothForm 𝓘₇ ∞ w') :
    Integrable (pairK D w w') (Models.normVol D) :=
  L2FormsAux.pairK_integrable_aux D w w' hw hw'

/-- **Lemma. Two-sided comparison of the `H⁰` norm and the `g_φ`-`L²` norm on smooth
`k`-forms** (the only analytic input of the `L²` structure; necessary, see the module docstring).
Proof plan (for any `k`):
replace `formSCP D k` by a partition made of preferred charts and frames
(`SolvOpsAux.exists_prefSCP`, `SolvInstBridgeAux3.lean`) through `sobolevSpaceCongr` (norm
equivalence); `norm_ofMemSobolev_sq` writes `‖[w]‖²` as `∑ᵢⱼ ‖χᵢ (w read in chart i)ⱼ‖²_{L²}`
(`chartDistributionCLM_ofSection_apply_apply`, `norm_toBesselPotentialSpaceCLM_zero_sq`); on the
compact supports of the cutoffs compare `normVol` with Lebesgue measure on chart images (both
directions: `IsPositiveDensityMeasure.exists_density`, `FiniteBundleAtlas.exists_lintegral_le`) and
`innerKφ (φ x)` with the Euclidean norm of the frame coefficients (continuity and positivity on a
compact set); `∑ χᵢ² = 1` (`sum_sq_cutoff`). -/
theorem l2form_comparison (D : G2Datum) (k : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      c * ‖smH D.toSevenManifold k 0 w‖ ^ 2 ≤ ∫ z, pairK D w w z ∂Models.normVol D ∧
      ∫ z, pairK D w w z ∂Models.normVol D ≤ C * ‖smH D.toSevenManifold k 0 w‖ ^ 2 :=
  L2FormsAux.l2form_comparison_aux D k

/-- **The `L²` structure of `g_φ` on `k`-forms**: a real Hilbert space `L` with a continuous linear
equivalence `e : H⁰(Λᵏ) ≃ L` whose inner product on smooth forms is the `g_φ`-pairing. -/
structure L2Data (D : G2Datum) (k : ℕ) where
  L : Type
  [nL : NormedAddCommGroup L]
  [iL : InnerProductSpace ℝ L]
  [cL : CompleteSpace L]
  e : HF D.toSevenManifold k 0 ≃L[ℝ] L
  smooth : ∀ w w' : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
    TauCeti.IsSmoothForm 𝓘₇ ∞ w' →
    ⟪e (smH D.toSevenManifold k 0 w), e (smH D.toSevenManifold k 0 w')⟫ =
      ∫ z, pairK D w w' z ∂Models.normVol D

attribute [instance] L2Data.nL L2Data.iL L2Data.cL

/-- **Lemma.** The `L²` structure exists in every degree. Proof: with `pairK`, `pairK_integrable`,
`l2form_comparison`, `smH_dense`, `SolvOpsAux.smH_add`/`smH_smul` (`SolvInstOpsAux6.lean`),
`SolvL2.exists_bilin_extension`, `SolvL2.exists_hilbert_of_coercive_bilin`; bilinearity of
`innerKφ` as `SolvL2.inner3φ_add_left` etc. (`pullAlt` is linear, `altInnerK` bilinear). -/
theorem exists_L2Data (D : G2Datum) (k : ℕ) : Nonempty (L2Data D k) := by
  obtain ⟨c, C, hc, hC, hcomp⟩ := l2form_comparison D k
  let J : L2FormsAux.smoothK D k →ₗ[ℝ] HF D.toSevenManifold k 0 :=
    { toFun := fun w => smH D.toSevenManifold k 0 w.1
      map_add' := fun w w' => SolvOpsAux.smH_add D.toSevenManifold 0 w.1 w'.1 w.2 w'.2
      map_smul' := fun r w => SolvOpsAux.smH_smul D.toSevenManifold 0 r w.1 w.2 }
  have hJ : DenseRange J := fun u => by
    have := smH_dense D.toSevenManifold k 0 u
    refine closure_mono ?_ this
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩
  let b : L2FormsAux.smoothK D k →ₗ[ℝ] L2FormsAux.smoothK D k →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun w w' => ∫ z, pairK D w.1 w'.1 z ∂Models.normVol D)
      (fun w1 w2 w' => by
        have h1 := pairK_integrable D w1.1 w'.1 w1.2 w'.2
        have h2 := pairK_integrable D w2.1 w'.1 w2.2 w'.2
        rw [← integral_add h1 h2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        exact L2FormsAux.innerKφ_add_left _ _ _ _)
      (fun r w w' => by
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        exact L2FormsAux.innerKφ_smul_left _ _ _ _)
      (fun w w1' w2' => by
        have h1 := pairK_integrable D w.1 w1'.1 w.2 w1'.2
        have h2 := pairK_integrable D w.1 w2'.1 w.2 w2'.2
        rw [← integral_add h1 h2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        exact L2FormsAux.innerKφ_add_right _ _ _ _)
      (fun r w w' => by
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        exact L2FormsAux.innerKφ_smul_right _ _ _ _)
  have hb : ∀ w w', b w w' = ∫ z, pairK D w.1 w'.1 z ∂Models.normVol D := fun w w' => rfl
  obtain ⟨B, hBsymm, hBlow, hBJ⟩ := SolvL2.exists_bilin_extension J hJ b
    (fun w w' => by
      rw [hb, hb]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      exact L2FormsAux.innerKφ_comm _ _ _) hc.le
    (fun w => (hcomp w.1 w.2).1) (fun w => (hcomp w.1 w.2).2)
  obtain ⟨L, i1, i2, i3, e, he⟩ := SolvL2.exists_hilbert_of_coercive_bilin B hBsymm hc hBlow
  refine ⟨⟨L, e, fun w w' hw hw' => ?_⟩⟩
  rw [he]
  exact (hBJ ⟨w, hw⟩ ⟨w', hw'⟩).trans rfl

/-- The chosen `L²` structure in degree `k`. -/
noncomputable def l2d (D : G2Datum) (k : ℕ) : L2Data D k := (exists_L2Data D k).some

/-- `L²_φ(Λᵏ)`, the Hilbert space of `k`-forms with the `g_φ` inner product. -/
abbrev L2F (D : G2Datum) (k : ℕ) : Type := (l2d D k).L

/-- The identification `H⁰(Λᵏ) ≃ L²_φ(Λᵏ)`. -/
noncomputable abbrev toL2 (D : G2Datum) (k : ℕ) : HF D.toSevenManifold k 0 ≃L[ℝ] L2F D k :=
  (l2d D k).e

/-- The class in `L²_φ(Λᵏ)` of a (smooth) form. -/
noncomputable abbrev smL (D : G2Datum) (k : ℕ) (w : TauCeti.RoughForm 𝓘₇ D.M ℝ k) : L2F D k :=
  toL2 D k (smH D.toSevenManifold k 0 w)

/-- **Lemma. The `L²` pairing with a smooth form is transposition.** For a smooth `k`-form
`w'` there is a test section `ψ` (the density-valued functional `⟨·, w'⟩_{g_φ} ⊗ normVol`) such that
`⟪u, [w']⟫ = (toDistribution u) ψ` for every `u ∈ H⁰(Λᵏ)`. This is the bridge between the `L²`
structure and the distributional regularity theorems
(`Elliptic.memSobolev_of_memSobolev_localOperatorDualCLM`).
Proof plan: `ψ x = (normVol density at x) ⊗ (v ↦ innerKφ (φ x) v (w' x))`, a smooth test (the
Riemannian density of `g_φ` is smooth: `TauCeti.riemannianVolume`, `integralDensity`); both sides
are continuous in `u` (`continuous_toDistribution_apply`) and agree on smooth `u`
(`L2Data.smooth`, `BundleDistribution.ofSection_apply`, `integralDensity` = `∫ dnormVol` up to the
normalising constant), hence everywhere (`smH_dense`). The same smooth density appears in the lemma
for `solvOps_intU` (route document of `SolvInstOps`); share it. -/
theorem l2_transpose (D : G2Datum) (k : ℕ) (w' : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hw' : TauCeti.IsSmoothForm 𝓘₇ ∞ w') :
    ∃ ψ : BundleTest 𝓘(ℝ, CoordinateSpace 7) (FormFibre k →L[ℝ] ℝ) (TestBundle D.toSevenManifold k),
      ∀ u : HF D.toSevenManifold k 0,
        ⟪toL2 D k u, smL D k w'⟫ = (formSCP D.toSevenManifold k).toDistribution 0 u ψ :=
  L2TAux.l2_transpose_gen D k (toL2 D k) (l2d D k).smooth w' hw'

/-- On smooth forms the inner product of `L²_φ` is the `g_φ`-pairing. -/
theorem inner_smL (D : G2Datum) {k : ℕ} (w w' : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) (hw' : TauCeti.IsSmoothForm 𝓘₇ ∞ w') :
    ⟪smL D k w, smL D k w'⟫ = ∫ z, pairK D w w' z ∂Models.normVol D :=
  (l2d D k).smooth w w' hw hw'

end Existence
end EinsteinSmallDiameter
