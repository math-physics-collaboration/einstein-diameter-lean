import EinsteinSmallDiameter.Approx.VolumeDefs
import EinsteinSmallDiameter.Approx.VolumeBulkAux1
import EinsteinSmallDiameter.Approx.VolumeBulkAux2
import EinsteinSmallDiameter.Approx.VolumeBulkAux3
import EinsteinSmallDiameter.Approx.VolumeBulkAux5
import EinsteinSmallDiameter.Approx.VolumeGeneric
import EinsteinSmallDiameter.Approx.VolumeBase
import EinsteinSmallDiameter.Approx.ShellBoundsDiam
import EinsteinSmallDiameter.Approx.BulkTorsionDefs
import EinsteinSmallDiameter.Existence.E7Measure
import EinsteinSmallDiameter.G2.HodgeSetup

/-!
# Volume of bulk regions, one member

For one approximate solution `S` (any input `I`) and a measurable set
`B ⊆ ℝ⁶` of coordinates of `H` (inside `{rmin > R}`), the part of `M` over `B`, `bulkOver I B = bulkMap(π⁻¹ B)`, has
`g_app`-volume

* `≤ √Cm⁷ · 2πg_sL_T²L₂²L₃² · Leb(B)` if `g_app(d bulkMap v) ≤ Cm·(θ̃² + Σeⁱ²)(v)` over `B` (`bulkVol_upper`);
* `≥ √c⁷ · 2πg_sL_T²L₂²L₃² · Leb(B)` if `c·(θ̃² + Σeⁱ²) ≤ g_app(d bulkMap ·)` over `B` and `B` is `Π̂`-wandering
  (`bulkVol_lower`).

`2πg_sL_T²L₂²L₃²` is the coframe volume of `π⁻¹(B)` per unit of `Leb(B)`: fibre `θ̃(ξ) = g_s` over `t ∈ [0, 2π)`, base
`|det(L_a ηᵃ)| = L_T²L₂²L₃²` (`det η = 1` in the coordinates `y`). Lemmas: `bulkMap_eq_iff` (injectivity modulo `Π̂`),
`bulk_param_cover` (countable parametrisation by local sections and the circle action), `bulk_cofr_det` (the
Jacobian in the coframe), and the two assemblies.
-/

open MeasureTheory Set Filter
open scoped ENNReal Manifold Topology ContDiff

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The first six coordinates of a vector of `ℝ⁷` (the base coordinates of the bulk parametrisation). -/
noncomputable def first6 (x : E7) : E6 := WithLp.toLp 2 (fun i : Fin 6 ↦ E7.coord i.castSucc x)

/-- The part of `M` over a set `B` of coordinates of `H`: `bulkMap(π⁻¹ B)`. -/
noncomputable def bulkOver (I : ConstructionInput) (B : Set E6) : Set I.sevenManifold.M :=
  bulkMap I '' {p | toE6 (bulkProj I.D p) ∈ B}

/-- `bulkMap` is injective modulo `Π̂`: `bulkMap p = glueInl [p]`, `glueInl` is injective
(Tau Ceti `OpenPartialHomeomorph.glueInl_inj`) and `[p] = [q]` in the orbit quotient means `q = g • p`
(`Quotient.exact`, `MulAction.orbitRel`; mind the direction of the orbit relation). -/
theorem bulkMap_eq_iff (I : ConstructionInput) (p q : BulkCover I.D) (h : bulkMap I p = bulkMap I q) :
    ∃ g : Pihat, q = g • p :=
  vbulk_eq_iff I p q h

/-- Countable parametrisation of `π⁻¹(B)` by local sections and the circle action.
Proof plan: the base points `toE6.symm z`, `z ∈ B`, lie in `Hcirc` (`rmin_pos_iff`, `R > 0`); for each, `D.local_section`
gives an open `U ∋ b` and a section `σ` smooth on `U`; `E6` is second countable, so countably many `U_n` cover `B`;
`B_n = B ∩ U_n \ ⋃_{m<n} U_m` (`disjointed`). Put `S n = {x : first6 x ∈ B_n ∧ x₆ ∈ [0, 2π)}` (`x₆ = E7.coord 6 x`) and
`f n x = ⟨D.rot x₆ (σ_n(toE6.symm(first6 x))), _⟩` (membership in `BulkCover`: `rTot` is `rot`-invariant, `D.proj_rot`;
outside `U_n` use a junk value, e.g. `if … then … else` with a fixed point of `BulkCover`; only points of `S n` matter,
and smoothness at `x ∈ S n` is checked on the open set `{first6 ∈ U_n}`).
* `volume (S n) = 2π·volume (B_n)` (product of `B_n` and an interval: `EuclideanSpace.volume_preserving_measurableEquiv`,
  `Measure.pi`/`Measure.prod`), and `∑ volume (B_n) = volume B`.
* Cover: `p` over `b ∈ B_n` equals `rot t (σ_n b)` (`D.fibre_orbit`), `t` reduced mod `2π` (`rot_add`, `rot_two_pi`).
* Joint injectivity: same base point forces `n = m` (`B_n` disjoint) and `rot t (σ b) = rot t' (σ b)` with
  `t, t' ∈ [0, 2π)` forces `t = t'` (`D.rot_free`).
* Local injectivity near `x ∈ S n`: on `{first6 ∈ U_n, |x₆ − x₆(x)| < π}` the same argument.
* Smoothness: `rot_smooth_joint`, `σ_n` smooth on `U_n`, `toE6.symm` smooth (`HSmooth`).
* `bulkProj ∘ f n = toE6.symm ∘ first6` near `x` (`proj_rot`, section property), and
  `θ̃(d f n (e₆)) = θ̃(d/dt rot_t p) = g_s` (`D.θ_generator`, chain rule through `rot`). -/
theorem bulk_param_cover (I : ConstructionInput) (B : Set E6) (hB : MeasurableSet B)
    (hR : ∀ z ∈ B, I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z)) :
    ∃ (f : ℕ → E7 → BulkCover I.D) (S : ℕ → Set E7),
      (∀ n, MeasurableSet (S n)) ∧
      (∑' n, volume (S n)) = ENNReal.ofReal (2 * Real.pi) * volume B ∧
      {p : BulkCover I.D | toE6 (bulkProj I.D p) ∈ B} = ⋃ n, f n '' S n ∧
      (∀ n m x y, x ∈ S n → y ∈ S m → f n x = f m y → n = m ∧ x = y) ∧
      ∀ n, ∀ x ∈ S n, first6 x ∈ B ∧ ContMDiffAt 𝓘₇ 𝓘₇ ∞ (f n) x ∧ (∃ V ∈ 𝓝 x, InjOn (f n) V) ∧
        (∀ᶠ y in 𝓝 x, toE6 (bulkProj I.D (f n y)) = first6 y) ∧
        atPoint (thetaCover I.D).val (f n x) ![mfderiv 𝓘₇ 𝓘₇ (f n) x (E7.e 6)] = I.P.gs :=
  vbx_param_cover I B hB hR

/-- The Jacobian of a parametrisation in the bulk coframe.
Proof plan: the matrix of `cofr(f x) ∘ df_x` in the standard basis (`E7.e`): row `0` is `θ̃(df eⱼ)`, rows `a = 1..6` are
`eᵃ(df eⱼ) = L_a ηᵃ(d(bulkProj ∘ f) eⱼ)` (`coframeCover = mpullback bulkProj (coframe P ·)`, `coframe = L_a • eta a`,
chain rule `mfderiv_comp`) and `bulkProj ∘ f = toE6.symm ∘ first6` near `x` (`hproj`, `Filter.EventuallyEq.mfderiv_eq`),
so column `6` is `(g_s, 0, …, 0)` (`first6 (e 6) = 0`, `hθ`) and the lower-left `6×6` block is `diag(L_T,L₂,L₃,L₂,L₃,L_T)`
times the coordinate matrix of `η` at `y = toE6.symm(first6 x)`: rows `dy¹ − y²dy³ − y⁴dy⁵`, `dy²`, …, `dy⁵`,
`dy⁶ − y²dy⁵ − y³dy⁴` (`eta`, `etaLin`, `Construction/Coframe.lean`), determinant `1`. Laplace expansion along column
`6` (`Matrix.det_succ_column`), `LinearMap.det_toMatrix`. -/
theorem bulk_cofr_det (I : ConstructionInput) (f : E7 → BulkCover I.D) (x : E7)
    (hf : MDifferentiableAt 𝓘₇ 𝓘₇ f x)
    (hproj : ∀ᶠ y in 𝓝 x, toE6 (bulkProj I.D (f y)) = first6 y)
    (hθ : atPoint (thetaCover I.D).val (f x) ![mfderiv 𝓘₇ 𝓘₇ f x (E7.e 6)] = I.P.gs) :
    |((cofr I (f x)).comp (mfderiv 𝓘₇ 𝓘₇ f x)).det| =
      I.P.gs * I.P.LT ^ 2 * I.P.L2 ^ 2 * I.P.L3 ^ 2 :=
  vbx_cofr_det I f x hf hproj hθ

variable {I : ConstructionInput} {K : ℝ → ℝ}

/-- **Lemma (assembly, upper bound).** Proof plan: `bulk_param_cover` gives `(f n, S n)`; `bulkOver I B =
⋃ (bulkMap ∘ f n) '' S n`; the volume of `{z | z.ofWithMetric ∈ ·}` of a union is at most the sum
(`measure_iUnion_le`); for each `n` apply `vg_image_le_lintegral` to `F = toWithMetric ∘ bulkMap ∘ f n` with the basis
`eb.toBasis` (`eb.toBasis.addHaar = volume`: `OrthonormalBasis.addHaar_eq_volume`; local injectivity: `bulkMap` is a
local homeomorphism (`bulkMap_localDiffeo`) and `f n` is locally injective). Pointwise: the Gram matrix of the
Riemannian Jacobian is `formInner(φ_app)(dF eᵢ, dF eⱼ)` (`Assembly.formMetricOf_inner`, `mfderiv` of `toWithMetric`
is the identity, `mfderiv_comp`); `vg_det_gram_le` with `B₂(u,v) = ⟪cofr u, cofr v⟫` and the hypothesis `hcmp`
(`coframeSq p v = ‖cofr I p v‖²`, `EuclideanSpace.norm_sq_eq`) gives `J ≤ √Cm⁷ |det(cofr ∘ df)|`
(`det` of a Gram matrix `(Aeᵢ·Aeⱼ)` is `det(A)²`), `= √Cm⁷ g_sL_T²L₂²L₃²` by `bulk_cofr_det`; finally
`∑ volume (S n) = 2π volume B`. -/
theorem bulkVol_upper (S : ApproxSolution I (l4Inputs I) K) (hgs : I.P.gs < I.P.LT)
    (hLb : I.P.LT < Scales.Lb I.P) (hτ : Scales.τ₀ I.P ≠ 0) (B : Set E6) (hB : MeasurableSet B)
    (hR : ∀ z ∈ B, I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z)) (Cm : ℝ) (hCm : 0 ≤ Cm)
    (hcmp : ∀ p : BulkCover I.D, toE6 (bulkProj I.D p) ∈ B → ∀ v : E7,
      Assembly.formInner (atPoint S.φ (bulkMap I p)) (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v)
        (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v) ≤ Cm * coframeSq p v) :
    rvol (S.datum hgs hLb hτ) {z | z.ofWithMetric ∈ bulkOver I B} ≤
      ENNReal.ofReal (Real.sqrt Cm ^ 7 * (2 * Real.pi * I.P.gs * I.P.LT ^ 2 * I.P.L2 ^ 2 * I.P.L3 ^ 2)) *
        volume B :=
  vbx_vol_upper S hgs hLb hτ B hB hR Cm hCm hcmp

/-- **Lemma (assembly, lower bound).** Proof plan: as `bulkVol_upper`, with equalities: the maps
`F n = toWithMetric ∘ bulkMap ∘ f n` are injective on `S n` and have pairwise disjoint images: if
`bulkMap (f n x) = bulkMap (f m y)` then `f m y = g • f n x` (`bulkMap_eq_iff`), so the base points satisfy
`toE6.symm (first6 y) = g (toE6.symm (first6 x))` (`D.proj_lift`, `actPihat`), both in `B`, hence `g = 1` by `hwand`
(`g ≠ 1` would send a point of `B` into `B`), and then `n = m`, `x = y` (`bulk_param_cover`, joint injectivity).
Images are measurable (`MeasurableSet.image_of_continuousOn_injOn_chartedSpace`, as in Tau Ceti `ChangeOfVariables`),
so `rvol(bulkOver B) = ∑ rvol(F n '' S n)` (`measure_iUnion`), each `= ∫_{S n} J` (Tau Ceti
`Module.Basis.setLIntegral_riemannianVolume_image_of_injOn`), and `J ≥ √c⁷ |det(cofr ∘ df)|` by `vg_det_gram_le` with
the roles of the forms exchanged (`B₁ = c⟪cofr·,cofr·⟫ ≤ B₂ = formInner(φ_app)`). -/
theorem bulkVol_lower (S : ApproxSolution I (l4Inputs I) K) (hgs : I.P.gs < I.P.LT)
    (hLb : I.P.LT < Scales.Lb I.P) (hτ : Scales.τ₀ I.P ≠ 0) (B : Set E6) (hB : MeasurableSet B)
    (hR : ∀ z ∈ B, I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm z))
    (hwand : ∀ π ∈ Pihat, π ≠ 1 → ∀ z ∈ B, toE6 ((π : H → H) (toE6.symm z)) ∉ B) (c : ℝ) (hc : 0 ≤ c)
    (hcmp : ∀ p : BulkCover I.D, toE6 (bulkProj I.D p) ∈ B → ∀ v : E7,
      c * coframeSq p v ≤ Assembly.formInner (atPoint S.φ (bulkMap I p)) (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v)
        (mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v)) :
    ENNReal.ofReal (Real.sqrt c ^ 7 * (2 * Real.pi * I.P.gs * I.P.LT ^ 2 * I.P.L2 ^ 2 * I.P.L3 ^ 2)) *
        volume B ≤ rvol (S.datum hgs hLb hτ) {z | z.ofWithMetric ∈ bulkOver I B} :=
  vbx_vol_lower S hgs hLb hτ B hB hR hwand c hc hcmp

end Approx
end EinsteinSmallDiameter
