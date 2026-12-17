import EinsteinSmallDiameter.Approx.Solution
import EinsteinSmallDiameter.Approx.Maps

/-!
# Decomposition of `exists_approxSolution`

`exists_approxSolution` (`Solution.lean`) = (analytic part on the two covers) + (gluing to `M`). This file
splits it:

* `CoverForms I K` — the approximate solution described on L3's two covers: a form `φB` on the bulk cover,
  forms `φC F` on the core cover of each family, invariant under `Π̂`, resp. `coreGroup`, compatible on the
  overlap through L3's identification `ν`, with the properties of `ApproxSolution` stated on the covers;
* `exists_coverForms` — the analytic heart (radial gauge lemma, splitting, external-part lemma, matching lemma,
  core-structure lemma, closeness and shell torsion); not provable without AH4 and the explicit near-plane
  identification (see its docstring);
* `approxSolution_of_coverForms` — the gluing (descent + `glueInl`/`glueInr`) and the transfer of the
  pointwise and chart statements through the local diffeomorphisms `bulkMap`, `coreMap` (naturality of
  `d`, `Θ`, `formNorm`, positivity); generic, medium;
* `exists_approxSolution'` — the statement of `exists_approxSolution`, from the two statements above.
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable (I : ConstructionInput)

/-- The torsion `T₁(ω) = dω − τ₀Θ(ω)` of a 3-form on any manifold modelled on `ℝ⁷`. -/
noncomputable def torsionOf {X : Type} [TopologicalSpace X] [ChartedSpace E7 X] (τ₀ : ℝ)
    (om : TauCeti.RoughForm 𝓘(ℝ, E7) X ℝ 3) (x : X) : Alt 4 :=
  atPoint (k := 4) (TauCeti.mextDeriv om) x - τ₀ • Theta (atPoint om x)

/-- **Compatibility on the overlap.** Near every overlap point `q` (`g_s r_Y(q) > R`, `ν_F(q) = [p]`) there is a
smooth local lift `ℓ` of `ν_F` to the bulk cover with `ℓ(q) = p` along which `φB` pulls back to `φC F`. -/
def CoverCompatible (φB : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3)
    (φC : Fam → TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3) : Prop :=
  ∀ F (q : CoreCover I.P I.AH) (p : BulkCover I.D), I.P.R < I.P.gs * I.AH.r q.1.2 →
    I.N.ν F q = Quotient.mk _ p →
    ∃ U : Set (CoreCover I.P I.AH), IsOpen U ∧ q ∈ U ∧ ∃ ℓ : CoreCover I.P I.AH → BulkCover I.D,
      ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ U ∧ ℓ q = p ∧
      (∀ q' ∈ U, I.N.ν F q' = Quotient.mk _ (ℓ q')) ∧
      ∀ q' ∈ U, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ φB) q' = atPoint (φC F) q'

/-- **The approximate solution on the two covers** (fields mirror `ApproxSolution`, with `φB`, `φC F` in place
of the pull-backs of `φ` by `bulkMap`, `coreMap F`). -/
structure CoverForms (K : ℝ → ℝ) where
  φB : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3
  φC : Fam → TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3
  smoothB : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φB
  smoothC : ∀ F, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (φC F)
  positiveB : ∀ p, IsPositive (atPoint φB p)
  positiveC : ∀ F q, IsPositive (atPoint (φC F) q)
  /-- `Π̂`-invariance: `g^*φB = φB`. -/
  invB : ∀ (g : Pihat) (p : BulkCover I.D),
    atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p' : BulkCover I.D ↦ g • p') φB) p = atPoint φB p
  /-- `coreGroup`-invariance. -/
  invC : ∀ F (g : coreGroup) (q : CoreCover I.P I.AH),
    atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') (φC F)) q =
      atPoint (φC F) q
  compat : CoverCompatible I φB φC
  φ₁ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3
  φ₁_eq : ∀ q, atPoint (k := 4) (TauCeti.mextDeriv
      (fun q ↦ phiProd I.P I.AH q + Scales.mt I.P • φ₁ q)) q =
    Scales.τ₀ I.P • atPoint (k := 4) (psiProd I.P I.AH) q
  bulk_eq : ∀ p : BulkCover I.D, 2 * Scales.rc I.P ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) →
    atPoint φB p = atPoint (phiAdd I) p
  core_eq : ∀ F (q : CoreCover I.P I.AH), I.P.gs * I.AH.r q.1.2 ≤ Scales.rc I.P →
    atPoint (φC F) q = atPoint (phiProd I.P I.AH) q + Scales.mt I.P • atPoint φ₁ q +
      aCore I F q • w12 (lam I.P I.AH 0 q) (w11 (lam I.P I.AH 1 q) (lam I.P I.AH 2 q))
  err : ℝ
  close : ∀ F (q : CoreCover I.P I.AH), I.P.gs * I.AH.r q.1.2 ≤ 2 * Scales.rc I.P →
    formNorm (atPoint (phiProd I.P I.AH) q) (atPoint (φC F) q - atPoint (phiProd I.P I.AH) q) ≤ err
  shell_torsionC : ∀ F (q : CoreCover I.P I.AH), Scales.rc I.P ≤ I.P.gs * I.AH.r q.1.2 →
    formNorm (atPoint (φC F) q) (torsionOf (Scales.τ₀ I.P) (φC F) q) ≤ |Scales.τ₀ I.P| * err
  shell_torsionB : ∀ p : BulkCover I.D, Scales.rc I.P ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) →
    rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) ≤ 2 * Scales.rc I.P →
    formNorm (atPoint φB p) (torsionOf (Scales.τ₀ I.P) φB p) ≤ |Scales.τ₀ I.P| * err
  close3 : ∀ (F : Fam) (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), 0 < s → ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
    (∀ p ∈ Metric.ball (0 : E7) 1, I.P.gs * I.AH.r (Φ p).1.2 ≤ 2 * Scales.rc I.P ∧
      s ≤ max I.P.gs (I.P.gs * I.AH.r (Φ p).1.2)) →
    holderENormOn 3 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) ≤
      ENNReal.ofReal A →
    (∀ p ∈ Metric.ball (0 : E7) 1, ∀ v : E7,
      A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) v‖ ^ 2) →
    (∀ p ∈ Metric.ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p)) →
    holderENormOn 3 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ 3 •
      (chartReading Φ (φC F) p - chartReading Φ (phiProd I.P I.AH) p)) ≤ ENNReal.ofReal (K A * err)
  shell_torsion3 : ∀ (F : Fam) (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), 0 < s →
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
    (∀ p ∈ Metric.ball (0 : E7) 1, Scales.rc I.P / 2 ≤ I.P.gs * I.AH.r (Φ p).1.2 ∧
      I.P.gs * I.AH.r (Φ p).1.2 ≤ 2 * Scales.rc I.P ∧ s ≤ max I.P.gs (I.P.gs * I.AH.r (Φ p).1.2)) →
    holderENormOn 3 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) ≤
      ENNReal.ofReal A →
    (∀ p ∈ Metric.ball (0 : E7) 1, ∀ v : E7,
      A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) v‖ ^ 2) →
    (∀ p ∈ Metric.ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p)) →
    holderENormOn 2 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ 4 •
      chartReading Φ (torsionOf (Scales.τ₀ I.P) (φC F)) p) ≤
      ENNReal.ofReal (K A * |Scales.τ₀ I.P| * err)

end Approx
end EinsteinSmallDiameter
