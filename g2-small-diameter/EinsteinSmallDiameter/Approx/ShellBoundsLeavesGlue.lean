import EinsteinSmallDiameter.Approx.SolutionParts
import EinsteinSmallDiameter.Approx.ShellSplitAux2
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesGlueAux5

/-!
# Gluing forms on `M` from the two covers

Proves `approxSolution_of_coverForms_pull` (statement of
`ShellBounds.approxSolution_of_coverForms_pull`) from the lemmas below, and provides the gluing used by the assembly
of `coverFormsT_of_shellData` (`ShellBoundsLeavesAssembly.lean`).

`M = Glued I.glueMap` is covered by `bulkMap : BulkCover → M` (on `{r_M > R}`) and `coreMap F : CoreCover → M` (on
`{r_M < r₁}`), all local diffeomorphisms. A form on `M` is given by forms on the two covers that are invariant and agree
through local lifts on the overlap. Lemmas:
* `sblg_bulkMap_eq`, `sblg_coreMap_eq`, `sblg_coreMap_eq_bulkMap`: when two cover points have the same image in `M`;
* `sblg_descend`: the generic two-piece descent (pointwise push-forward, well defined by the compatibilities, smooth by
  local inverses);
* `sblg_glue`: its instance for `M` (invariance under `Π̂`, `coreGroup`; compatibility through local lifts of `ν`);
* `sblg_compat_of_M`: any form on `M` pulls back to compatible forms on the covers;
* `sblg_positive`, `sblg_shellTorsion`: the two fields of `ApproxSolution` that need naturality.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable (I : ConstructionInput)

/-- **Lemma.** Two bulk-cover points with the same image in `M` differ by an element of `Π̂`
(`glueInl` is injective, `Quotient.exact`, `MulAction.orbitRel`). -/
theorem sblg_bulkMap_eq {p p' : BulkCover I.D} (h : bulkMap I p = bulkMap I p') : ∃ g : Pihat, g • p = p' :=
  sblga_bulkMap_eq I h

/-- **Lemma.** Two core-cover points with the same image in `M` lie over the same family and differ by an
element of `coreGroup` (`glueInr` is injective, `famCore` is the composite of two sum inclusions, `Quotient.exact`). -/
theorem sblg_coreMap_eq {F F' : Fam} {q q' : CoreCover I.P I.AH} (h : coreMap I F q = coreMap I F' q') :
    F = F' ∧ ∃ g : coreGroup, g • q = q' :=
  sblga_coreMap_eq I h

/-- **Lemma.** A core point and a bulk point with the same image in `M`: the core point lies in the source
`{g_s r_Y > R}` of the gluing map and `ν_F(q) = [p]` (Tau Ceti `glueInl = glueInr` iff the core point is in the source
and is mapped to the bulk point, `glueFun_famCore`). Converse of `coreMap_bulkMap`. -/
theorem sblg_coreMap_eq_bulkMap {F : Fam} {q : CoreCover I.P I.AH} {p : BulkCover I.D}
    (h : coreMap I F q = bulkMap I p) :
    I.P.R < I.P.gs * I.AH.r q.1.2 ∧ I.N.ν F q = Quotient.mk _ p :=
  sblga_coreMap_eq_bulkMap I h

/-- **Lemma (generic descent of forms, two pieces).** Let `f : N₁ → M` and `h i : N₂ → M` be local
diffeomorphisms of `7`-manifolds whose images cover `M`, the bulk-type piece only through an open set `V ⊆ N₁`, and let
`om₁` on `N₁`, `om₂ i` on `N₂` be smooth `k`-forms that are compatible wherever two points have the same image: through
local maps `ℓ` intertwining the projections (`f ∘ ℓ = f`, `f ∘ ℓ = h i`, `h i' ∘ ℓ = h i` near the point) along which the
forms pull back to each other. Then there is a smooth `k`-form `om` on `M` with `f^*om = om₁` on `V` and `(h i)^*om = om₂ i`.
Proof plan: `om(x) := om₁(p)∘(Df_p)⁻¹` for some `p ∈ V` with `f p = x`, else `om₂ i (q)∘(Dh_q)⁻¹` (choice); well defined:
`Df_{p'}∘Dℓ_p = Df_p` (chain rule, `f∘ℓ = f` near `p`, `Filter.EventuallyEq.mfderiv_eq`) and `om₁(p) = om₁(p')∘Dℓ_p`, so the
two push-forwards agree (same for the mixed and core–core cases); smooth: near `x = f p` the form is `σ^*om₁` for the local
inverse `σ` of `f` (`IsLocalDiffeomorphAt.localInverse`, `ContMDiffAt.mpullback_form`); the identities `f^*om = om₁`,
`h^*om = om₂` hold by construction. -/
theorem sblg_descend {M N₁ N₂ : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M]
    [TopologicalSpace N₁] [ChartedSpace E7 N₁] [IsManifold 𝓘(ℝ, E7) ∞ N₁]
    [TopologicalSpace N₂] [ChartedSpace E7 N₂] [IsManifold 𝓘(ℝ, E7) ∞ N₂] {ι : Type} {k : ℕ}
    (f : N₁ → M) (h : ι → N₂ → M) (hf : IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ f)
    (hh : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (h i)) (V : Set N₁) (hV : IsOpen V)
    (om₁ : TauCeti.RoughForm 𝓘(ℝ, E7) N₁ ℝ k) (om₂ : ι → TauCeti.RoughForm 𝓘(ℝ, E7) N₂ ℝ k)
    (hom₁ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ om₁) (hom₂ : ∀ i, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (om₂ i))
    (hcov : ∀ x : M, (∃ p ∈ V, f p = x) ∨ ∃ i q, h i q = x)
    (h11 : ∀ p ∈ V, ∀ p' ∈ V, f p = f p' → ∃ U : Set N₁, IsOpen U ∧ p ∈ U ∧ ∃ ℓ : N₁ → N₁,
      ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ U ∧ ℓ p = p' ∧ (∀ y ∈ U, f (ℓ y) = f y) ∧
      ∀ y ∈ U, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ om₁) y = atPoint om₁ y)
    (h12 : ∀ p ∈ V, ∀ i q, h i q = f p → ∃ U : Set N₂, IsOpen U ∧ q ∈ U ∧ ∃ ℓ : N₂ → N₁,
      ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ U ∧ ℓ q = p ∧ (∀ y ∈ U, f (ℓ y) = h i y) ∧
      ∀ y ∈ U, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ om₁) y = atPoint (om₂ i) y)
    (h22 : ∀ i i' q q', h i q = h i' q' → ∃ U : Set N₂, IsOpen U ∧ q ∈ U ∧ ∃ ℓ : N₂ → N₂,
      ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ U ∧ ℓ q = q' ∧ (∀ y ∈ U, h i' (ℓ y) = h i y) ∧
      ∀ y ∈ U, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ (om₂ i')) y = atPoint (om₂ i) y) :
    ∃ om : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ k, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ om ∧
      (∀ p ∈ V, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) f om) p = atPoint om₁ p) ∧
      ∀ i q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (h i) om) q = atPoint (om₂ i) q :=
  sblga_descend f h hf hh V hV om₁ om₂ hom₁ hom₂ hcov h11 h12 h22

/-- **Lemma (`sblg_descend` for `M`).** A smooth `k`-form `omB` on the bulk cover, `Π̂`-invariant on `{r > a}`,
and smooth `coreGroup`-invariant forms `omC F` on the core cover, compatible through local lifts of `ν_F` at the overlap
points with `g_s r_Y > a` (`R ≤ a < r₁`), glue to a smooth form on `M` whose pull-back by `bulkMap` is `omB` on `{r > a}`
and by `coreMap F` is `omC F`.
Proof plan: `sblg_descend` with `V = {r > a}` (open), `f = bulkMap`, `h = coreMap`; covering: `r_M x < r₁` gives a core
point (`coreMap_onto`), `r_M x ≥ r₁ > a ≥ R` a bulk point in `V` (`bulkMap_onto`, `bulkMap_radius`); `h11` from
`sblg_bulkMap_eq` with `ℓ = (g • ·)` (smooth action, `bulkMap_invariant`, `invB`); `h22` from `sblg_coreMap_eq` with
`ℓ = (g • ·)`; `h12` from `sblg_coreMap_eq_bulkMap` (then `g_s r_Y(q) = r(p) > a` by `coreMap_radius`, `bulkMap_radius`),
`compat`, with `U` shrunk to `U ∩ {g_s r_Y > R}` so that `bulkMap ∘ ℓ = coreMap F` there (`coreMap_bulkMap`). -/
theorem sblg_glue {k : ℕ} (a : ℝ) (ha : I.P.R ≤ a) (ha1 : a < I.P.r1)
    (omB : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ k)
    (omC : Fam → TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k)
    (hB : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ omB) (hC : ∀ F, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (omC F))
    (invB : ∀ (g : Pihat) (p : BulkCover I.D), a < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) →
      atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p' : BulkCover I.D ↦ g • p') omB) p = atPoint omB p)
    (invC : ∀ F (g : coreGroup) (q : CoreCover I.P I.AH),
      atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') (omC F)) q =
        atPoint (omC F) q)
    (compat : ∀ F (q : CoreCover I.P I.AH) (p : BulkCover I.D), a < I.P.gs * I.AH.r q.1.2 →
      I.N.ν F q = Quotient.mk _ p →
      ∃ U : Set (CoreCover I.P I.AH), IsOpen U ∧ q ∈ U ∧ ∃ ℓ : CoreCover I.P I.AH → BulkCover I.D,
        ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ U ∧ ℓ q = p ∧ (∀ q' ∈ U, I.N.ν F q' = Quotient.mk _ (ℓ q')) ∧
        ∀ q' ∈ U, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ omB) q' = atPoint (omC F) q') :
    ∃ om : TauCeti.RoughForm 𝓘(ℝ, E7) I.sevenManifold.M ℝ k, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ om ∧
      (∀ p : BulkCover I.D, a < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) →
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) om) p = atPoint omB p) ∧
      ∀ F (q : CoreCover I.P I.AH),
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap I F) om) q = atPoint (omC F) q :=
  sblga_glue I a ha ha1 omB omC hB hC invB invC compat

/-- Every point of the bulk cover has `r > R` (`BulkCover = {rTot > R}`, `rTot = rmin ∘ proj`). -/
theorem sblg_bulk_r_gt (p : BulkCover I.D) : I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) :=
  p.2

/-- **Lemma (naturality of the cover forms of a form on `M`).** For every smooth `k`-form `om` on `M`, the
pull-backs `bulkMap^*om` and `coreMap F^*om` are compatible on the overlap in the sense of `CoverCompatible`
(for `k = 3`; stated for all `k`): through the local lift `ℓ` of `lift_exists` (shrunk to `{g_s r_Y > R}`),
`bulkMap ∘ ℓ = coreMap F` near `q` (`coreMap_bulkMap`), hence `ℓ^*bulkMap^*om = coreMap F^*om` there
(`TauCeti.mpullback_comp`-type chain rule on the open set, `Filter.EventuallyEq.mfderiv_eq`). -/
theorem sblg_compat_of_M {k : ℕ} (om : TauCeti.RoughForm 𝓘(ℝ, E7) I.sevenManifold.M ℝ k)
    (F : Fam) (q : CoreCover I.P I.AH) (p : BulkCover I.D) (hq : I.P.R < I.P.gs * I.AH.r q.1.2)
    (hν : I.N.ν F q = Quotient.mk _ p) :
    ∃ U : Set (CoreCover I.P I.AH), IsOpen U ∧ q ∈ U ∧ ∃ ℓ : CoreCover I.P I.AH → BulkCover I.D,
      ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ U ∧ ℓ q = p ∧ (∀ q' ∈ U, I.N.ν F q' = Quotient.mk _ (ℓ q')) ∧
      ∀ q' ∈ U, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ
        (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) om)) q' =
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap I F) om) q' :=
  sblga_compat_of_M I om F q p hq hν

/-- **The glued form of cover forms** (from `sblg_glue` with `a = R`). -/
theorem sblg_glue_coverForms {K : ℝ → ℝ} (Cf : CoverForms I K) :
    ∃ φ : TauCeti.RoughForm 𝓘(ℝ, E7) I.sevenManifold.M ℝ 3, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ ∧
      (∀ p, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) φ) p = atPoint Cf.φB p) ∧
      ∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap I F) φ) q = atPoint (Cf.φC F) q := by
  obtain ⟨φ, hs, hB, hC⟩ := sblg_glue I I.P.R le_rfl I.P.R_lt_r1 Cf.φB Cf.φC Cf.smoothB Cf.smoothC
    (fun g p _ ↦ Cf.invB g p) Cf.invC (fun F q p hq hν ↦ Cf.compat F q p hq hν)
  exact ⟨φ, hs, fun p ↦ hB p (sblg_bulk_r_gt I p), hC⟩

/-- **Lemma (positivity of the glued form).** If `bulkMap^*φ = φB` and `coreMap F^*φ = φC F` for cover
forms, then `φ` is positive everywhere. Proof: every `x` is `coreMap F q` (`r_M x < r₁`, `coreMap_onto`) or `bulkMap p`
(`r_M x ≥ r₁ > R`, `bulkMap_onto`); at such a point `φC F q = (Dh_q)^*φ(x)` with `Dh_q` invertible (local diffeomorphism),
and positivity is invariant under invertible pull-back (`PackageFieldsAux.isPositive_pullAlt` with the inverse). -/
theorem sblg_positive {K : ℝ → ℝ} (Cf : CoverForms I K) (φ : TauCeti.RoughForm 𝓘(ℝ, E7) I.sevenManifold.M ℝ 3)
    (hB : ∀ p, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) φ) p = atPoint Cf.φB p)
    (hC : ∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap I F) φ) q = atPoint (Cf.φC F) q) :
    ∀ x, IsPositive (φ x) :=
  sblga_positive I Cf φ hB hC

/-- **Lemma (shell torsion of the glued form, pointwise).** For `x` with
`r_c ≤ r_M(x) ≤ 2r_c`: if `r_M x < r₁`, `x = coreMap F q` with `g_s r_Y(q) = r_M x ≥ r_c` and the bound is
`Cf.shell_torsionC`; otherwise `x = bulkMap p` with `r(p) = r_M x ∈ [r_c, 2r_c]` and the bound is `Cf.shell_torsionB`.
Transfer: `T₁` is natural under local diffeomorphisms (`TauCeti.mpullback_mextDeriv`, `ThetaSmooth.Theta_pullAlt`;
compare `AtlasPartsAux3.apa_T1_pull`) and so is `formNorm` (`BlowupFlatAuxA1.bfA_formNorm_natural`). -/
theorem sblg_shellTorsion {K : ℝ → ℝ} (Cf : CoverForms I K)
    (φ : TauCeti.RoughForm 𝓘(ℝ, E7) I.sevenManifold.M ℝ 3) (hsm : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ)
    (hB : ∀ p, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) φ) p = atPoint Cf.φB p)
    (hC : ∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap I F) φ) q = atPoint (Cf.φC F) q) :
    ∀ x : I.sevenManifold.M, Scales.rc I.P ≤ I.rM x → I.rM x ≤ 2 * Scales.rc I.P →
      formNorm (φ x) (atPoint (k := 4) (TauCeti.mextDeriv φ) x - Scales.τ₀ I.P • Theta (φ x)) ≤
        |Scales.τ₀ I.P| * Cf.err :=
  sblga_shellTorsion I Cf φ hsm hB hC

/-- **`approxSolution_of_coverForms_pull`** (statement of `ShellBounds.approxSolution_of_coverForms_pull`; from
`sblg_glue_coverForms`, `sblg_positive`, `sblg_shellTorsion`; the other fields are those of `Cf` rewritten with
`bulkMap^*φ = φB`, `coreMap F^*φ = φC F`). -/
theorem sblg_approxSolution_pull {K : ℝ → ℝ} (Cf : CoverForms I K) :
    ∃ S : ApproxSolution I (l4Inputs I) K, S.err = Cf.err ∧
      ∀ p, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) S.φ) p = atPoint Cf.φB p := by
  obtain ⟨φ, hsm, hB, hC⟩ := sblg_glue_coverForms I Cf
  have hB' : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) φ = Cf.φB := funext fun p ↦ hB p
  have hC' : ∀ F, TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap I F) φ = Cf.φC F :=
    fun F ↦ funext fun q ↦ hC F q
  refine ⟨{ φ := φ
            smooth := hsm
            positive := sblg_positive I Cf φ hB hC
            φ₁ := Cf.φ₁
            φ₁_eq := Cf.φ₁_eq
            bulk_eq := fun p hp ↦ ?_
            core_eq := fun F q hq ↦ ?_
            err := Cf.err
            close := fun F q hq ↦ ?_
            shell_torsion := sblg_shellTorsion I Cf φ hsm hB hC
            close3 := ?_
            shell_torsion3 := ?_ }, rfl, hB⟩
  · show atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) φ) p = _
    rw [hB']
    exact Cf.bulk_eq p hp
  · show atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap I F) φ) q = _
    rw [hC' F]
    exact Cf.core_eq F q hq
  · show formNorm _ (atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap I F) φ) q - _) ≤ _
    rw [hC' F]
    exact Cf.close F q hq
  · intro F Φ s A hs hΦ hr h1 h2 h3
    show holderENormOn 3 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ 3 •
      (chartReading Φ (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap I F) φ) p -
        chartReading Φ (phiProd I.P I.AH) p)) ≤ _
    rw [hC' F]
    exact Cf.close3 F Φ s A hs hΦ hr h1 h2 h3
  · intro F Φ s A hs hΦ hr h1 h2 h3
    show holderENormOn 2 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ 4 • chartReading Φ
      (fun q ↦ atPoint (k := 4) (TauCeti.mextDeriv
          (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap I F) φ)) q -
        Scales.τ₀ I.P • Theta (atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap I F) φ) q)) p) ≤ _
    rw [hC' F]
    exact Cf.shell_torsion3 F Φ s A hs hΦ hr h1 h2 h3

end Approx
end EinsteinSmallDiameter
