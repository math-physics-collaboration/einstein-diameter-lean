import EinsteinSmallDiameter.Approx.DiamPartsAux6
import EinsteinSmallDiameter.Assembly.FormMetric
import EinsteinSmallDiameter.Approx.ShellBoundsDiamAux
import EinsteinSmallDiameter.Approx.AtlasPartsAux3
import EinsteinSmallDiameter.Approx.ShellBoundsDiamAux2
import EinsteinSmallDiameter.Approx.ShellBoundsDiamAux4Plus3

/-!
# The metric of `φ_app` on the band `{min(2R, L_T/16) ≤ r ≤ 2r_c}` through the bulk coframe (diameter side; shared with
the reduced inequality, `ReducedSplit.lean`)

`DiamBulkParts.bulk_speed_shell` (the escape path of `Assembly.escape_to_grid` keeps only `r ≥ L_T/16 < r_c`) and the core
parts of the reduced inequality and of `kernel_dkappa` (norms of the kernel forms `k_a`, built from `θ̃, eⁱ`, on
`{2R ≤ r ≤ 2r_c}`) need a two-sided comparison `g_app ≍ θ̃² + Σ(eⁱ)²` on the band. Below `r_c` nothing relates `φ_app`
to `φ_add`, so the comparison goes through the core side:
* `AppProdSpec` (`app_prod_core`): `close` (`|φ_app − φ_prod|_{φ_prod} ≤ err`) and `err ≤ δ` give
  `½g_prod ≤ g_app ≤ 2g_prod` on the core cover over `{g_s r_Y ≤ 2r_c}`;
* `ProdCoframeSpec` (`prod_coframe_band`; geometry of the inputs, no `φ_app`): through every local lift `ℓ`
  of `ν_F`, `g_prod ≍ θ̃² + Σ(eⁱ)²` on the band, uniformly in `N` (package fixed by `hY`);
* `app_coframe_of_parts`: transport (`coreMap F = bulkMap ∘ ℓ` near `q`, `coreMap_bulkMap`; differentials
  invertible), and the edge `r = 2r_c = r₁` (not in the image of `coreMap`) through `bulk_eq` and `|c_F − 1| → 0`.
`bulk_speed_shell'` (same statement as `DiamBulkParts.bulk_speed_shell`) is proved from them.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

/- `coframeSq` (the bulk coframe quadratic form `θ̃² + Σ(eⁱ)²`) is defined in `ShellBoundsDiamAux2.lean`. -/

/-- The conclusion of `app_prod_core`: a universal smallness threshold for `err` under which `g_app ≍ g_prod` on
the core cover over `{g_s r_Y ≤ 2r_c}`. -/
def AppProdSpec : Prop :=
  ∃ δ > 0, ∀ (I : ConstructionInput) (K : ℝ → ℝ) (S : ApproxSolution I (l4Inputs I) K), S.err ≤ δ →
    ∀ (F : Fam) (q : CoreCover I.P I.AH), I.P.gs * I.AH.r q.1.2 ≤ 2 * Scales.rc I.P → ∀ w : E7,
      (1 / 2) * Assembly.formInner (atPoint (phiProd I.P I.AH) q) w w ≤
        Assembly.formInner (atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) S.φ) q) w w ∧
      Assembly.formInner (atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) S.φ) q) w w ≤
        2 * Assembly.formInner (atPoint (phiProd I.P I.AH) q) w w

/-- **Lemma.** Proof plan: `ApproxSolution.close` gives `formNorm φ_prod (φ_app' − φ_prod) ≤ err`
(`φ_app' = coreMap^*φ_app`); write `φ_prod = A^*φ₀` (`IsPositive`, `frame`), so both metrics are `A`-pull-backs of the
metrics of `φ₀` and `φ₀ + η`, `‖η‖ ≤ err`; continuity of `w ↦ formInner w` at `φ₀` (`Assembly.exists_formInner_add_le`
and its lower analogue, by the same compactness argument) gives `δ`. Positivity of `φ_prod` on the core cover:
`AtlasPartsAux3` (`IsPositive (phiProd P AH q)`). -/
theorem app_prod_core : AppProdSpec := by
  obtain ⟨δ, hδ, h⟩ := ShellBoundsDiamAux.exists_formInner_add_two_sided
  refine ⟨δ, hδ, fun I K S hS F q hq w => ?_⟩
  have hη := (S.close F q hq).trans hS
  have hpos : IsPositive (atPoint (phiProd I.P I.AH) q) := apa_phiProd_pos I.P I.AH q
  obtain ⟨-, hv⟩ := h _ _ hpos hη
  rw [add_sub_cancel] at hv
  exact hv w

variable {Is : ℕ → ConstructionInput}

/-- The conclusion of `prod_coframe_band`. -/
def ProdCoframeSpec (Is : ℕ → ConstructionInput) : Prop :=
  ∃ (C N₀ : ℝ), 1 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (F : Fam) (q : CoreCover (Is N).P (Is N).AH)
    (U : Set (CoreCover (Is N).P (Is N).AH)) (ℓ : CoreCover (Is N).P (Is N).AH → BulkCover (Is N).D),
    IsOpen U → q ∈ U → ContMDiffOn 𝓘₇ 𝓘₇ ∞ ℓ U →
    (∀ q' ∈ U, (Is N).N.ν F q' = Quotient.mk _ (ℓ q')) →
    min (2 * (Is N).P.R) ((Is N).P.LT / 16) ≤ (Is N).P.gs * (Is N).AH.r q.1.2 →
    (Is N).P.gs * (Is N).AH.r q.1.2 ≤ 2 * Scales.rc (Is N).P → ∀ w : E7,
      C⁻¹ * coframeSq (ℓ q) (mfderiv 𝓘₇ 𝓘₇ ℓ q w) ≤ Assembly.formInner (atPoint (phiProd (Is N).P (Is N).AH) q) w w ∧
      Assembly.formInner (atPoint (phiProd (Is N).P (Is N).AH) q) w w ≤ C * coframeSq (ℓ q) (mfderiv 𝓘₇ 𝓘₇ ℓ q w)

/- (Proof plan of the geometric part.)
**Lemma (geometry of the near-plane identification and of the end of `Y`).** Proof plan: near `q`
write `q = (n, endMap z)` (`endMap_localDiffeo`, local inverse) and `ℓ = g • lift F ∘ (id × endMap⁻¹)` for a deck element
`g ∈ Π̂` (`nu_lift`; two lifts differ by `Π̂`, which preserves `θ̃`, `eⁱ` up to signs, `VerifyAuxK2`); in `(n, z)`:
`lift^*θ̃ = g_sθ_model + A_F` with `|A_F| ≤ Cm̃r` (`lift_theta`, `A_radial`, `curvF`), `lift^*eⁱ` = the coframe of
the product-frame lemma (`lift_proj`: `λ¹ − 2m̃X⁴dX⁵, λ², λ³, dX⁴, dX⁵, dX⁶ + 2m̃(X⁵λ² + X⁴λ³)`, `X = g_s·xh(z)`), so
`coframeSq ∘ dℓ = Σ(λⁱ)² + g_s²(θ_model² + |dx|²) + O(m̃r)·(…)`; and `g_prod = Σ(λⁱ)² + g_s²g_Y` with
`g_Y ≍ θ_model² + |dx|²` on `{r_Y ≥ min(2R, L_T/16)/g_s}` ⊆ `{r_Y ≥ 2R₁}` for large `N` (compact part of the end: both
positive definite on a compact annulus; at infinity `metric_close` at order `0` and `V = 1 − 2/|x| → 1`); `m̃r ≤ m̃L_T/4 → 0`.
The constants depend on the package, fixed by `hY`. -/
/-- **`prod_coframe_band'` (this is what `app_coframe_band` uses).** A statement with no
hypothesis on the curvature `I.F` is not provable: `FamilyScales` says nothing about `F` (a `ConstructionInput` has an arbitrary `F`),
while `lift^*θ̃ = g_sθ_model + A_F(n, g_sX)` (`lift_theta`) contains the regular part `A_F` of the connection, which is only
known to be smooth (`A_smooth`, `A_radial`): its size (`|A_F| ≤ C m̃ r` in the `λ`-norm, the radial gauge lemma) comes from the
curvature, i.e. needs `HasPaperCurvature (Is N)` (`hF`) and the explicit form `curvF`. Without a uniform bound on `A_F` the
comparison `g_prod ≍ coframeSq ∘ dℓ` cannot hold uniformly in `N`. -/
theorem prod_coframe_band' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) : ProdCoframeSpec Is :=
  PcbPlus.pcb_final hI hF Yc hY

/-- **Band comparison (helpers `ShellBoundsDiamAux2`).** From the two specifications, the two-sided comparison of `g_app` with the bulk
coframe on the band, for large `k`.
Proof plan: `err_k → 0` (`fam_scales`, `Sf.err_eq`) so `err ≤ δ` for `k ≥ k₀`; for `p` with `rmin < 2r_c = r₁`
(`FamilyScales.r1_eq`): `bulkMap p = coreMap F q` (`coreMap_onto`, `coreMap_radius`), a local lift `ℓ` of `ν_F` with
`ℓ q = p` (`NearPlaneData'`/`CoverCompatible`-type lifts, `coreMap_bulkMap`: `coreMap F = bulkMap ∘ ℓ` near `q`),
`d(coreMap F) = d bulkMap ∘ dℓ` and `dℓ_q` invertible (both maps local diffeomorphisms), then chain the two
comparisons; for `rmin = 2r_c`: `bulk_eq` (`φ_app = φ_add`) and `g_add ≍ coframeSq` by `|c_F − 1| ≤ Cε log(1/ε)`
(`cF_near_one`, `bt_phiAdd_pos_norm`-type algebra, as in `DiamBulkAux3`). -/
theorem app_coframe_of_parts (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (hpc : ProdCoframeSpec Is) (hap : AppProdSpec) :
    ∃ (Cm : ℝ) (k₀ : ℕ), 1 ≤ Cm ∧ ∀ k, k₀ ≤ k → ∀ p : BulkCover (Is (k + Sf.N₀)).D,
      min (2 * (Is (k + Sf.N₀)).P.R) ((Is (k + Sf.N₀)).P.LT / 16) ≤
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) →
      rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) ≤
        2 * Scales.rc (Is (k + Sf.N₀)).P →
      ∀ v : E7,
        Cm⁻¹ * coframeSq p v ≤ Assembly.formInner (atPoint (Sf.S k).φ (bulkMap (Is (k + Sf.N₀)) p))
          (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) ∧
        Assembly.formInner (atPoint (Sf.S k).φ (bulkMap (Is (k + Sf.N₀)) p))
          (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) ≤
          Cm * coframeSq p v := by
  obtain ⟨δ₁, hδ₁, hap'⟩ := hap
  obtain ⟨C, N₁, hC, hpc'⟩ := hpc
  obtain ⟨δ₂, hδ₂, hδ⟩ := ShellBoundsDiamAux.exists_formInner_add_two_sided
  obtain ⟨C0, hC0⟩ := cF_near_one hI
  set SV : ℝ := ∑ F, ‖Vs F‖ with hSV
  have hε : Tendsto (fun k ↦ Scales.ε (Is (k + Sf.N₀)).P) atTop (nhds 0) :=
    (fam_scales hI Sf).gs_LT
  have ht1 := ShellBoundsDiamAux2.st_xlog_tendsto Sf.C hε
  have ht2 := ShellBoundsDiamAux2.st_xlog_tendsto (C0 * SV) hε
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 ((tendsto_order.1 ht1).2 δ₁ hδ₁)
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.1 ((tendsto_order.1 ht2).2 δ₂ hδ₂)
  refine ⟨2 * C, max (max k₁ k₂) ⌈N₁⌉₊, by linarith, fun k hk p h1 h2 v => ?_⟩
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk2 : k₂ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hk3 : N₁ ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
    have h := Nat.le_ceil N₁
    have h' : ⌈N₁⌉₊ ≤ k := (le_max_right _ _).trans hk
    have h'' : ((⌈N₁⌉₊ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h'
    push_cast
    linarith [(Nat.cast_nonneg Sf.N₀ : (0 : ℝ) ≤ Sf.N₀)]
  have hcf0 : 0 ≤ coframeSq p v := by unfold coframeSq; positivity
  have hr1 : (Is (k + Sf.N₀)).P.r1 = 2 * Scales.rc (Is (k + Sf.N₀)).P := by
    rw [hI.r1_eq]; simp only [Scales.rc]; ring
  have herr : (Sf.S k).err ≤ δ₁ := by
    rw [Sf.err_eq k]; exact (hk₁ k hk1).le
  rcases lt_or_ge (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (bulkProj (Is (k + Sf.N₀)).D p)) (2 * Scales.rc (Is (k + Sf.N₀)).P) with hlt | hge
  · exact ShellBoundsDiamAux2.st_core (Is (k + Sf.N₀)) _ (Sf.S k) C hC
      (hap' (Is (k + Sf.N₀)) _ (Sf.S k) herr) (hpc' (k + Sf.N₀) hk3) hr1 p h1 hlt v
  · have hrc : Scales.rc (Is (k + Sf.N₀)).P ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
        (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) := by
      have : 0 < Scales.rc (Is (k + Sf.N₀)).P := by
        simp only [Scales.rc]; linarith [(Is (k + Sf.N₀)).P.LT_pos]
      linarith
    have hbd : ∀ F : Fin 4, |cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p) F - 1| ≤
        C0 * Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) :=
      fun F ↦ hC0 (k + Sf.N₀) (famOf F) _ hrc
    have hc : ∑ F, |cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p) F - 1| * ‖Vs F‖ ≤ δ₂ :=
      calc ∑ F, |cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p) F - 1| * ‖Vs F‖
          ≤ ∑ F, (C0 * Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P)) * ‖Vs F‖ :=
            Finset.sum_le_sum fun F _ ↦ mul_le_mul_of_nonneg_right (hbd F) (norm_nonneg _)
        _ = (C0 * SV) * Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) := by
            rw [← Finset.mul_sum, hSV]; ring
        _ ≤ δ₂ := (hk₂ k hk2).le
    obtain ⟨hl, hu⟩ := ShellBoundsDiamAux2.st_edge (Sf.S k) δ₂ hδ p hge hc v
    have hCinv : (2 * C)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    refine ⟨?_, ?_⟩
    · calc (2 * C)⁻¹ * coframeSq p v ≤ (1 / 2) * coframeSq p v := mul_le_mul_of_nonneg_right hCinv hcf0
        _ ≤ _ := hl
    · calc _ ≤ 2 * coframeSq p v := hu
        _ ≤ (2 * C) * coframeSq p v := mul_le_mul_of_nonneg_right (by linarith) hcf0

/-- **The two-sided band comparison** (from the three lemmas). -/
theorem app_coframe_band (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ (Cm : ℝ) (k₀ : ℕ), 1 ≤ Cm ∧ ∀ k, k₀ ≤ k → ∀ p : BulkCover (Is (k + Sf.N₀)).D,
      min (2 * (Is (k + Sf.N₀)).P.R) ((Is (k + Sf.N₀)).P.LT / 16) ≤
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) →
      rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) ≤
        2 * Scales.rc (Is (k + Sf.N₀)).P →
      ∀ v : E7,
        Cm⁻¹ * coframeSq p v ≤ Assembly.formInner (atPoint (Sf.S k).φ (bulkMap (Is (k + Sf.N₀)) p))
          (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) ∧
        Assembly.formInner (atPoint (Sf.S k).φ (bulkMap (Is (k + Sf.N₀)) p))
          (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) ≤
          Cm * coframeSq p v :=
  app_coframe_of_parts hI hF Sf Yc hY (prod_coframe_band' hI hF Yc hY) app_prod_core

/-- **`DiamBulkParts.bulk_speed_shell`, same statement** (from `app_coframe_band`). -/
theorem bulk_speed_shell' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ (Cm : ℝ) (k₀ : ℕ), ∀ k, k₀ ≤ k → ∀ p : BulkCover (Is (k + Sf.N₀)).D,
      (Is (k + Sf.N₀)).P.LT / 16 ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
        (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) →
      rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) ≤
        2 * Scales.rc (Is (k + Sf.N₀)).P →
      ∀ v : E7, Assembly.formInner (atPoint (Sf.S k).φ (bulkMap (Is (k + Sf.N₀)) p))
          (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) ≤
        Cm * ((atPoint (thetaCover (Is (k + Sf.N₀)).D).val p ![v]) ^ 2 +
          ∑ i : Fin 6, (eC i p ![v]) ^ 2) := by
  obtain ⟨Cm, k₀, -, h⟩ := app_coframe_band hI hF Sf Yc hY
  exact ⟨Cm, k₀, fun k hk p h1 h2 v ↦ (h k hk p ((min_le_right _ _).trans h1) h2 v).2⟩

end Approx
end EinsteinSmallDiameter
