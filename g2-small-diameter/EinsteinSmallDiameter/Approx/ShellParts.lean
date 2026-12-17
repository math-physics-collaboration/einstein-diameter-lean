import EinsteinSmallDiameter.Approx.SolutionParts

/-!
# Decomposition of `exists_coverForms` (radial gauge lemma, splitting, external-part lemma,
matching lemma, definition of the approximate solution, closeness and shell torsion)

**The global formula.** With `D_A := φ_A − φ_C − dγ_A`, `D_ext := φ_ext − aλ¹²³ − dΓ_ext` and `χ_c = 1 − χ(r/r_c)`,
the approximate solution is
`φ_app = (1 − χ_c)·φ_core + χ_c·φ_add + dχ_c ∧ Γ`, `φ_core = φ_C + aλ¹²³`, `Γ = γ_A + Γ_ext`,
and on the shell `φ_add = φ_core + dΓ + D`, `D = D_A + D_ext` (the splitting + the external-part lemma + the matching lemma), so on the
core cover `φ_app = φ_core + d(χ_cΓ) + χ_c D`. Each term is needed only where its coefficient is non-zero
(`φ_core` on `{r < 2r_c = r₁}`, `φ_add` on `{r > r_c > R}`), so no lifting beyond the overlap is needed.

Split:
* `ShellData I K` — `φ₁`, `Γ_F`, `D_F` on the core cover with the shell identity (read through local lifts of `ν`)
  and chart-universal bounds;
* `exists_shellData` — inputs: AH4 (`AH.endMap`, `metric_close`, `triple_close`) and
  `NearPlaneData'` (`lift`, `nu_lift`, `lift_proj`, `lift_theta`, `A_radial`);
* `bulk_torsion_pointwise` — `|T₁(φ_add)| ≤ C|τ₀|ε log(1/ε)` on `{r ≥ r_c}` (the bulk torsion proposition, pointwise);
* `ShellBounds.coverFormsT_of_shellData` — the assembly (definitions above, gluing on the overlap, estimates by the product
  rule and the Θ lemma (Hitchin; Joyce));
* `exists_coverForms'` — same statement as `exists_coverForms`.
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable (I : ConstructionInput)

/-- A chart-universal smallness statement on the core cover, in the region `lo ≤ g_s r_Y ≤ hi`: for every
smooth `Φ : ℝ⁷ → CoreCover` at a scale `s ≤ max(g_s, g_s r_Y)` in which the scaled reading of `φ_prod` has
`C³` norm `≤ A` and metric `≥ A⁻¹`, the scaled reading `s^{−k}Φ^*ω` has `C^j` norm `≤ K(A)·e`. -/
def CoreChartSmall (K : ℝ → ℝ) (lo hi : ℝ) {k : ℕ}
    (om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k) (j : ℕ) (e : ℝ) : Prop :=
  ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), 0 < s → ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
    (∀ p ∈ Metric.ball (0 : E7) 1, lo ≤ I.P.gs * I.AH.r (Φ p).1.2 ∧ I.P.gs * I.AH.r (Φ p).1.2 ≤ hi ∧
      s ≤ max I.P.gs (I.P.gs * I.AH.r (Φ p).1.2)) →
    holderENormOn 3 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) ≤
      ENNReal.ofReal A →
    (∀ p ∈ Metric.ball (0 : E7) 1, ∀ v : E7,
      A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) v‖ ^ 2) →
    (∀ p ∈ Metric.ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p)) →
    holderENormOn j 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ k • chartReading Φ om p) ≤ ENNReal.ofReal (K A * e)

/-- `φ_core = φ_prod + m̃φ₁ + a_Fλ¹²³` on the core cover of the family `F`. -/
noncomputable def phiCore (φ₁ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3) (F : Fam) :
    TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3 := fun q ↦
  (atPoint (phiProd I.P I.AH) q + Scales.mt I.P • atPoint φ₁ q +
    aCore I F q • w12 (lam I.P I.AH 0 q) (w11 (lam I.P I.AH 1 q) (lam I.P I.AH 2 q)) : Alt 3)

/-- **The shell data** (error `err = Cε log(1/ε)`). -/
structure ShellData (K : ℝ → ℝ) where
  φ₁ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3
  φ₁_smooth : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ₁
  φ₁_inv : ∀ (g : coreGroup) (q : CoreCover I.P I.AH),
    atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') φ₁) q = atPoint φ₁ q
  φ₁_eq : ∀ q, atPoint (k := 4) (TauCeti.mextDeriv
      (fun q ↦ phiProd I.P I.AH q + Scales.mt I.P • φ₁ q)) q =
    Scales.τ₀ I.P • atPoint (k := 4) (psiProd I.P I.AH) q
  /-- `Γ = γ_A + Γ_ext` and `D = D_A + D_ext` (each family). -/
  Γ : Fam → TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 2
  D : Fam → TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3
  Γ_smooth : ∀ F, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (Γ F)
  D_smooth : ∀ F, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (D F)
  Γ_inv : ∀ F (g : coreGroup) (q : CoreCover I.P I.AH),
    atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') (Γ F)) q =
      atPoint (Γ F) q
  D_inv : ∀ F (g : coreGroup) (q : CoreCover I.P I.AH),
    atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') (D F)) q =
      atPoint (D F) q
  /-- **The shell identity** `ν^*φ_add = φ_core + dΓ + D` on `{r_c ≤ g_s r_Y}` (through local lifts of `ν`;
  the splitting, the external-part lemma, the matching lemma). -/
  split : ∀ F (q : CoreCover I.P I.AH) (p : BulkCover I.D), Scales.rc I.P ≤ I.P.gs * I.AH.r q.1.2 →
    I.N.ν F q = Quotient.mk _ p →
    ∃ U : Set (CoreCover I.P I.AH), IsOpen U ∧ q ∈ U ∧ ∃ ℓ : CoreCover I.P I.AH → BulkCover I.D,
      ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ U ∧ ℓ q = p ∧ (∀ q' ∈ U, I.N.ν F q' = Quotient.mk _ (ℓ q')) ∧
      ∀ q' ∈ U, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ (phiAdd I)) q' =
        atPoint (phiCore I φ₁ F) q' + atPoint (k := 3) (TauCeti.mextDeriv (Γ F)) q' + atPoint (D F) q'
  err : ℝ
  /-- `|∇^j(m̃φ₁ + aλ¹²³)| ≤ err·ρ^{−j}`, `j ≤ 3`, on `{r ≤ 2r_c}` (the core-structure lemma, the potentials lemma). -/
  core_small : ∀ F, CoreChartSmall I K 0 (2 * Scales.rc I.P)
    (fun q ↦ (atPoint (phiCore I φ₁ F) q - atPoint (phiProd I.P I.AH) q : Alt 3)) 3 err
  /-- `|∇^jΓ| ≤ err·ρ^{1−j}` on the shell (`|γ_A| ≤ Cm̃r²`, `|Γ_ext| ≤ Crε log`); in the scaled reading of the
  2-form `Γ` this is `≤ K(A)·r_c·err` (the bound `K(A)·err` would not be scale
  invariant — `|Γ|_g` scales like a length — and false for large `L_T`, which `FamilyScales` does not fix;
  `r_c·err` is what `dχ_c∧Γ`, `|dχ_c| ≤ C/r_c`, needs). -/
  Γ_small : ∀ F, CoreChartSmall I K (Scales.rc I.P) (2 * Scales.rc I.P) (Γ F) 3 (Scales.rc I.P * err)
  /-- `|∇^j dΓ| ≤ err·ρ^{−j}`, `j ≤ 3`, on the shell (a four-derivative bound
  of `Γ` would be false for chart-universal statements: an admissible chart is only controlled through `D⁴Φ` by the
  `C³` bound of the reading of `φ_prod`, while the fourth derivative of the reading of a 2-form involves `D⁵Φ`). What the assembly needs of `Γ` is
  `C³` of `Γ` (for `dχ_c∧Γ`) and `C³` of `dΓ` (for `χ_c dΓ`). -/
  dΓ_small : ∀ F, CoreChartSmall I K (Scales.rc I.P) (2 * Scales.rc I.P)
    (fun q ↦ atPoint (k := 3) (TauCeti.mextDeriv (Γ F)) q) 3 err
  /-- `|∇^jD| ≤ |τ₀| r_c err·ρ^{−j}` on the shell (`|D_A| ≤ C(m̃g_s + m̃²r²) + e^{−cr/g_s}`, `|D_ext| ≤
  Cr m̃ε log`). -/
  D_small : ∀ F, CoreChartSmall I K (Scales.rc I.P) (2 * Scales.rc I.P) (D F) 3
    (|Scales.τ₀ I.P| * Scales.rc I.P * err)

/- `exists_shellData` is `ShellSplit.exists_shellData'` (with the uniformity hypothesis `hY`);
`exists_coverForms'` is `ShellSplit.exists_coverForms'`. -/

/- The assembly of cover forms is `ShellBounds.coverFormsT_of_shellData`: it has the uniformity hypothesis
`hY` (the cut-off `χ_c(g_s r_Y)` has chart bounds depending on the Atiyah–Hitchin package) and delivers the band
data needed for bulk charts straddling `r = 2r_c`. -/

end Approx
end EinsteinSmallDiameter
