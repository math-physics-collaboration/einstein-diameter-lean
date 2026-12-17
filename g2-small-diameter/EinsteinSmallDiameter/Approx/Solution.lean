import EinsteinSmallDiameter.Approx.Core
import EinsteinSmallDiameter.Approx.Curvature
import EinsteinSmallDiameter.Approx.Maps
import EinsteinSmallDiameter.Existence.Data

/-!
# The approximate solution `φ_app` on `M` (definition,
external-part lemma, matching lemma, closeness clause of the torsion theorem)


`ApproxSolution I L` packages a 3-form on L3's manifold `I.sevenManifold.M` with exactly the properties the
verification of the hypotheses uses:
* it is smooth and positive;
* `bulk_eq`: over `{r ≥ 2r_c}` it is `φ_add` (pulled back by `L.bulkMap`);
* `core_eq`: over `{r ≤ r_c}` it is `φ_C + a_F λ¹²³` (pulled back by `L.coreMap F`), `φ_C = φ_prod +
  m̃φ₁` with `φ₁` of `exists_coreCorrection`, `a_F(n) = c_F(Φ_F(n,0)) − 1`;
* `close`: on `{r ≤ 2r_c}`, `|φ_app − φ_prod|_{g_prod} ≤ C ε log(1/ε)` (closeness clause of
  the torsion theorem for the approximate solution, order 0; derivative versions are part of the chart lemmas, see `Verify.lean`);
* `shell_torsion`: on the shell `{r_c ≤ r ≤ 2r_c}`, `|T₁(φ_app)|_{g_app} ≤ C|τ₀| ε log(1/ε)`.

The existence (`exists_approxSolution`) is the content of the definition of the approximate solution + the splitting + the external-part lemma +
the matching lemma + the shell part of the torsion theorem: the shell form is
`φ_C + a_σλ¹²³ + d(χ_c(γ_A + Γ_ext)) + χ_c(D_A + D_ext)` with `D_A := φ_A − φ_C − dγ_A`,
`D_ext := φ_ext − a_σλ¹²³ − dΓ_ext` defined as differences, so that agreement with
`φ_add` for `r ≥ 2r_c` is a tautology.

**Shell derivatives (field `close3`).** The chart lemmas need three scaled
derivatives of `φ_app − φ_prod` on `{r ≤ 2r_c}` (closeness clause of the torsion theorem). They are
stated chart-universally: for every smooth map `Φ : ℝ⁷ → CoreCover` of a ball whose image lies in
`{g_s r_Y ≤ 2r_c}`, at a scale `s ≤ ρ = max(g_s, g_s r_Y)` on the ball, in which the scaled reading of
`φ_prod` is `C³`-bounded by `A` and its metric is `≥ A⁻¹·eucl`, the scaled reading of `φ_app − φ_prod` is
`≤ K(A)·err` in `C³`. `K` is a parameter of the structure (uniform in the family).
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable (I : ConstructionInput) (L : L4Inputs I)

/-- `a_F(n) = c_F(Φ_F(n, 0)) − 1`: the potentials of the other families restricted to the base plane
of the core of `F` (`a_σ|_P` of the splitting). -/
noncomputable def aCore (F : Fam) (q : CoreCover I.P I.AH) : ℝ :=
  cF I.P F (Phi F ⟨q.1.1 0, q.1.1 1, q.1.1 2, 0, 0, 0⟩) - 1

/-- **The approximate solution**, as an interface (see the module docstring); `K` is the constant
function of the chart-universal shell clause `close3`. -/
structure ApproxSolution (K : ℝ → ℝ) where
  φ : TauCeti.RoughForm 𝓘(ℝ, E7) I.sevenManifold.M ℝ 3
  smooth : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ
  positive : ∀ x, IsPositive (φ x)
  /-- The core correction `φ₁` used on the cores. -/
  φ₁ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3
  φ₁_eq : ∀ q, atPoint (k := 4) (TauCeti.mextDeriv
      (fun q ↦ phiProd I.P I.AH q + Scales.mt I.P • φ₁ q)) q =
    Scales.τ₀ I.P • atPoint (k := 4) (psiProd I.P I.AH) q
  bulk_eq : ∀ p : BulkCover I.D, 2 * Scales.rc I.P ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) →
    atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) L.bulkMap φ) p = atPoint (phiAdd I) p
  core_eq : ∀ F (q : CoreCover I.P I.AH), I.P.gs * I.AH.r q.1.2 ≤ Scales.rc I.P →
    atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (L.coreMap F) φ) q =
      atPoint (phiProd I.P I.AH) q + Scales.mt I.P • atPoint φ₁ q +
        aCore I F q • w12 (lam I.P I.AH 0 q) (w11 (lam I.P I.AH 1 q) (lam I.P I.AH 2 q))
  /-- Error size `ϑ = C ε log(1/ε)` (the constant is uniform in the family; recorded here). -/
  err : ℝ
  close : ∀ F (q : CoreCover I.P I.AH), I.P.gs * I.AH.r q.1.2 ≤ 2 * Scales.rc I.P →
    formNorm (atPoint (phiProd I.P I.AH) q)
      (atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (L.coreMap F) φ) q -
        atPoint (phiProd I.P I.AH) q) ≤ err
  shell_torsion : ∀ x : I.sevenManifold.M, Scales.rc I.P ≤ I.rM x → I.rM x ≤ 2 * Scales.rc I.P →
    formNorm (φ x) (atPoint (k := 4) (TauCeti.mextDeriv φ) x - Scales.τ₀ I.P • Theta (φ x)) ≤
      |Scales.τ₀ I.P| * err
  /-- Three scaled derivatives of `φ_app − φ_prod` on `{r ≤ 2r_c}`, chart-universally (module docstring).
  (The hypothesis that the scaled reading of `φ_prod` is POSITIVE is part of `close3` and
  `shell_torsion3`; without it the clauses are false: `frame` is the identity on non-positive forms, so a degenerate
  chart `v ↦ (n₀, y(δ sin λv₁, δ sin λv₂, δ sin λv₃))` into one `Y`-fibre has `φ_prod`-reading `0`, satisfies the `C³`
  and metric hypotheses for `A ≥ 1`, and reads `m̃g_s⁴Ψ` with a factor `(λδ)³ → ∞`.) -/
  close3 : ∀ (F : Fam) (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), 0 < s → ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
    (∀ p ∈ Metric.ball (0 : E7) 1, I.P.gs * I.AH.r (Φ p).1.2 ≤ 2 * Scales.rc I.P ∧
      s ≤ max I.P.gs (I.P.gs * I.AH.r (Φ p).1.2)) →
    holderENormOn 3 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) ≤
      ENNReal.ofReal A →
    (∀ p ∈ Metric.ball (0 : E7) 1, ∀ v : E7,
      A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) v‖ ^ 2) →
    (∀ p ∈ Metric.ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p)) →
    holderENormOn 3 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ 3 •
      (chartReading Φ (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (L.coreMap F) φ) p -
        chartReading Φ (phiProd I.P I.AH) p)) ≤ ENNReal.ofReal (K A * err)
  /-- Torsion on the shell with two scaled derivatives, chart-universally on the core cover (charts as in
  `close3`, image in `{r_c/2 ≤ g_s r_Y ≤ 2r_c}`): `‖s⁻⁴Φ^*T₁(φ_app)‖_{C²} ≤ K(A)|τ₀|·err` (the torsion theorem,
  shell part; needed for the `C^{1,α}` norm of the torsion assumption). -/
  shell_torsion3 : ∀ (F : Fam) (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), 0 < s →
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
    (∀ p ∈ Metric.ball (0 : E7) 1, Scales.rc I.P / 2 ≤ I.P.gs * I.AH.r (Φ p).1.2 ∧
      I.P.gs * I.AH.r (Φ p).1.2 ≤ 2 * Scales.rc I.P ∧ s ≤ max I.P.gs (I.P.gs * I.AH.r (Φ p).1.2)) →
    holderENormOn 3 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) ≤
      ENNReal.ofReal A →
    (∀ p ∈ Metric.ball (0 : E7) 1, ∀ v : E7,
      A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) v‖ ^ 2) →
    (∀ p ∈ Metric.ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p)) →
    holderENormOn 2 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ 4 • chartReading Φ
      (fun q ↦ atPoint (k := 4) (TauCeti.mextDeriv
          (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (L.coreMap F) φ)) q -
        Scales.τ₀ I.P • Theta (atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (L.coreMap F) φ) q)) p) ≤
      ENNReal.ofReal (K A * |Scales.τ₀ I.P| * err)

/-- The radius of `M` is nonnegative (`rmin ≥ 0` on the bulk, `g_s r_Y ≥ 0` on the
cores; `Construction.gluedRadius`, `rmin_nonneg`, `AH.r_nonneg`). -/
theorem rM_nonneg (I : ConstructionInput) (x : I.sevenManifold.M) : 0 ≤ I.rM x := by
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ :=
    OpenPartialHomeomorph.exists_glueInl_eq_or_exists_glueInr_eq I.glueMap.toOpenPartialHomeomorph x
  · have h := OpenPartialHomeomorph.glueDesc_glueInl (e := I.glueMap.toOpenPartialHomeomorph)
      (f := ⟨_, I.radiusGluing.rX_cont⟩) (g := ⟨_, I.radiusGluing.rY_cont⟩)
      (fun y hy => I.radiusGluing.r_compat y hy) x
    refine le_of_le_of_eq ?_ h.symm
    exact (I.P.R_pos.trans (rBulk_gt _ _)).le
  · have h := OpenPartialHomeomorph.glueDesc_glueInr (e := I.glueMap.toOpenPartialHomeomorph)
      (f := ⟨_, I.radiusGluing.rX_cont⟩) (g := ⟨_, I.radiusGluing.rY_cont⟩)
      (fun y hy => I.radiusGluing.r_compat y hy) y
    refine le_of_le_of_eq ?_ h.symm
    show 0 ≤ I.rCU y
    rcases y with (q | q) | (q | q) <;>
    · induction q using Quotient.inductionOn with
      | h q => exact mul_nonneg I.P.gs_pos.le (I.AH.r_nonneg _)

/-- A `G₂`-datum from a closed 7-manifold `X`, a smooth positive 3-form and the scales (generic, so
that no unification with the glued manifold of L3 happens inside the structure instance). -/
noncomputable def mkDatum (X : SevenManifold) (φ : TauCeti.RoughForm 𝓘(ℝ, E7) X.M ℝ 3)
    (hs : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ) (hp : ∀ x, IsPositive (φ x)) (τ₀ gs LT Lb : ℝ)
    (hτ : τ₀ ≠ 0) (hgs0 : 0 < gs) (hgs : gs < LT) (hLb : LT < Lb) (r : X.M → ℝ) (hr : Continuous r)
    (hr0 : ∀ x, 0 ≤ r x) : G2Datum where
  toSevenManifold := X
  φ := φ
  smooth := hs
  positive := hp
  τ₀ := τ₀
  τ₀_ne := hτ
  gs := gs
  LT := LT
  Lb := Lb
  gs_pos := hgs0
  gs_lt := hgs
  LT_lt := hLb
  r := r
  r_cont := hr
  r_nonneg := hr0

/-- The `G₂`-datum of an approximate solution: `M = I.sevenManifold.M`, `φ = φ_app`, `τ₀ = −2m̃`,
lengths `g_s < L_T < L_b`, radius `r = rM` (the length inequalities are hypotheses; they hold in the
family, `fam_gs_lt`, `fam_LT_lt`). -/
noncomputable def ApproxSolution.datum {I : ConstructionInput} {L : L4Inputs I} {K : ℝ → ℝ}
    (S : ApproxSolution I L K) (hgs : I.P.gs < I.P.LT) (hLb : I.P.LT < Scales.Lb I.P)
    (hτ : Scales.τ₀ I.P ≠ 0) : G2Datum :=
  mkDatum I.sevenManifold S.φ S.smooth S.positive (Scales.τ₀ I.P) I.P.gs I.P.LT (Scales.Lb I.P) hτ
    I.P.gs_pos hgs hLb (fun x ↦ I.rM x) I.rM.continuous (rM_nonneg I)

end Approx
end EinsteinSmallDiameter
