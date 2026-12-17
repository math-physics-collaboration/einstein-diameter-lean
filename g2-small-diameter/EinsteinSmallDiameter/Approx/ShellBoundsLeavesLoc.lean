import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLocAux1
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLocAux3
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLocAux4
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLocAux5
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLocAux6

/-!
# Localisation of chart bounds and pointwise consequences (flat analysis)

`ShellData` bounds `Γ`, `D` only in charts whose WHOLE ball lies in the band `[3r_c/4, 2r_c]` (`ShellLow`), while
`close3`, `shell_torsion3` quantify over charts reaching down to `g_s r_Y = 0`, resp. `r_c/2`. The products with the
cut-off `χ_c` (which vanishes for `g_s r_Y ≤ r_c`) are handled by localisation: at a chart point `p` with `g_s r_Y ≥ r_c`
the sub-chart `v ↦ Φ(λp + (c/4)v)`, `λ = 1 − c/4`, has its ball inside the unit ball and (radial margin) inside the
band, contains `p`, and is admissible at scale `cs/4` with the same `A`; its band bound gives the derivatives at `p` up
to the factor `(4/c)^i`. At points with `g_s r_Y < r_c` the product vanishes near `p`.

Lemmas:
* `sblo_ccs_ball`: `CoreChartSmall` applies to charts smooth only on the unit ball;
* `sblo_loc_smul`: `f·g` with `f` supported in `{g_s r_Y ≥ lo}` and a band bound for `g` on `[lo', hi]`;
* `sblo_loc_dsmul`: the same for `d(f·Γ) = df∧Γ + f dΓ`;
* `sblo_pointwise`: a chart bound of order `0` gives the pointwise bound in the norm of `φ_prod` (reference charts);
* `sblo_pos_close`: positivity and comparability of norms for forms close to `φ_prod` (flat).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable (I : ConstructionInput)

/-- **Lemma.** A `CoreChartSmall` bound holds for every chart with the admissibility bounds on the unit
ball (`CoreAdmB`, `Φ` smooth only on the ball).
Proof plan: for `t < 1` let `Φ_t = Φ ∘ (t·σ)` with `σ : ℝ⁷ → B(0, 1/t)` smooth, `σ = id` on `B₁` (radial); `Φ_t` is smooth on
`ℝ⁷`, equals `v ↦ Φ(tv)` on `B₁`, and is admissible at scale `ts` with the same `A` (derivatives of `v ↦ F(tv)` are
`t^i D^iF(tv)`); `CoreChartSmall` bounds `Σ_i t^i sup_{B_t}|D^iF| + t^j osc_{B_t} D^jF` by `K(A)e` for
`F = s⁻ᵏΦ^*om`; let `t → 1` (the sups over `B_t` increase to those over `B₁`). -/
theorem sblo_ccs_ball {K : ℝ → ℝ} {lo hi : ℝ} {k : ℕ} {om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k}
    {j : ℕ} {e : ℝ} (h : CoreChartSmall I K lo hi om j e) (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ)
    (hΦ : CoreAdmB I lo hi Φ s A) :
    holderENormOn j 0 (ball 0 1) (fun p ↦ s⁻¹ ^ k • chartReading Φ om p) ≤ ENNReal.ofReal (K A * e) := by
  exact sblo_ccs_ball_aux I h Φ s A hΦ

/-- **Lemma (localisation of a product with a cut-off).** Let `g` be a smooth `k`-form with a band bound
`CoreChartSmall Kg lo' hi g j e`, and `f` a smooth function vanishing on `{g_s r_Y < lo}` whose chart derivatives of
order `≤ j` are bounded by `K_f(A)` in every `CoreAdmB` chart of the region `[0, hi]`, and assume the radial margin
(chart points with `g_s r_Y ≥ lo` have a chart ball of radius `c(A)` inside `{g_s r_Y ≥ lo'}`). Then `f·g` satisfies
`CoreChartSmall K' 0 hi (f·g) j e`.
Proof plan: the module docstring (sub-chart `v ↦ Φ(λp + (c/4)v)`, `sblo_ccs_ball`, Leibniz rule
`norm_iteratedFDeriv_smul_le`, `ShellReduceAux7.holder_of_jets`). -/
theorem sblo_loc_smul {Kg Kf c : ℝ → ℝ} {lo lo' hi : ℝ} {k : ℕ}
    (g : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k) (f : CoreCover I.P I.AH → ℝ) (j : ℕ) (hj : j ≤ 3)
    {e : ℝ} (he : 0 ≤ e) (hgs : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ g) (hfs : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ f)
    (hg : CoreChartSmall I Kg lo' hi g j e)
    (hsupp : ∀ q : CoreCover I.P I.AH, I.P.gs * I.AH.r q.1.2 < lo → f q = 0) (hc : ∀ A, 0 < c A)
    (hmargin : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
      lo ≤ I.P.gs * I.AH.r (Φ p).1.2 → ∀ p' ∈ ball (0 : E7) 1, ‖p' - p‖ < c A →
      lo' ≤ I.P.gs * I.AH.r (Φ p').1.2)
    (hf : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
      ∀ m ≤ j, ‖iteratedFDeriv ℝ m (fun v ↦ f (Φ v)) p‖ ≤ Kf A) :
    ∃ K' : ℝ → ℝ, (∀ A, 0 ≤ K' A) ∧ CoreChartSmall I K' 0 hi (fun q ↦ f q • g q) j e := by
  exact sblo_loc_smul_aux I g f j hj he hgs hfs hg hsupp hc hmargin hf

/-- **Lemma (localisation of `d(f·Γ)`).** As `sblo_loc_smul` for the exterior derivative of `f·Γ`, with band
bounds `‖Γ‖ ≤ ℓe`, `‖dΓ‖ ≤ e` and cut-off bounds `|f| ≤ K_f`, `‖D^m(f∘Φ)‖ ≤ K_f(A)·s/ℓ` (`1 ≤ m ≤ j + 1`): then
`d(f·Γ)` satisfies `CoreChartSmall K' 0 hi · j e`.
Proof plan: `d(fΓ) = df∧Γ + f dΓ` (Tau Ceti Leibniz rule for `mextDeriv` of a function times a form); in the chart
`s^{−k−1}Φ^*d(fΓ) = (s⁻¹d(f∘Φ))∧(s⁻ᵏΦ^*Γ) + (f∘Φ)·s^{−k−1}Φ^*dΓ` (naturality of `d` on the open ball); the first factor
has `C^j` norm `≤ K_f/ℓ`, the second `≤ (4/c)^j K_g ℓ e` by localisation as in `sblo_loc_smul`; wedge Leibniz rule. -/
theorem sblo_loc_dsmul {Kg Kd Kf c : ℝ → ℝ} {lo lo' hi ℓ : ℝ} {k : ℕ}
    (Γ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ k) (f : CoreCover I.P I.AH → ℝ) (j : ℕ) (hj : j ≤ 3)
    {e : ℝ} (he : 0 ≤ e) (hℓ : 0 < ℓ) (hΓs : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ Γ)
    (hfs : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ f)
    (hΓ : CoreChartSmall I Kg lo' hi Γ j (ℓ * e))
    (hdΓ : CoreChartSmall I Kd lo' hi (fun q ↦ atPoint (k := k + 1) (TauCeti.mextDeriv Γ) q) j e)
    (hsupp : ∀ q : CoreCover I.P I.AH, I.P.gs * I.AH.r q.1.2 < lo → f q = 0) (hc : ∀ A, 0 < c A)
    (hmargin : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
      lo ≤ I.P.gs * I.AH.r (Φ p).1.2 → ∀ p' ∈ ball (0 : E7) 1, ‖p' - p‖ < c A →
      lo' ≤ I.P.gs * I.AH.r (Φ p').1.2)
    (hf : ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), CoreAdmB I 0 hi Φ s A → ∀ p ∈ ball (0 : E7) 1,
      ‖f (Φ p)‖ ≤ Kf A ∧ ∀ m : ℕ, 1 ≤ m → m ≤ j + 1 →
        ‖iteratedFDeriv ℝ m (fun v ↦ f (Φ v)) p‖ ≤ Kf A * (s / ℓ)) :
    ∃ K' : ℝ → ℝ, (∀ A, 0 ≤ K' A) ∧ CoreChartSmall I K' 0 hi
      (fun q ↦ atPoint (k := k + 1) (TauCeti.mextDeriv (fun q' : CoreCover I.P I.AH ↦ f q' • Γ q')) q) j e := by
  exact sblo_loc_dsmul_aux I Γ f j hj he hℓ hΓs hfs hΓ hdΓ hsupp hc hmargin hf

/-- **Lemma (flat).** There is `δ₀ > 0` such that for a positive `w` and `|η|_w ≤ δ₀`: `w + η` is positive and
`|ζ|_{w+η} ≤ 2|ζ|_w` for every form `ζ` of degree `3` or `4`.
Proof plan: by `GL(7)`-naturality of `IsPositive` and `formNorm` (`isPositive_pullAlt`, `bfA_formNorm_natural`) reduce to
`w = stdPhi`, where `formNorm stdPhi = ‖·‖` (`bfA_formNorm_std`); the positive forms are open
(`isOpen_setOf_isPositive`) and the metric is continuous (`bfA_continuousOn_formNorm`), so a small ball around `stdPhi`
works (compactness of the unit sphere for the comparison). -/
theorem sblo_pos_close : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (w η : Alt 3), IsPositive w → formNorm w η ≤ δ₀ →
    IsPositive (w + η) ∧ (∀ ζ : Alt 3, formNorm (w + η) ζ ≤ 2 * formNorm w ζ) ∧
      ∀ ζ : Alt 4, formNorm (w + η) ζ ≤ 2 * formNorm w ζ := by
  exact sblo_pos_close_aux

end Approx
end EinsteinSmallDiameter
