import EinsteinSmallDiameter.Approx.ReducedFarKb
import EinsteinSmallDiameter.Approx.BulkTorsion
import EinsteinSmallDiameter.Approx.BulkTorsionReduce
import EinsteinSmallDiameter.Approx.ReducedFarA
import EinsteinSmallDiameter.Approx.ReducedFarC
import EinsteinSmallDiameter.Approx.ReducedFarD
import EinsteinSmallDiameter.Approx.ReducedFarCut

/-!
# Decomposition of `kd_far`, `kd_mid`, `red_far` of `ReducedSplit.lean`

This file records the decomposition of the
proof of the approximate-kernel lemma, part (d), into sub-lemmas, with the exact statements. Units: `τ₀ = −2m̃` exactly (`Scales.τ₀`), `ε = g_s/L_T`.

**`kd_far`** (`r ≥ L_T/4`): (1) `kdf_dk_frame` exact algebra: `d k_a` in the standard frame is linear in `F − F₀` and `m̃`;
(2) `kdf_F_frame` the analytic estimate of the curvature lemma, (ii)(iii), on `{r ≥ 2r_c}`; (3) `kdf_formNorm_add` norm transfer
`|·|_{φ_add} ≤ C‖·‖_std` (`bt_phiAdd_pos_norm`, `c_F → 1`); (4) `kdf_scale_far` the scale bookkeeping.
**`kd_mid`**: (5) `kdm_cutoff_frame` `|dχ|_{coframe} ≤ C/R`, (6) `kdm_norm_transfer` coframe norm → `φ_app`-norm by the
lower half of `app_coframe_band`, (7) `kdm_scale_mid`.
**`red_far`**: (8) `rfar_alg` the exact identity `∗₀P₀k_a = τ₀Σ𝖬_{ab}k_b` (standard frame, `bt_std_algebra`-type) and the
Lipschitz dependence on `(F − F₀, c − 1)`; reuses (2), (3), (4).

**Remark on (2).** The order-one clause of `bt_cF_bound` gives only `|∇c_F| ≤ Cε log(1/ε)/ϱ`, which is NOT enough: at
`ϱ ~ L_b` the ratio of this to `rb' + |τ₀|` is `~ log(1/ε)/(|τ₀|L_b) → ∞`. The sharp gradient
bound `|∇h_F| ≤ C(g_s/ϱ² + ε/ϱ)` (the potentials lemma, (iii)) is needed (`Approx/CFBound.lean`;
`bt_par_bound` is the parallel part only; `bt_beta_bound` is for `β = F − F₀ + Σ⋆⊥dh_F`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion

variable {Is : ℕ → ConstructionInput}

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `k_a` as a rough form on the bulk cover. -/
noncomputable def kFormRough (I : ConstructionInput) (a : Fin 7) :
    TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3 := fun p ↦ kForm I a p

/-- **Sub-lemma (1) (algebra).** `d k_a` at `p` is `cofr^*` of a standard-frame four-form `s` with
`‖s‖ ≤ C(‖F_frame − F₀s(m̃)‖ + m̃)`, `C` universal. Proof: `bt_dtheta` (`dθ̃ = cofr^*frameExp(F)`), `bt_d_eC` (`deⁱ = cofr^*dstd(m̃)ᵢ`),
`bt_leib3` (Leibniz for `θ̃∧e^{ij}`, `e^{abc}`), `bt_pullAlt_cofr_e3'`; linearity of the standard-frame expression in
`(F_frame, m̃)` and `‖F₀s m̃‖ ≤ C m̃`. -/
theorem kdf_dk_frame : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : ConstructionInput) (a : Fin 7) (p : BulkCover I.D),
    ∃ s : Alt 4, atPoint (TauCeti.mextDeriv (kFormRough I a)) p = pullAlt (cofr I p) s ∧
      ‖s‖ ≤ C * (‖frameExp I.P (bulkProj I.D p) (Fval I (bulkProj I.D p)) - F0s (Scales.mt I.P)‖ + Scales.mt I.P) :=
  rfc_dk_frame

/-- **Sub-lemma (2) (analytic lemma; the curvature lemma, (ii)(iii), with the sharp potential gradient).**
On `{r_min ≥ L_T/4}`: `|F_frame − F₀| ≤ C(g_s/ϱ² + ε/ϱ + m̃(g_s/r + ε log(1/ε)))`, `ϱ = min(r, L_b)`. Proof: `F − F₀ = β −
Σ_F ⋆⊥ dh_F` (`bt_Fval_frame`), `bt_beta_bound` for `β`, and `|E_a h_F| ≤ C(g_s/ϱ² + ε/ϱ)` for the potentials. -/
theorem kdf_F_frame (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C N₀ : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ y : H, (Is N).P.LT / 4 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
      ‖frameExp (Is N).P y (Fval (Is N) y) - F0s (Scales.mt (Is N).P)‖ ≤
        C * ((Is N).P.gs / varrho (Is N).P y ^ 2 + Scales.ε (Is N).P / varrho (Is N).P y +
          Scales.mt (Is N).P * ((Is N).P.gs / rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y +
            Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) :=
  rfd_F_frame hI hF

/-- **Sub-lemma (3) (norm transfer).** On `{r_min ≥ L_T/4}` (`φ_app = φ_add`, `bulk_eq`; `c_F → 1`, `cF_near_one`;
`bt_phiAdd_pos_norm`): `|pullAlt(cofr) t|_{φ_add} ≤ C‖t‖` for four-forms, `N ≥ N₀`. -/
theorem kdf_formNorm_add (hI : FamilyScales Is) :
    ∃ (C N₀ : ℝ), 0 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N → ∀ p : BulkCover (Is N).D,
      (Is N).P.LT / 4 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) →
      ∀ t : Alt 4, formNorm (atPoint (phiAdd (Is N)) p) (pullAlt (cofr (Is N) p) t) ≤ C * ‖t‖ :=
  rfa_formNorm_add hI

/-- **Sub-lemma (4) (scale bookkeeping, far region).** `ρ = ϱ = min(r, L_b)` for `r ≥ L_T/4 ≥ g_s`, `|τ₀| = 2m̃`:
`g_s/ϱ² + ε/ϱ + m̃(g_s/r + ε log(1/ε)) + m̃ ≤ rb' + |τ₀|` (the indicator `g_s⁻¹1_{ρ ≤ 4R}` and the `log` term are `≥ 0`). -/
theorem kdf_scale_far (gs LT Lb r mt : ℝ) (hgs : 0 < gs) (hgl : gs < LT) (hgs4 : gs ≤ LT / 4) (hr : LT / 4 ≤ r) (hlog : 0 ≤ Real.log (1 / (gs / LT)))
    (hLb : 0 < Lb) (hmt : 0 ≤ mt) :
    gs / min r Lb ^ 2 + gs / LT / min r Lb + mt * (gs / r + gs / LT * Real.log (1 / (gs / LT))) + mt ≤
      (2 * mt) * (gs / LT * Real.log (1 / (gs / LT)) + gs / min (max r gs) Lb) + gs / min (max r gs) Lb ^ 2 +
        gs / LT / min (max r gs) Lb + 2 * mt := by
  have hLT : 0 < LT := hgs.trans hgl
  have hrg : gs ≤ r := by linarith
  have hm : max r gs = r := max_eq_left hrg
  rw [hm]
  have hr0 : 0 < r := by linarith
  have h1 : gs / r ≤ gs / min r Lb := div_le_div_of_nonneg_left hgs.le (lt_min hr0 hLb) (min_le_left _ _)
  have h2 : 0 ≤ gs / LT * Real.log (1 / (gs / LT)) := mul_nonneg (div_nonneg hgs.le hLT.le) hlog
  have h3 : 0 ≤ gs / min r Lb := div_nonneg hgs.le (lt_min hr0 hLb).le
  nlinarith [mul_le_mul_of_nonneg_left h1 hmt, mul_nonneg hmt h2, mul_nonneg hmt h3]

/-- **Sub-lemma (5) (mid region cutoff).** `|d(cutoff(r_min/2R))|` has coframe norm `≤ C/R` (`|d r_min| ≤ 1` in the
coframe: `r_min` is a minimum of distances to planes, each 1-Lipschitz for the product coframe metric). -/
theorem kdm_cutoff_frame (hI : FamilyScales Is) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ p : BulkCover (Is N).D, ∃ s : E7 →L[ℝ] ℝ,
      (mfderiv 𝓘₇ 𝓘(ℝ, ℝ) (fun q : BulkCover (Is N).D ↦ cutoff (rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
        (bulkProj (Is N).D q) / (2 * (Is N).P.R))) p : E7 →L[ℝ] ℝ) = s.comp (cofr (Is N) p) ∧
      ‖s‖ ≤ C / (Is N).P.R :=
  rfcut_kdm_cutoff_frame hI

/-- **Sub-lemma (7) (scale bookkeeping, mid region).** On `2R ≤ r ≤ L_T/4` (`R = R₁g_s`, `R₁ ≥ 1/2` so `g_s ≤ 2R ≤ r`,
`ρ = r`; NOTE `FamilyScales.R_eq` gives only `R₁ > 0`, so `R₁ ≥ 1` is an extra hypothesis): `R⁻¹·1_{r ≤ 4R} + g_s/r² + m̃ ≤ C(g_s⁻¹·1_{ρ ≤ 4R} + g_s/ρ²) + |τ₀|`, `C = max(1/R₁,1)`. -/
theorem kdm_scale_mid (gs R R₁ r mt : ℝ) (hgs : 0 < gs) (hR : R = R₁ * gs) (hR₁ : 1 ≤ R₁) (hr : 2 * R ≤ r) (hmt : 0 ≤ mt) :
    (if r ≤ 4 * R then R⁻¹ else 0) + gs / r ^ 2 + mt ≤
      (if max r gs ≤ 4 * R then gs⁻¹ else 0) + gs / max r gs ^ 2 + 2 * mt := by
  have hR0 : 0 < R := by rw [hR]; positivity
  have hrg : gs ≤ r := by nlinarith
  rw [max_eq_left hrg]
  have hRg : R⁻¹ ≤ gs⁻¹ := by
    rw [hR]
    exact inv_anti₀ hgs (by nlinarith)
  have : (0 : ℝ) ≤ gs⁻¹ := (inv_pos.2 hgs).le
  split_ifs <;> first | linarith | (exfalso; contradiction) | skip
  all_goals nlinarith

end Approx
end EinsteinSmallDiameter
