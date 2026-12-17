import EinsteinSmallDiameter.Approx.KernelPartsAux
import EinsteinSmallDiameter.Approx.ShellBoundsDiam
import EinsteinSmallDiameter.Approx.AtlasParts
import EinsteinSmallDiameter.Approx.ReducedSplitAux2
import EinsteinSmallDiameter.Approx.ReducedSplitAux3
import EinsteinSmallDiameter.Approx.ReducedSplitAux4
import EinsteinSmallDiameter.Approx.VolumeFamily
import EinsteinSmallDiameter.Approx.VolumeAux2
import EinsteinSmallDiameter.Approx.ReducedFarKb
import EinsteinSmallDiameter.Approx.ReducedFarF
import EinsteinSmallDiameter.Approx.ReducedFarRed
import EinsteinSmallDiameter.Approx.ReducedMid6

/-!
# Split of the reduced inequality, of `kernel_dkappa` and of `kernel_volume` (the volume lemma, the approximate-kernel lemma, part (d), the reduced-operator assumption)

**The bounds (proof of the approximate-kernel lemma, part (d)).** On `{r ≥ 2r_c}`:
`|e_a| ≤ C(g_s/ϱ² + ε/ϱ + m̃g_s/r + m̃ε ln(1/ε))`; on `{r ≤ 2r_c}`: `|e_a| ≤ |dκ_a| + C|τ₀|` with
`|dκ_a| ≤ C(g_s/r² + m̃)` for `r ≥ 4R₁g_s = 2R` and `≤ C/g_s` below. `redBound'` (`= |τ₀|(ε log + g_s/ρ) +
g_s⁻¹·1_{ρ≤4R} + g_s/ρ² + ε/ρ`) covers every term EXCEPT the crude `C|τ₀|` on the cores
(`κ_a` is the bulk form `k_a` and `∗_{φ_app}` is only comparable, not close, to the bulk structure
on `{2R ≤ r ≲ g_s}`). The bound
`redBound'' = redBound' + |τ₀|·1_{ρ ≤ L_T/4}` includes it; its integral is still `o(|τ₀|)`
(`∫_{ρ ≤ L_T/4} w_δ dμ ≤ C(L_T/L_b)^{2−|δ|} → 0` from `μ{ρ ≤ σL_b} ≤ Cσ²`). `kernel_dkappa_pt'` is the bound `|dκ_a| ≤ C(rb' + |τ₀|)`.
`kernel_volume'` has the extra hypotheses `Yc`, `hY` (cubic volume growth constant of the core).

**Lemmas.** `reduced_integral_of_vol''`; `red_far` (bulk algebra `∗P k_a = τ₀𝖬k_b + O(|F − F₀| +
|τ₀||c − 1|)`), `red_core`, `red_early`; `kd_far`, `kd_mid`, `kd_core`, `kd_early`; `vol_lower`, `vol_core_tube`,
`vol_bulk_tube`, `kernel_volume_of_parts`. The parents are `reduced_pointwise''`, `kernel_dkappa_pt''`,
`kernel_volume'`, `kernel_dkappa''`, `fam_reduced3`, `fam_kernel3`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable {Is : ℕ → ConstructionInput}

/-- The pointwise bound for `e_a`: `rb' + |τ₀|·1_{ρ ≤ L_T/4}`. -/
noncomputable def redBound'' (D : G2Datum) (R : ℝ) (x : D.M) : ℝ :=
  redBound' D R x + |D.τ₀| * (if D.ρ x ≤ D.LT / 4 then 1 else 0)

theorem redBound''_nonneg (D : G2Datum) (R : ℝ) (x : D.M) : 0 ≤ redBound'' D R x := by
  unfold redBound''
  have := redBound'_nonneg D R x
  have : 0 ≤ (if D.ρ x ≤ D.LT / 4 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  positivity

/-- A finite number of early members does not matter. -/
theorem late_early {X : ℕ → Type} (f g : ∀ k, X k → ℝ) (hg : ∀ k x, 0 ≤ g k x)
    (hlate : ∃ (C : ℝ) (k₀ : ℕ), ∀ k, k₀ ≤ k → ∀ x, f k x ≤ C * g k x)
    (hearly : ∀ k, ∃ C : ℝ, ∀ x, f k x ≤ C * g k x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k x, f k x ≤ C * g k x := by
  obtain ⟨C, k₀, h⟩ := hlate
  choose Ck hCk using hearly
  have hS : 0 ≤ ∑ k ∈ Finset.range k₀, |Ck k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨max C 0 + ∑ k ∈ Finset.range k₀, |Ck k|, add_nonneg (le_max_right _ _) hS, fun k x ↦ ?_⟩
  by_cases hk : k₀ ≤ k
  · calc f k x ≤ C * g k x := h k hk x
      _ ≤ (max C 0 + ∑ k ∈ Finset.range k₀, |Ck k|) * g k x := by
          apply mul_le_mul_of_nonneg_right _ (hg k x); linarith [le_max_left C 0]
  · have hmem : k ∈ Finset.range k₀ := Finset.mem_range.mpr (not_le.mp hk)
    have h1 : |Ck k| ≤ ∑ k ∈ Finset.range k₀, |Ck k| :=
      Finset.single_le_sum (f := fun k ↦ |Ck k|) (fun _ _ ↦ abs_nonneg _) hmem
    calc f k x ≤ Ck k * g k x := hCk k x
      _ ≤ (max C 0 + ∑ k ∈ Finset.range k₀, |Ck k|) * g k x := by
          apply mul_le_mul_of_nonneg_right _ (hg k x)
          linarith [le_abs_self (Ck k), le_max_right C 0]

/-! ### Volumes (the volume lemma) -/

/- The definitions `volRef`, `rvol`, `VolLowerSpec`, `VolCoreSpec`, `VolBulkSpec` are in `VolumeDefs.lean`;
the three volume lemmas are proved in `VolumeFamily.lean`. -/

/-- `Vol(M) ≥ c g_sL_T²L_b⁴` for large `k` (from `VolumeFamily.vol_lower'`). -/
theorem vol_lower (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is) :
    VolLowerSpec hI Sf :=
  vol_lower' hI hF Sf

/-- `vol{r ≤ t} ≤ Cg_st³L_TL_b²` for `g_s ≤ t ≤ L_T/4` (from `VolumeFamily.vol_core_tube'`). -/
theorem vol_core_tube (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) : VolCoreSpec hI Sf :=
  vol_core_tube' hI hF Sf Yc hY

/-- `vol{L_T/4 ≤ r ≤ t} ≤ C(t/L_b)²·g_sL_T²L_b⁴` for `L_T/4 ≤ t ≤ L_b` (from `VolumeFamily.vol_bulk_tube'`). -/
theorem vol_bulk_tube (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) : VolBulkSpec hI Sf :=
  vol_bulk_tube' hI hF Sf Yc hY

/-- **Lemma (assembly of the volume lemma).** Proof plan: `normVol ≤ 1` always (`normVol = vol(M)⁻¹·vol`, also when
`vol(M) ∈ {0, ∞}`); for `k < k₀`: `{ρ ≤ σL_b} = ∅` if `σL_b < g_s` and `normVol ≤ 1 ≤ (L_b/g_s)²σ²` otherwise, a constant
per member; for `k ≥ k₀`, `t = σL_b`: `t < g_s` empty, `t = L_b` everything (`C ≥ 1`), otherwise `{ρ ≤ t} = {r ≤ t}`
(`ρ = min(max(r, g_s), L_b)`), split at `L_T/4`: `g_st³L_TL_b² ≤ (t/L_b)²·volRef` for `t ≤ L_T`, then divide by
`vol_lower`. -/
theorem kernel_volume_of_parts (hI : FamilyScales Is) (Sf : SolFamily Is) (h1 : VolLowerSpec hI Sf)
    (h2 : VolCoreSpec hI Sf) (h3 : VolBulkSpec hI Sf) :
    ∃ C : ℝ, ∀ k, ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      Models.normVol (Sf.datum hI k) {z | (Sf.datum hI k).ρ z.ofWithMetric ≤ σ * (Sf.datum hI k).Lb} ≤
        ENNReal.ofReal (C * σ ^ 2) :=
  kernel_volume_of_parts_proof hI Sf h1 h2 h3

/-- **`kernel_volume` with the package fixed** (from the four lemmas). -/
theorem kernel_volume' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ C : ℝ, ∀ k, ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      Models.normVol (Sf.datum hI k) {z | (Sf.datum hI k).ρ z.ofWithMetric ≤ σ * (Sf.datum hI k).Lb} ≤
        ENNReal.ofReal (C * σ ^ 2) :=
  kernel_volume_of_parts hI Sf (vol_lower hI hF Sf) (vol_core_tube hI hF Sf Yc hY) (vol_bulk_tube hI hF Sf Yc hY)

/-! ### `dκ_a` pointwise -/

/-- **Lemma (the approximate-kernel lemma, part (d), bulk).** On `{r ≥ L_T/4}`: `|dκ_a| ≤ C(rb' + |τ₀|)`. Proof plan: there
`κ_a = k_a` (`r > 4R`, `KernelSpec`), `φ_app = φ_add` for `r ≥ 2r_c = L_T/4` (`bulk_eq`), `g_add ≍ θ̃² + Σeⁱ²`;
`dk_a` from `dθ̃ = π^*F` and the structure equations `de^i` (constants `m̃`): frame components `≤ C(|F − F₀| + m̃)`;
`|F − F₀| ≤ C(g_s/ϱ² + ε/ϱ + m̃(g_s/r + ε log))` (the curvature lemma, (ii)(iii): monopole `−⋆_Xd(2g_s/r)` plus the array field;
`bt_beta_bound` for `β`, `Curv.starXdh` for the rest). -/
theorem kd_far (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k, k₀ ≤ k → ∀ a (x : (Sf.datum hI k).M), (Sf.datum hI k).LT / 4 ≤ (Sf.datum hI k).r x →
      formNorm ((Sf.datum hI k).φ x) (atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) x) ≤
        C * (redBound' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R x + |(Sf.datum hI k).τ₀|) := by
  exact rff_kd_far hI hF Sf κ hκ

/-- **Lemma.** On `{2R ≤ r ≤ L_T/4}`: `|dκ_a| ≤ C(rb' + |τ₀|)`. Proof plan: `bulkMap^*κ_a =
(1 − cutoff(rmin/2R))k_a` (`KernelSpec`); frame components of `d` of it `≤ C(R⁻¹·1_{rmin ≤ 4R} + g_s/rmin² + m̃)` (as in
`kd_far`; `|d rmin| ≤ 1` in the coframe); the norm in `g_app` is controlled by the coframe norm through the LOWER half of
`ShellBoundsDiam.app_coframe_band` (`min(2R, L_T/16) ≤ 2R`); `R = R₁g_s` so `R⁻¹ ≤ Cg_s⁻¹` and `ρ ≤ 4R` there. -/
theorem kd_mid (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k, k₀ ≤ k → ∀ a (x : (Sf.datum hI k).M),
      2 * (Is (k + Sf.N₀)).P.R ≤ (Sf.datum hI k).r x → (Sf.datum hI k).r x ≤ (Sf.datum hI k).LT / 4 →
      formNorm ((Sf.datum hI k).φ x) (atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) x) ≤
        C * (redBound' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R x + |(Sf.datum hI k).τ₀|) := by
  exact rmid_kd_mid hI hF Sf Yc hY κ hκ

/-- **Lemma.** `dκ_a = 0` on `{r < 2R}`: `κ_a = 0` on `{r ≤ 2R}` (`AtlasParts.kappa_vanish`), which contains
the open neighbourhood `{r < 2R}` of `x` (`r` continuous), and `mextDeriv` is local; `formNorm φ 0 = 0`. -/
theorem kd_core (hI : FamilyScales Is) (Sf : SolFamily Is)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ) :
    ∀ k a (x : (Sf.datum hI k).M), (Sf.datum hI k).r x < 2 * (Is (k + Sf.N₀)).P.R →
      formNorm ((Sf.datum hI k).φ x) (atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) x) ≤ 0 := by
  exact kd_core_aux hI Sf κ hκ

/-- **Lemma (one member).** For each `k`, `|dκ_a| ≤ C_k(rb' + |τ₀|)`: `M` compact, `dκ_a` smooth (so
`formNorm φ (dκ_a)` is bounded: continuity of `formNorm` on positive forms, `(Sf.datum hI k).smooth`), and
`rb' + |τ₀| ≥ |τ₀| > 0` (`fam_τ₀_ne`). -/
theorem kd_early (hI : FamilyScales Is) (Sf : SolFamily Is)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ) (k : ℕ) :
    ∃ C : ℝ, ∀ a (x : (Sf.datum hI k).M),
      formNorm ((Sf.datum hI k).φ x) (atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) x) ≤
        C * (redBound' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R x + |(Sf.datum hI k).τ₀|) := by
  exact kd_early_aux hI Sf κ hκ k

/-- **`kernel_dkappa_pt'`, same statement** (from `kd_far`, `kd_mid`, `kd_core`, `kd_early`). -/
theorem kernel_dkappa_pt'' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ) :
    ∃ C' : ℝ, ∀ k a (x : (Sf.datum hI k).M),
      formNorm ((Sf.datum hI k).φ x) (atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) x) ≤
        C' * (redBound' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R x + |(Sf.datum hI k).τ₀|) := by
  obtain ⟨C₁, k₁, h1⟩ := kd_far hI hF Sf κ hκ
  obtain ⟨C₂, k₂, h2⟩ := kd_mid hI hF Sf Yc hY κ hκ
  have h3 := kd_core hI Sf κ hκ
  have hg : ∀ k (ax : Fin 7 × (Sf.datum hI k).M),
      0 ≤ redBound' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R ax.2 + |(Sf.datum hI k).τ₀| :=
    fun k ax ↦ add_nonneg (redBound'_nonneg _ _ _) (abs_nonneg _)
  obtain ⟨C, -, h⟩ := late_early (X := fun k ↦ Fin 7 × (Sf.datum hI k).M)
    (fun k ax ↦ formNorm ((Sf.datum hI k).φ ax.2) (atPoint (k := 4) (TauCeti.mextDeriv (κ k ax.1)) ax.2))
    (fun k ax ↦ redBound' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R ax.2 + |(Sf.datum hI k).τ₀|) hg
    ⟨max (max C₁ C₂) 0, max k₁ k₂, fun k hk ax ↦ by
      have hk1 : k₁ ≤ k := (le_max_left _ _).trans hk
      have hk2 : k₂ ≤ k := (le_max_right _ _).trans hk
      have hgk := hg k ax
      rcases le_total ((Sf.datum hI k).LT / 4) ((Sf.datum hI k).r ax.2) with hr | hr
      · exact (h1 k hk1 ax.1 ax.2 hr).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_left _ _)) hgk)
      · rcases le_or_gt (2 * (Is (k + Sf.N₀)).P.R) ((Sf.datum hI k).r ax.2) with hR | hR
        · exact (h2 k hk2 ax.1 ax.2 hR hr).trans (mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_max_left _ _)) hgk)
        · exact (h3 k ax.1 ax.2 hR).trans (mul_nonneg (le_max_right _ _) hgk)⟩
    (fun k ↦ by
      obtain ⟨C, hC⟩ := kd_early hI Sf κ hκ k
      exact ⟨C, fun ax ↦ hC ax.1 ax.2⟩)
  exact ⟨C, fun k a x ↦ h k (a, x)⟩

/-- **`kernel_dkappa` with the package fixed**. -/
theorem kernel_dkappa'' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ) :
    ∃ C : ℝ, ∀ k a, ∫⁻ z, ENNReal.ofReal (formNorm ((Sf.datum hI k).φ z.ofWithMetric)
        (atPoint (k := 4) (TauCeti.mextDeriv (κ k a)) z.ofWithMetric) *
          (Sf.datum hI k).w δ₀ z.ofWithMetric) ∂Models.normVol (Sf.datum hI k) ≤
        ENNReal.ofReal (C * |(Sf.datum hI k).τ₀|) :=
  kernel_dkappa_of_pointwise hI Sf κ (kernel_volume' hI hF Sf Yc hY) (kernel_dkappa_pt'' hI hF Sf Yc hY κ hκ)

/-! ### The reduced inequality -/

/-- The error `|∗_φPκ_a − τ₀Σ𝖬_{ab}κ_b|_φ` at `x`. -/
noncomputable def redErr (hI : FamilyScales Is) (Sf : SolFamily Is)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (Mr : Matrix (Fin 7) (Fin 7) ℝ)
    (k : ℕ) (a : Fin 7) (x : (Sf.datum hI k).M) : ℝ :=
  formNorm ((Sf.datum hI k).φ x)
    (starφ ((Sf.datum hI k).φ x) Models.four_add_three (atPoint (k := 4) ((Sf.datum hI k).P (κ k a)) x) -
      (Sf.datum hI k).τ₀ • ∑ b, Mr a b • atPoint (k := 3) (κ k b) x)

/-- **Lemma (the approximate-kernel lemma, part (d), `𝖬`, bulk).** There is an invertible `𝖬` (`= −½𝖬₀`, `det 𝖬₀ = 480`) with
`|e_a| ≤ C·rb''` on `{r ≥ L_T/4}` for large `k`. Proof plan: there `κ_a = k_a`, `φ_app = φ_add = (θ,e)^*φ(c)`
(`bt_phiAdd_std`); for the smeared structure (`c = 1`, `dθ = F₀`) `∗₀P₀k_a = τ₀Σ𝖬_{ab}k_b` EXACTLY (pointwise algebra in the
standard frame, `BulkTorsionAlg`-style, see `G2/StandardCoeff`); deviations: `dθ − F₀ = F − F₀` (frame bound
`C(g_s/ϱ² + ε/ϱ + m̃(g_s/r + ε log))`, the curvature lemma) and `c − 1` (`bt_cF_bound`, order 1 for `P`), `∗_{φ(c)}` smooth in
`c` (`bt_aStd_bound`-type); all terms are `≤ C·redBound'` since `ρ ≤ r`. -/
theorem red_far (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ) :
    ∃ (Mr : Matrix (Fin 7) (Fin 7) ℝ) (C : ℝ) (k₀ : ℕ), IsUnit Mr.det ∧ ∀ k, k₀ ≤ k → ∀ a (x : (Sf.datum hI k).M),
      (Sf.datum hI k).LT / 4 ≤ (Sf.datum hI k).r x →
      redErr hI Sf κ Mr k a x ≤ C * redBound'' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R x := by
  obtain ⟨Mr, C, k₀, hU, h⟩ := rfr_red_far hI hF Sf κ hκ
  exact ⟨Mr, C, k₀, hU, fun k hk a x hx => h k hk a x hx⟩

/-- **Lemma (split off from `red_core`).** `|κ_b|_φ ≤ C` on `{r ≤ L_T/4}`, for large `k`. Proof plan:
`κ_b = 0` on `{r ≤ 2R}` (`kappa_vanish`); on `{2R ≤ r ≤ L_T/4}`, `κ_b = (1 − cutoff)k_b` pulled back by `bulkMap`
(`KernelSpec`), `k_b` is a wedge of three coframe elements `θ̃, eⁱ`, so `|bulkMap^*κ_b|` in the coframe norm is `≤ C`, and
the LOWER half of `ShellBoundsDiam.app_coframe_band` (`g_app ≥ Cm⁻¹·coframeSq`, valid for `min(2R, L_T/16) ≤ r_min ≤ 2r_c`,
`2r_c = L_T/4`) turns it into `formNorm φ κ_b ≤ C` (`formNorm_eq`-type transfer through `d bulkMap`, `bulkMap_onto`). -/
theorem kb_core_bound (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ) :
    ∃ (Cb : ℝ) (k₂ : ℕ), ∀ k, k₂ ≤ k → ∀ b (x : (Sf.datum hI k).M), (Sf.datum hI k).r x ≤ (Sf.datum hI k).LT / 4 →
      formNorm ((Sf.datum hI k).φ x) (atPoint (k := 3) (κ k b) x) ≤ Cb := by
  exact kb_core_aux hI hF Sf Yc hY κ hκ

/-- **Lemma (cores, crude bound).** For every matrix, on `{r ≤ L_T/4}`:
`|e_a| ≤ |dκ_a| + C|τ₀| ≤ C·rb''`. Proof plan: `P κ = dκ − τ₀Θ'_φκ`, `|∗_φ·|_φ = |·|_φ`, `|Θ'_φ η|_φ ≤ C|η|_φ`
(homogeneity of `Θ`); `|κ_b|_φ ≤ C` on `{2R ≤ r ≤ L_T/4}` (lower half of `ShellBoundsDiam.app_coframe_band`: `|θ̃|, |eⁱ| ≤ C`
in `g_app`) and `κ_b = 0` on `{r ≤ 2R}`; `|dκ_a| ≤ C(rb' + |τ₀|)` (`kernel_dkappa_pt''`); `ρ ≤ L_T/4` there
(`g_s ≤ L_T/4`), so `|τ₀| ≤ rb''`. -/
theorem red_core (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ)
    (Mr : Matrix (Fin 7) (Fin 7) ℝ) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k, k₀ ≤ k → ∀ a (x : (Sf.datum hI k).M), (Sf.datum hI k).r x ≤ (Sf.datum hI k).LT / 4 →
      redErr hI Sf κ Mr k a x ≤ C * redBound'' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R x := by
  obtain ⟨Cd, hd⟩ := kernel_dkappa_pt'' hI hF Sf Yc hY κ hκ
  obtain ⟨Cb, k₂, hb⟩ := kb_core_bound hI hF Sf Yc hY κ hκ
  obtain ⟨C, k₀, h⟩ := red_core_aux hI Sf κ Mr Cd hd Cb k₂ hb
  exact ⟨C, k₀, fun k hk a x hx ↦ h k hk a x hx⟩

/-- **Lemma (one member).** For each `k` and `𝖬`: `e_a` is a continuous function on the compact `M` and
`rb'' ≥ |τ₀|g_s/ρ ≥ |τ₀|g_s/L_b > 0`, so `|e_a| ≤ C_k·rb''`. -/
theorem red_early (hI : FamilyScales Is) (Sf : SolFamily Is)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ)
    (Mr : Matrix (Fin 7) (Fin 7) ℝ) (k : ℕ) :
    ∃ C : ℝ, ∀ a (x : (Sf.datum hI k).M),
      redErr hI Sf κ Mr k a x ≤ C * redBound'' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R x := by
  exact red_early_aux hI Sf κ hκ Mr k

/-- **The pointwise reduced inequality** (from `red_far`, `red_core`, `red_early`). -/
theorem reduced_pointwise'' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ) :
    ∃ (Mr : Matrix (Fin 7) (Fin 7) ℝ) (C : ℝ), IsUnit Mr.det ∧ 0 ≤ C ∧ ∀ k a (x : (Sf.datum hI k).M),
      redErr hI Sf κ Mr k a x ≤ C * redBound'' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R x := by
  obtain ⟨Mr, C₁, k₁, hMr, h1⟩ := red_far hI hF Sf κ hκ
  obtain ⟨C₂, k₂, h2⟩ := red_core hI hF Sf Yc hY κ hκ Mr
  have hg : ∀ k (ax : Fin 7 × (Sf.datum hI k).M), 0 ≤ redBound'' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R ax.2 :=
    fun k ax ↦ redBound''_nonneg _ _ _
  obtain ⟨C, hC, h⟩ := late_early (X := fun k ↦ Fin 7 × (Sf.datum hI k).M)
    (fun k ax ↦ redErr hI Sf κ Mr k ax.1 ax.2)
    (fun k ax ↦ redBound'' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R ax.2) hg
    ⟨max C₁ C₂, max k₁ k₂, fun k hk ax ↦ by
      have hk1 : k₁ ≤ k := (le_max_left _ _).trans hk
      have hk2 : k₂ ≤ k := (le_max_right _ _).trans hk
      rcases le_total ((Sf.datum hI k).LT / 4) ((Sf.datum hI k).r ax.2) with hr | hr
      · exact (h1 k hk1 ax.1 ax.2 hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg k ax))
      · exact (h2 k hk2 ax.1 ax.2 hr).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg k ax))⟩
    (fun k ↦ by
      obtain ⟨C, hC⟩ := red_early hI Sf κ hκ Mr k
      exact ⟨C, fun ax ↦ hC ax.1 ax.2⟩)
  exact ⟨Mr, C, hMr, hC, fun k a x ↦ h k (a, x)⟩

/-- **Lemma (the integral of `rb''`).** As `reduced_integral_of_vol'`, for `rb''`. Proof plan:
`rb'' = rb' + |τ₀|1_{ρ ≤ L_T/4}`; the first part is `reduced_integral_of_vol'`; for the second,
`∫ 1_{ρ ≤ L_T/4} w_δ dμ ≤ ∫_{ρ ≤ (L_T/(4L_b))L_b} (ρ/L_b)^{-1/3} dμ ≤ C(L_T/L_b)^{5/3}` by the layer cake
(`Existence.lintegral_rpow_le_of_meas_le`, as in `ReducedParts`) and `L_T/L_b → 0` (`fam_scales`); `ε₃'' = ε₃' + C t^{5/3}`. -/
theorem reduced_integral_of_vol'' (hI : FamilyScales Is) (Sf : SolFamily Is)
    (hvol : ∃ C : ℝ, ∀ k, ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      Models.normVol (Sf.datum hI k) {z | (Sf.datum hI k).ρ z.ofWithMetric ≤ σ * (Sf.datum hI k).Lb} ≤
        ENNReal.ofReal (C * σ ^ 2)) :
    ∃ ε₃ : ℕ → ℝ, Tendsto ε₃ atTop (𝓝 0) ∧ ∀ k,
      ∫⁻ z, ENNReal.ofReal (redBound'' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R z.ofWithMetric *
          (Sf.datum hI k).w δ₀ z.ofWithMetric) ∂Models.normVol (Sf.datum hI k) ≤
        ENNReal.ofReal (ε₃ k * |(Sf.datum hI k).τ₀|) := by
  exact reduced_integral_of_vol_aux hI Sf hvol

/-- **The reduced-operator assumption for the family** (from `reduced_pointwise''`, `reduced_integral_of_vol''`, `kernel_volume'`;
replaces `Verify.fam_reduced` / `ReducedParts.fam_reduced''` at the top). -/
theorem fam_reduced3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ) :
    Models.HReduced (Sf.datum hI) δ₀ κ := by
  obtain ⟨Mr, C, hMr, hC, hpt⟩ := reduced_pointwise'' hI hF Sf Yc hY κ hκ
  obtain ⟨ε₃, hε₃, hint⟩ := reduced_integral_of_vol'' hI Sf (kernel_volume' hI hF Sf Yc hY)
  refine ⟨⟨Mr, fun k ↦ C * ε₃ k, hMr, by simpa using hε₃.const_mul C, fun k a ↦ ?_⟩⟩
  have hw : ∀ z : TauCeti.WithMetric (Assembly.formMetric (Sf.datum hI k)),
      0 ≤ (Sf.datum hI k).w δ₀ z.ofWithMetric := fun z ↦ by
    unfold G2Datum.w
    exact Real.rpow_nonneg (div_nonneg (by
      unfold G2Datum.ρ
      exact le_min (le_trans (Sf.datum hI k).gs_pos.le (le_max_right _ _))
        (((Sf.datum hI k).gs_pos.trans ((Sf.datum hI k).gs_lt.trans (Sf.datum hI k).LT_lt)).le))
      (Assembly.G2Datum.Lb_pos _).le) _
  calc _ ≤ ∫⁻ z, ENNReal.ofReal C * ENNReal.ofReal
          (redBound'' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R z.ofWithMetric *
            (Sf.datum hI k).w δ₀ z.ofWithMetric) ∂Models.normVol (Sf.datum hI k) := by
        refine lintegral_mono fun z ↦ ?_
        rw [← ENNReal.ofReal_mul hC]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hpt k a z.ofWithMetric) (hw z)
    _ = ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal
          (redBound'' (Sf.datum hI k) (Is (k + Sf.N₀)).P.R z.ofWithMetric *
            (Sf.datum hI k).w δ₀ z.ofWithMetric) ∂Models.normVol (Sf.datum hI k) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (ε₃ k * |(Sf.datum hI k).τ₀|) := by gcongr; exact hint k
    _ = ENNReal.ofReal (C * ε₃ k * |(Sf.datum hI k).τ₀|) := by
        rw [← ENNReal.ofReal_mul hC, mul_assoc]

end Approx
end EinsteinSmallDiameter
