import EinsteinSmallDiameter.Approx.VolumeCore
import EinsteinSmallDiameter.Approx.DiamBulkParts
import EinsteinSmallDiameter.Approx.VolumeFamilyAux1
import EinsteinSmallDiameter.Approx.VolumeFamilyAux2
import EinsteinSmallDiameter.Approx.VolumeFamilyAux3
import EinsteinSmallDiameter.Approx.VolumeFamilyAux4

/-!
# The three volume lemmas for the family

The lemmas `vol_lower`, `vol_core_tube`,
`vol_bulk_tube` of `ReducedSplit.lean` are one-line applications of the theorems below.

* `vol_lower'`: one fixed wandering ball `W` of the base (`vb_far_wandering`), far from the planes for every member
  (`rmin ≥ min(L₂,L₃)/4 ≥ L_T`), with the lower metric comparison `bulk_speed_far_lower` and `bulkVol_lower`.
* `vol_bulk_tube'`: `{L_T/4 ≤ r ≤ t} ⊆ bulkOver(box ∩ {rmin ≤ t})` (`vb_box_cover`, `Π̂`-invariance), `bulkVol_upper` with
  `bulk_speed_far`, and `vb_tube_meas`.
* `vol_core_strict`: `{r < t} ⊆ ⋃_F coreMap F(box₃ × {g_sr_Y < t})` (`coreMap_onto`, `vb_box3_cover`), `coreVol_upper` with
  `app_prod_core`, and the cubic volume growth `CoreY.vol_le` of the fixed package (`hY`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Manifold Topology ContDiff

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- Lower half of `bulk_speed_far`: on `{rmin ≥ 2r_c}`, `c(θ̃² + Σeⁱ²) ≤ g_app(d bulkMap ·)`
for large `k`, `c` uniform. Proof plan: as `DiamBulkParts.bulk_speed_far` (`dbf_speed`, `DiamBulkAux3`): there
`φ_app = φ_add = (θ,e)^*φ(c_F)` (`ApproxSolution.bulk_eq`, `bt_phiAdd_std`), `|c_F − 1| ≤ Cε log(1/ε) → 0`
(`cF_near_one`), and the two-sided perturbation `ShellBoundsDiamAux.exists_formInner_add_two_sided` (lower half:
`½ g_std ≤ g_{φ(c)}`), `formInner_pullAlt` for the coframe; `c = 1/2`. The package is not involved (no `Yc`). -/
theorem bulk_speed_far_lower (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is) :
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧ ∀ k, k₀ ≤ k → ∀ p : BulkCover (Is (k + Sf.N₀)).D,
      2 * Scales.rc (Is (k + Sf.N₀)).P ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
        (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) →
      ∀ v : E7, c * coframeSq p v ≤ Assembly.formInner (atPoint (Sf.S k).φ (bulkMap (Is (k + Sf.N₀)) p))
          (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) := by
  obtain ⟨k₀, hk₀⟩ := vfa_bulk_speed_far_lower hI Sf
  exact ⟨1 / 2, k₀, by norm_num, fun k hk p hp v => hk₀ k hk p hp v⟩

/-- **Lemma (assembly).** `Vol(M) ≥ c·g_sL_T²L_b⁴` for large `k`.
Proof plan: `W` from `vb_far_wandering`; for every member `L₂ = L₃ ≥ 4L_T > 0` (`FamilyScales.L2_eq_L3`, `L2_sq`,
`Params`: `4L_T ≤ L₂`), so on `W`: `rmin ≥ L₂/4 ≥ L_T ≥ 2r_c = L_T/4 > R` (`Scales.rc`, `R_small`). Apply
`bulkVol_lower` to `S = Sf.S k`, `B = W` (`hwand` from `vb_far_wandering`), `c` from `bulk_speed_far_lower`
(`k ≥ k₀`); `bulkOver ⊆ univ` (`measure_mono`). Constant: `c' = √c⁷·2π·(volume W).toReal > 0`
(`0 < volume W < ⊤`); `volRef = g_sL_T²L_b⁴` with `L_b⁴ = (L₂L₃)²` (`Scales.Lb = √(L₂L₃)`, `Real.sq_sqrt`). -/
theorem vol_lower' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is) :
    VolLowerSpec hI Sf :=
  vfa_vol_lower hI Sf

/-- **Lemma (assembly).** `vol{L_T/4 ≤ r ≤ t} ≤ C(t/L_b)²·g_sL_T²L_b⁴` for `L_T/4 ≤ t ≤ L_b`, large `k`.
Proof plan: `B = {z | toE6.symm z ∈ volBox ∧ L_T/4 ≤ rmin(toE6.symm z) ∧ rmin(toE6.symm z) ≤ t}` (measurable:
`rmin` continuous, `toE6.symm` continuous). Inclusion `{L_T/4 ≤ r ≤ t} ⊆ bulkOver B`: `x = bulkMap p`
(`bulkMap_onto`, `r > L_T/4 > R`), `π ∈ Π̂` with `π(bulkProj p) ∈ volBox` (`vb_box_cover`), then `x = bulkMap (g • p)`
(`bulkMap_invariant`), `bulkProj (g • p) = π(bulkProj p)` (`D.proj_lift`), `rmin` unchanged (`rmin_Pihat`), and
`r ∘ bulkMap = rmin ∘ bulkProj` (`bulkMap_radius`). `bulkVol_upper` with `Cm` from `bulk_speed_far` (region
`rmin ≥ L_T/4 = 2r_c`), then `vb_tube_meas`: `volume B ≤ 1024(t/L₂)(t/L₃) = 1024 t²/L_b²`. Constant
`C = √Cm⁷·2π·1024` (`L₂²L₃² = L_b⁴`). -/
theorem vol_bulk_tube' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) : VolBulkSpec hI Sf :=
  vfa_vol_bulk_tube hI hF Sf Yc hY

/-- **Lemma (assembly).** `vol{r < t} ≤ Cg_st³L_TL_b²` for `g_s ≤ t ≤ L_T/4`, large `k`.
Proof plan: `δ` from `app_prod_core`; `err_k → 0` (`fam_scales`, `Sf.err_eq`) gives `k₀` with `err ≤ δ`. For `x` with
`r x < t ≤ L_T/4 = r₁` (`FamilyScales.r1_eq`): `x = coreMap F q` (`coreMap_onto`), move `q` by `g ∈ coreGroup` with
`coreN g q.1.1 ∈ volBox3` (`vb_box3_cover`, `coreMap_invariant`; `r_Y` is `rot`-invariant: `AH.r_rot`); so
`{r < t} ⊆ ⋃_F coreMap F '' (volBox3 × {y | g_s r_Y y < t})` (`coreMap_radius`). Each piece by `coreVol_upper` with
`Acst = 2` (`app_prod_core` on `g_s r_Y ≤ 2r_c`, `t ≤ L_T/4 = 2r_c`), `volume volBox3 = 8`, and
`vol_Y{g_s r_Y < t} ≤ vol_Y{r_Y ≤ t/g_s} ≤ Cvol(t/g_s)³` (`Yc.vol_le`, `t/g_s ≥ 1`; transport along `hY (k + N₀)`:
`generalize` the package or `subst`-style `cases` on the equation). Total `≤ 4·√2⁷·8·Cvol·L_TL₂L₃g_s⁴(t/g_s)³ =
C g_s t³ L_T L_b²` (`L₂L₃ = L_b²`). -/
theorem vol_core_strict (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) : VolCoreSpec' hI Sf :=
  vfa_vol_core_strict hI hF Sf Yc hY

/-- `VolCoreSpec` (from `vol_core_strict`, `vol_bulk_tube'`, `volCore_of_strict`). -/
theorem vol_core_tube' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) : VolCoreSpec hI Sf :=
  volCore_of_strict hI Sf (vol_core_strict hI hF Sf Yc hY) (vol_bulk_tube' hI hF Sf Yc hY)

end Approx
end EinsteinSmallDiameter
