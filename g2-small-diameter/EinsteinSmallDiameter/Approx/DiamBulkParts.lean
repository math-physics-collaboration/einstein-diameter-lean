import EinsteinSmallDiameter.Approx.DiamPartsAux6
import EinsteinSmallDiameter.Approx.DiamBulkAux1
import EinsteinSmallDiameter.Approx.DiamBulkAux2
import EinsteinSmallDiameter.Approx.DiamBulkAux3
import EinsteinSmallDiameter.Approx.DiamBulkAux4
import EinsteinSmallDiameter.Assembly.DiameterH
import EinsteinSmallDiameter.Approx.ShellBoundsDiam

/-!
# Decomposition of `diam_bulk`

`diam_bulk` (two points with `r ≥ L_T/4` are at `g_app`-distance `≤ C L_b`) is staged as follows.
Everything below is stated for the datum `D_k = Sf.datum hI k`, with `bulkMap`, `thetaCover`, `eC` of `Approx/Maps.lean`,
`Approx/Forms.lean`. The distance is `bdist` (= `gDist` of `DiamParts.lean`).

* `bulk_far_points`: a point of `M` with `r ≥ L_T/4` is `bulkMap p` with `r_min(p) = r`;
* `bulk_speed` (B1): `g_app(d bulkMap v, d bulkMap v) ≤ C_m (θ̃(v)² + Σ eⁱ(v)²)` on `{r_min ≥ L_T/16}` for large `k`
  (on `r ≥ 2r_c` it is `φ_app = φ_add` (`bulk_eq`) with `|c_F − 1| ≤ Cε log(1/ε)` (`cF_near_one`) and
  `exists_formInner_add_le`; on `L_T/16 ≤ r ≤ 2r_c` it is `ApproxSolution.close` and the end chart, `lift_theta`);
* `bulk_fibre_dist` (B2): a fibre step `p ↦ rot_t p` costs `≤ C g_s t` (`θ̃(generator) = g_s`, `eⁱ(generator) = 0`);
* `bulk_move_dist` (B3): a base move `y ↦ y·a_i(t)` (`|t| ≤ 2048`) inside `{r_min ≥ L_T/16}`, lifted horizontally
  (`bulk_lift` plus correction by `rot`), costs `≤ C |t| L_b` (`eⁱ(E_j) = L_j δ_{ij}`);
* `bulk_chain` (B4, combinatorial, true for every construction input): two points with `r ≥ L_T/4` are joined by a chain
  of `≤ 24` links (`escape_to_grid` ×2, `grid_moves`, `Π̂`-translation, fibre closing);
* `diam_bulk_Y` (from the lemmas): triangle inequality along the chain; the finitely many `k < k₀` by `dp_finite_diam`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The distance of `g_φ` between two points (same as `gDist` of `DiamParts.lean`). -/
noncomputable def bdist (D : G2Datum) (x y : D.M) : ℝ≥0∞ :=
  riemannianEDist 𝓘(ℝ, E7) (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) x)
    (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) y)

/-- A fibre step: `z = bulkMap p`, `z' = bulkMap (rot_t p)`, `t ∈ [0, 2π]`, over `{r_min ≥ L_T/16}`. -/
def BulkFibreStep (I : ConstructionInput) (z z' : I.sevenManifold.M) : Prop :=
  ∃ (p p' : BulkCover I.D) (t : ℝ), t ∈ Icc (0 : ℝ) (2 * Real.pi) ∧ p'.1 = I.D.rot t p.1 ∧
    I.P.LT / 16 ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) ∧ z = bulkMap I p ∧ z' = bulkMap I p'

/-- A base-move step: `z = bulkMap p`, `z' = bulkMap p'`, `proj p' = proj p · a_i(t)`, `|t| ≤ 2048`, the whole move
`s ↦ proj p · a_i(st)` staying in `{r_min ≥ L_T/16}`. -/
def BulkMoveStep (I : ConstructionInput) (z z' : I.sevenManifold.M) : Prop :=
  ∃ (p p' : BulkCover I.D) (i : Fin 6) (t : ℝ), |t| ≤ 2048 ∧
    bulkProj I.D p' = Assembly.move (bulkProj I.D p) i t ∧
    (∀ s ∈ Icc (0 : ℝ) 1, I.P.LT / 16 ≤
      rmin I.P.L2 I.P.L3 I.P.LT (Assembly.move (bulkProj I.D p) i (s * t))) ∧
    z = bulkMap I p ∧ z' = bulkMap I p'

/-- An (undirected) elementary link of the bulk chain. -/
def BulkLink (I : ConstructionInput) (z z' : I.sevenManifold.M) : Prop :=
  BulkFibreStep I z z' ∨ BulkFibreStep I z' z ∨ BulkMoveStep I z z' ∨ BulkMoveStep I z' z

/-- A point with `r ≥ L_T/4` is the image of a bulk point of the same radius. -/
theorem bulk_far_points (I : ConstructionInput) (x : I.sevenManifold.M) (hx : I.P.LT / 4 ≤ I.rM x) :
    ∃ p : BulkCover I.D, bulkMap I p = x ∧ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) = I.rM x := by
  have hR : I.P.R < I.rM x := by linarith [I.P.R_lt_LT, I.P.LT_pos]
  obtain ⟨p, hp⟩ := (l4Inputs I).bulkMap_onto x hR
  refine ⟨p, hp, ?_⟩
  rw [← hp]
  exact ((l4Inputs I).bulkMap_radius p).symm

variable {Is : ℕ → ConstructionInput}

section DbfSec
open BulkTorsion
theorem dbf_xlog_tendsto (C : ℝ) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun k ↦ C * ε k * Real.log (1 / ε k)) atTop (nhds 0) := by
  have h1 : Tendsto (fun k ↦ -C * (ε k * Real.log (ε k))) atTop (nhds (-C * (0 * Real.log 0))) :=
    (((Real.continuous_mul_log.tendsto 0).comp hε).const_mul (-C))
  simp only [zero_mul, mul_zero] at h1
  refine h1.congr (fun k ↦ ?_)
  rw [one_div, Real.log_inv]
  ring

/-- **`bulk_speed` on `{r_min ≥ 2r_c}`.** There `φ_app = φ_add` (`ApproxSolution.bulk_eq`), `|c_F − 1| ≤ Cε log(1/ε) → 0`
(`cF_near_one`) and `exists_formInner_add_le` give `g_app ≤ 4 g_std` (helpers `DiamBulkAux3`). -/
theorem bulk_speed_far (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ (Cm : ℝ) (k₀ : ℕ), ∀ k, k₀ ≤ k → ∀ p : BulkCover (Is (k + Sf.N₀)).D,
      2 * Scales.rc (Is (k + Sf.N₀)).P ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
        (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) →
      ∀ v : E7, Assembly.formInner (atPoint (Sf.S k).φ (bulkMap (Is (k + Sf.N₀)) p))
          (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) ≤
        Cm * ((atPoint (thetaCover (Is (k + Sf.N₀)).D).val p ![v]) ^ 2 +
          ∑ i : Fin 6, (eC i p ![v]) ^ 2) := by
  obtain ⟨δ, hδ0, hδ⟩ := Assembly.exists_formInner_add_le
  obtain ⟨C0, hC0⟩ := cF_near_one hI
  set SV : ℝ := ∑ F, ‖Vs F‖ with hSV
  have hε : Tendsto (fun k ↦ Scales.ε (Is (k + Sf.N₀)).P) atTop (nhds 0) :=
    (fam_scales hI Sf).gs_LT
  have htend := dbf_xlog_tendsto (C0 * SV) hε
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((tendsto_order.1 htend).2 δ hδ0)
  refine ⟨4, k₀, fun k hk p hp v ↦ ?_⟩
  refine dbf_speed (Sf.S k) δ hδ p hp ?_ v
  have hrc : Scales.rc (Is (k + Sf.N₀)).P ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
      (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) := by
    have : 0 < Scales.rc (Is (k + Sf.N₀)).P := by
      simp only [Scales.rc]; linarith [(Is (k + Sf.N₀)).P.LT_pos]
    linarith
  have hbd : ∀ F : Fin 4, |cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p) F - 1| ≤
      C0 * Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) :=
    fun F ↦ hC0 (k + Sf.N₀) (famOf F) _ hrc
  calc ∑ F, |cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p) F - 1| * ‖Vs F‖
      ≤ ∑ F, (C0 * Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P)) * ‖Vs F‖ :=
        Finset.sum_le_sum fun F _ ↦ mul_le_mul_of_nonneg_right (hbd F) (norm_nonneg _)
    _ = (C0 * SV) * Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) := by
        rw [← Finset.mul_sum, hSV]; ring
    _ ≤ δ := (hk₀ k hk).le

/-- **B1-shell.** The bound of `bulk_speed` on the shell
`L_T/16 ≤ r_min ≤ 2r_c = L_T/4`, where `φ_app ≠ φ_add`. Missing ingredient (no available fact covers it): a pointwise
metric comparison between the core product structure and the bulk coframe on the shell, i.e. for `q` in the core cover with
`L_T/16 ≤ g_s r_Y(q) ≤ L_T/4` and the lift `Φ_F : q ↦ p` of `ν_F` (`coreMap_bulkMap`), `‖w‖²_{g_prod} ≤ C(θ̃² + Σ eⁱ²)(dΦ_F w)`
uniformly in `k`. It needs `NearPlaneData'.lift_theta`/`lift_proj` in the end chart and `AH.metric_close` at order `0`
(none stated for `g_{prod}` against `(θ̃, eⁱ)`); then `ApproxSolution.close` (`err → 0`) with `exists_formInner_add_le`
gives `g_app ≤ 4 g_prod`. -/
theorem bulk_speed_shell (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ (Cm : ℝ) (k₀ : ℕ), ∀ k, k₀ ≤ k → ∀ p : BulkCover (Is (k + Sf.N₀)).D,
      (Is (k + Sf.N₀)).P.LT / 16 ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
        (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) →
      rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) ≤
        2 * Scales.rc (Is (k + Sf.N₀)).P →
      ∀ v : E7, Assembly.formInner (atPoint (Sf.S k).φ (bulkMap (Is (k + Sf.N₀)) p))
          (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) ≤
        Cm * ((atPoint (thetaCover (Is (k + Sf.N₀)).D).val p ![v]) ^ 2 +
          ∑ i : Fin 6, (eC i p ![v]) ^ 2) :=
  bulk_speed_shell' hI hF Sf Yc hY

/-- **B1 (from `bulk_speed_far` and the lemma `bulk_speed_shell`).** Upper bound of the metric `g_app` through the bulk coframe: for `k` large and every bulk point `p`
with `r_min(p) ≥ L_T/16`, `g_app(d bulkMap v, d bulkMap v) ≤ C_m (θ̃(v)² + Σᵢ eⁱ(v)²)`.
Scales: `C_m` does not depend on `k`. Proof plan: on `r_min ≥ 2r_c` one has `φ_app = φ_add` (`ApproxSolution.bulk_eq`) and
`g_{φ_add} ≤ 4 g_std` by `exists_formInner_add_le` since `|c_F − 1| ≤ Cε log(1/ε) → 0` (`cF_near_one`); on
`L_T/16 ≤ r_min ≤ 2r_c` one compares `φ_app` with `φ_prod` by `ApproxSolution.close` (`err → 0`) and `g_prod` with
`θ̃² + Σ eⁱ²` by the end chart of `Y` (`AH.metric_close` at order 0, `NearPlaneData'.lift_theta`, `lift_proj`);
here `Yc`, `hY` are needed (uniformity of the package). -/
theorem bulk_speed (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ (Cm : ℝ) (k₀ : ℕ), ∀ k, k₀ ≤ k → ∀ p : BulkCover (Is (k + Sf.N₀)).D,
      (Is (k + Sf.N₀)).P.LT / 16 ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
        (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) →
      ∀ v : E7, Assembly.formInner (atPoint (Sf.S k).φ (bulkMap (Is (k + Sf.N₀)) p))
          (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v) ≤
        Cm * ((atPoint (thetaCover (Is (k + Sf.N₀)).D).val p ![v]) ^ 2 +
          ∑ i : Fin 6, (eC i p ![v]) ^ 2) := by
  obtain ⟨C1, k1, h1⟩ := bulk_speed_far hI hF Sf Yc hY
  obtain ⟨C2, k2, h2⟩ := bulk_speed_shell hI hF Sf Yc hY
  refine ⟨max C1 C2, max k1 k2, fun k hk p hp v ↦ ?_⟩
  have hX : 0 ≤ (atPoint (thetaCover (Is (k + Sf.N₀)).D).val p ![v]) ^ 2 +
      ∑ i : Fin 6, (eC i p ![v]) ^ 2 := by positivity
  rcases le_total (2 * Scales.rc (Is (k + Sf.N₀)).P)
      (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p)) with h | h
  · exact (h1 k ((le_max_left _ _).trans hk) p h v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)
  · exact (h2 k ((le_max_right _ _).trans hk) p hp h v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hX)
end DbfSec

/-- **B2 (from B1).** A fibre step costs `≤ C g_s · 2π ≤ C' L_b` (from `bulk_speed`: along `t ↦ rot_t p` one has
`θ̃(∂_t) = g_s` (`EqPrequantumDatum.θ_generator`) and `eⁱ(∂_t) = 0` (`proj ∘ rot_t = proj`, `coframeCover` is a pull-back by
`bulkProj`); `riemannianEDist_le_pathELength`; `g_s < L_T < L_b`). -/
theorem bulk_fibre_dist (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k, k₀ ≤ k → ∀ z z' : (Sf.datum hI k).M,
      BulkFibreStep (Is (k + Sf.N₀)) z z' → bdist (Sf.datum hI k) z z' ≤
        ENNReal.ofReal (C * (Sf.datum hI k).Lb) := by
  obtain ⟨Cm, k₀, hB⟩ := bulk_speed hI hF Sf Yc hY
  refine ⟨Real.sqrt (max Cm 0) * (2 * Real.pi), k₀, fun k hk z z' hstep ↦ ?_⟩
  obtain ⟨p, p', t, ht, hp', hr, rfl, rfl⟩ := hstep
  have hgs := fam_gs_lt hI (k + Sf.N₀)
  have hLT := fam_LT_lt hI (k + Sf.N₀)
  have hgsLb : (Is (k + Sf.N₀)).P.gs ≤ (Sf.datum hI k).Lb := (hgs.trans hLT).le
  have hgs0 := (Is (k + Sf.N₀)).P.gs_pos
  have hpi := Real.pi_pos
  set Λ : ℝ := Real.sqrt (max Cm 0) * ((Is (k + Sf.N₀)).P.gs * (2 * Real.pi)) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hp'eq : p' = dblFib (Is (k + Sf.N₀)) p t 1 := Subtype.ext (hp'.trans (by rw [dblFib_val, one_mul]))
  have hp0 : p = dblFib (Is (k + Sf.N₀)) p t 0 := Subtype.ext (by rw [dblFib_val, zero_mul, (Is (k + Sf.N₀)).D.rot_zero])
  set c : ℝ → (Sf.datum hI k).M := fun u ↦ bulkMap (Is (k + Sf.N₀)) (dblFib (Is (k + Sf.N₀)) p t u) with hc
  have hcsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₇ 1 c (Icc 0 1) :=
    (((bulkMap_smooth (Is (k + Sf.N₀))).comp (dblFib_smooth (Is (k + Sf.N₀)) p t)).of_le (by simp)).contMDiffOn
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 2 * Real.pi := ht.2
  have key := dbl_curve_dist (Sf.datum hI k) c 1 Λ zero_le_one hΛ0 hcsm (fun u hu ↦ by
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘₇ (dblFib (Is (k + Sf.N₀)) p t) u :=
      ((dblFib_smooth (Is (k + Sf.N₀)) p t) u).mdifferentiableAt (by simp)
    have hbm : MDifferentiableAt 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) (dblFib (Is (k + Sf.N₀)) p t u) :=
      ((bulkMap_smooth (Is (k + Sf.N₀))) _).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp u hbm hd
    have hmf : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c u 1 =
        mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) (dblFib (Is (k + Sf.N₀)) p t u) (dblFibV (Is (k + Sf.N₀)) p t u) :=
      congrArg (fun L => L (1 : ℝ)) hcomp
    have hrr : (Is (k + Sf.N₀)).P.LT / 16 ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D (dblFib (Is (k + Sf.N₀)) p t u)) := by
      rw [dblFib_proj]; exact hr
    have hb := hB k hk (dblFib (Is (k + Sf.N₀)) p t u) hrr (dblFibV (Is (k + Sf.N₀)) p t u)
    rw [dblFib_theta] at hb
    simp only [dblFib_eC, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      add_zero] at hb
    have hrw : Assembly.formInner (atPoint (Sf.datum hI k).φ (c u)) (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c u 1)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c u 1) = Assembly.formInner (atPoint (Sf.S k).φ (bulkMap (Is (k + Sf.N₀)) (dblFib (Is (k + Sf.N₀)) p t u)))
        (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) (dblFib (Is (k + Sf.N₀)) p t u) (dblFibV (Is (k + Sf.N₀)) p t u))
        (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) (dblFib (Is (k + Sf.N₀)) p t u) (dblFibV (Is (k + Sf.N₀)) p t u)) := by
      rw [hmf]; rfl
    rw [hrw]
    refine hb.trans ?_
    have hsq : Λ ^ 2 = max Cm 0 * ((Is (k + Sf.N₀)).P.gs * (2 * Real.pi)) ^ 2 := by
      rw [hΛ, mul_pow, Real.sq_sqrt (le_max_right _ _)]
    rw [hsq]
    have : ((Is (k + Sf.N₀)).P.gs * t) ^ 2 ≤ ((Is (k + Sf.N₀)).P.gs * (2 * Real.pi)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_left ht1 hgs0.le
    nlinarith [mul_nonneg (sub_nonneg.2 (le_max_left Cm 0)) (sq_nonneg ((Is (k + Sf.N₀)).P.gs * t)),
      mul_nonneg (le_max_right Cm 0) (sub_nonneg.2 this)])
  have e0 : bulkMap (Is (k + Sf.N₀)) p = c 0 := by
    show bulkMap (Is (k + Sf.N₀)) p = bulkMap (Is (k + Sf.N₀)) (dblFib (Is (k + Sf.N₀)) p t 0); rw [← hp0]
  have e1 : bulkMap (Is (k + Sf.N₀)) p' = c 1 := by
    show bulkMap (Is (k + Sf.N₀)) p' = bulkMap (Is (k + Sf.N₀)) (dblFib (Is (k + Sf.N₀)) p t 1); rw [← hp'eq]
  have e0' : (TauCeti.WithMetric.toWithMetric (Assembly.formMetric (Sf.datum hI k)) (bulkMap (Is (k + Sf.N₀)) p)) = TauCeti.WithMetric.toWithMetric (Assembly.formMetric (Sf.datum hI k)) (c 0) := by rw [e0]
  have e1' : (TauCeti.WithMetric.toWithMetric (Assembly.formMetric (Sf.datum hI k)) (bulkMap (Is (k + Sf.N₀)) p')) = TauCeti.WithMetric.toWithMetric (Assembly.formMetric (Sf.datum hI k)) (c 1) := by rw [e1]
  show riemannianEDist 𝓘₇ _ _ ≤ _
  rw [e0', e1']
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have hs0 : 0 ≤ Real.sqrt (max Cm 0) := Real.sqrt_nonneg _
  rw [hΛ]
  nlinarith [mul_nonneg hs0 (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * Real.pi) (sub_nonneg.2 hgsLb))]

theorem dbm_L_le (hI : FamilyScales Is) (N : ℕ) (j : Fin 6) : dbmL (Is N).P j ≤ Scales.Lb (Is N).P := by
  have hLT := (fam_LT_lt hI N).le
  have h23 := hI.L2_eq_L3 N
  have hL2 := (Is N).P.L2_pos
  have hb : Scales.Lb (Is N).P = (Is N).P.L2 := by
    simp only [Scales.Lb, ← h23]
    exact Real.sqrt_mul_self hL2.le
  have hc : dbmL (Is N).P j = (Is N).P.LT ∨ dbmL (Is N).P j = (Is N).P.L2 ∨ dbmL (Is N).P j = (Is N).P.L3 := by
    fin_cases j <;> simp [dbmL]
  rcases hc with h | h | h
  · rw [h]; exact hLT
  · rw [h, hb]
  · rw [h, ← h23, hb]

/-- **B3.** A base-move step costs `≤ C L_b`: horizontal lift of the `C¹` path `s ↦ proj p · a_i(st)` in
`{r_min ≥ L_T/16}` (local sections `D.local_section` corrected by `D.rot` so that `θ̃(γ') = 0`; `bulk_lift` gives the
existence of a continuous lift), speed in `g_app` `≤ √C_m |eⁱ(d/ds)| = √C_m L_i |t|` by `bulk_speed`, `L_i ≤ L_b`, `|t| ≤ 2048`;
then the fibre gap by `bulk_fibre_dist`. -/
theorem bulk_move_dist (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k, k₀ ≤ k → ∀ z z' : (Sf.datum hI k).M,
      BulkMoveStep (Is (k + Sf.N₀)) z z' → bdist (Sf.datum hI k) z z' ≤
        ENNReal.ofReal (C * (Sf.datum hI k).Lb) := by
  obtain ⟨Cm, k₁, hB⟩ := bulk_speed hI hF Sf Yc hY
  obtain ⟨C₂, k₂, h₂⟩ := bulk_fibre_dist hI hF Sf Yc hY
  obtain ⟨R₁, hR₁, hR⟩ := hI.R_eq
  have hε : Tendsto (fun k ↦ Scales.ε (Is (k + Sf.N₀)).P) atTop (nhds 0) := (fam_scales hI Sf).gs_LT
  obtain ⟨k₃, hk₃⟩ := eventually_atTop.1 ((tendsto_order.1 (hε.const_mul R₁)).2 (1 / 16) (by norm_num [mul_zero]))
  refine ⟨Real.sqrt (max Cm 0) * 2048 + max C₂ 0, max (max k₁ k₂) k₃, fun k hk z z' hstep ↦ ?_⟩
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk2 : k₂ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hk3 : k₃ ≤ k := (le_max_right _ _).trans hk
  obtain ⟨p, p', i, t, ht, hproj, hrmin, rfl, rfl⟩ := hstep
  have hLb := dbm_L_le hI (k + Sf.N₀) i
  have hLbpos : 0 < (Sf.datum hI k).Lb := Assembly.G2Datum.Lb_pos _
  have hLbeq : (Sf.datum hI k).Lb = Scales.Lb (Is (k + Sf.N₀)).P := rfl
  have hLT0 := (Is (k + Sf.N₀)).P.LT_pos
  have hRlt : (Is (k + Sf.N₀)).P.R < (Is (k + Sf.N₀)).P.LT / 16 := by
    have h := hk₃ k hk3
    simp only [Scales.ε] at h
    rw [← mul_div_assoc, div_lt_iff₀ hLT0] at h
    rw [hR (k + Sf.N₀)]
    linarith
  have hL0 : 0 ≤ dbmL (Is (k + Sf.N₀)).P i := by
    fin_cases i <;> simp [dbmL] <;>
      first | exact (Is (k + Sf.N₀)).P.LT_pos.le | exact (Is (k + Sf.N₀)).P.L2_pos.le | exact (Is (k + Sf.N₀)).P.L3_pos.le
  set Λ : ℝ := Real.sqrt (max Cm 0) * 2048 * (Sf.datum hI k).Lb with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set Φ : ℝ → Nil.H := fun s => Assembly.move (bulkProj (Is (k + Sf.N₀)).D p) i (s * t) with hΦ
  have hr : ∀ s ∈ Icc (0 : ℝ) 1, (Is (k + Sf.N₀)).P.R < rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
      (Is (k + Sf.N₀)).P.LT (Φ s) := fun s hs => hRlt.trans_le (hrmin s hs)
  have hsp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q : BulkCover (Is (k + Sf.N₀)).D, bulkProj (Is (k + Sf.N₀)).D q = Φ s →
      ∀ v : E7, atPoint (thetaCover (Is (k + Sf.N₀)).D).val q ![v] = 0 →
      mfderiv 𝓘₇ 𝓘(ℝ, E6) (Is (k + Sf.N₀)).D.proj q.1 v = fderiv ℝ (fun s => toE6 (Φ s)) s 1 →
      Assembly.formInner (atPoint (Sf.datum hI k).φ (bulkMap (Is (k + Sf.N₀)) q))
        (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) q v) (mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) q v) ≤ Λ ^ 2 := by
    intro s hs q hq v hθ hv
    have hrq : (Is (k + Sf.N₀)).P.LT / 16 ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
        (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D q) := by rw [hq]; exact hrmin s hs
    have hspd := hB k hk1 q hrq v
    have he := dbm_move_eC (Is (k + Sf.N₀)) (bulkProj (Is (k + Sf.N₀)).D p) i t s q hq v hv
    rw [hθ, he] at hspd
    refine (show _ ≤ _ from hspd).trans ?_
    have h1 : (dbmL (Is (k + Sf.N₀)).P i * t) ^ 2 ≤ ((Sf.datum hI k).Lb * 2048) ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_nonneg hL0]
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul (hLbeq ▸ hLb) (ht.trans (by norm_num)) (abs_nonneg _) hLbpos.le
    have h2 : Λ ^ 2 = max Cm 0 * ((Sf.datum hI k).Lb * 2048) ^ 2 := by
      rw [hΛ, mul_pow, mul_pow, Real.sq_sqrt (le_max_right _ _)]; ring
    rw [h2]
    have h3 := mul_le_mul (le_max_left Cm 0) h1 (sq_nonneg _) (le_max_right Cm 0)
    simpa using h3
  obtain ⟨p'', hp''1, hd⟩ := dbm_lift (Is (k + Sf.N₀)) (Sf.datum hI k) (bulkMap (Is (k + Sf.N₀)))
    (bulkMap_smooth (Is (k + Sf.N₀))) Λ hΛ0 Φ (dbm_move_contDiff _ i t) hr hsp p
    (by simp [hΦ, Assembly.move_zero])
  have hpp : bulkProj (Is (k + Sf.N₀)).D p'' = bulkProj (Is (k + Sf.N₀)).D p' := by
    rw [hp''1, hproj]; simp [hΦ]
  obtain ⟨τ, hτ, hτe⟩ := dbm_rot_Icc (Is (k + Sf.N₀)) p'' p' hpp
  have hr1 : (Is (k + Sf.N₀)).P.LT / 16 ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
      (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p'') := by
    rw [hp''1]; exact hrmin 1 ⟨zero_le_one, le_rfl⟩
  have b2 := h₂ k hk2 _ _ (show BulkFibreStep (Is (k + Sf.N₀)) (bulkMap (Is (k + Sf.N₀)) p'')
    (bulkMap (Is (k + Sf.N₀)) p') from ⟨p'', p', τ, hτ, hτe, hr1, rfl, rfl⟩)
  have tri := riemannianEDist_triangle (I := 𝓘₇)
    (x := TauCeti.WithMetric.toWithMetric (Assembly.formMetric (Sf.datum hI k)) (bulkMap (Is (k + Sf.N₀)) p))
    (y := TauCeti.WithMetric.toWithMetric (Assembly.formMetric (Sf.datum hI k)) (bulkMap (Is (k + Sf.N₀)) p''))
    (z := TauCeti.WithMetric.toWithMetric (Assembly.formMetric (Sf.datum hI k)) (bulkMap (Is (k + Sf.N₀)) p'))
  have hd' : riemannianEDist 𝓘₇ (TauCeti.WithMetric.toWithMetric (Assembly.formMetric (Sf.datum hI k)) (bulkMap (Is (k + Sf.N₀)) p))
      (TauCeti.WithMetric.toWithMetric (Assembly.formMetric (Sf.datum hI k)) (bulkMap (Is (k + Sf.N₀)) p'')) ≤ ENNReal.ofReal Λ := hd
  show riemannianEDist 𝓘₇ _ _ ≤ _
  refine tri.trans ?_
  have b2' : bdist (Sf.datum hI k) (bulkMap (Is (k + Sf.N₀)) p'') (bulkMap (Is (k + Sf.N₀)) p') ≤
      ENNReal.ofReal (max C₂ 0 * (Sf.datum hI k).Lb) :=
    b2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hLbpos.le))
  have hc0 : 0 ≤ max C₂ 0 * (Sf.datum hI k).Lb := by positivity
  calc _ ≤ ENNReal.ofReal Λ + ENNReal.ofReal (max C₂ 0 * (Sf.datum hI k).Lb) := add_le_add hd' b2'
    _ = ENNReal.ofReal (Λ + max C₂ 0 * (Sf.datum hI k).Lb) := (ENNReal.ofReal_add hΛ0 hc0).symm
    _ = _ := by rw [hΛ]; ring_nf

section DbcSec
variable (I : ConstructionInput)

/-- Chains of at most `n` links. -/
def DbcChain (n : ℕ) (x y : I.sevenManifold.M) : Prop :=
  ∃ z : ℕ → I.sevenManifold.M, z 0 = x ∧ z n = y ∧ ∀ i < n, BulkLink I (z i) (z (i + 1))

variable {I}

theorem dbc_link_symm {x y : I.sevenManifold.M} (h : BulkLink I x y) : BulkLink I y x := by
  unfold BulkLink at h ⊢
  tauto

theorem dbc_refl (x : I.sevenManifold.M) : DbcChain I 0 x x :=
  ⟨fun _ => x, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

theorem dbc_link {x y : I.sevenManifold.M} (h : BulkLink I x y) : DbcChain I 1 x y := by
  refine ⟨fun i => if i = 0 then x else y, by simp, by simp, fun i hi => ?_⟩
  have : i = 0 := by omega
  subst this
  simpa using h

theorem dbc_symm {n : ℕ} {x y : I.sevenManifold.M} (h : DbcChain I n x y) : DbcChain I n y x := by
  obtain ⟨z, h0, hn, hl⟩ := h
  refine ⟨fun i => z (n - i), by simpa using hn, by simpa using h0, fun i hi => ?_⟩
  have := dbc_link_symm (hl (n - (i + 1)) (by omega))
  have e : n - (i + 1) + 1 = n - i := by omega
  rw [e] at this
  simpa using this

theorem dbc_trans {n m : ℕ} {x y w : I.sevenManifold.M} (h1 : DbcChain I n x y)
    (h2 : DbcChain I m y w) : DbcChain I (n + m) x w := by
  obtain ⟨z, h0, hn, hl⟩ := h1
  obtain ⟨u, g0, gm, gl⟩ := h2
  refine ⟨fun i => if i ≤ n then z i else u (i - n), by simpa using h0, ?_, fun i hi => ?_⟩
  · by_cases hm : m = 0
    · subst hm; simp [hn, ← g0, gm]
    · have : ¬ (n + m ≤ n) := by omega
      simp [this, gm]
  · by_cases hi1 : i + 1 ≤ n
    · have e1 : i ≤ n := by omega
      simp only [e1, hi1, if_true]
      exact hl i (by omega)
    · by_cases hin : i = n
      · subst hin
        simp only [le_refl, if_true, hi1, if_false, hn]
        have := gl 0 (by omega)
        simpa [g0] using this
      · have e1 : ¬ i ≤ n := by omega
        simp only [e1, hi1, if_false]
        have := gl (i - n) (by omega)
        have e : i - n + 1 = i + 1 - n := by omega
        rw [e] at this
        exact this

/-- A list of base moves (staying in `{r_min ≥ L_T/16}`) lifts to a chain of links starting at any bulk point. -/
theorem dbc_moves (I : ConstructionInput) (ms : List (Fin 6 × ℝ)) :
    ∀ (p : BulkCover I.D), (∀ m ∈ ms, |m.2| ≤ 2048) →
    Assembly.MovesStayIn {z | I.P.LT / 16 ≤ rmin I.P.L2 I.P.L3 I.P.LT z} (bulkProj I.D p) ms →
    ∃ p' : BulkCover I.D, bulkProj I.D p' = Assembly.runMoves (bulkProj I.D p) ms ∧
      DbcChain I ms.length (bulkMap I p) (bulkMap I p') := by
  induction ms with
  | nil => intro p _ _; exact ⟨p, by simp [Assembly.runMoves_nil], dbc_refl _⟩
  | cons m ms ih =>
    intro p hb hS
    rw [Assembly.MovesStayIn_cons_iff] at hS
    obtain ⟨h1, h2⟩ := hS
    let γ : C(unitInterval, H) := ⟨fun s => Assembly.move (bulkProj I.D p) m.1 ((s : ℝ) * m.2),
      (Assembly.continuous_move _ _).comp (continuous_subtype_val.mul continuous_const)⟩
    have h0 : bulkProj I.D p = γ 0 := by
      show bulkProj I.D p = Assembly.move (bulkProj I.D p) m.1 (((0 : unitInterval) : ℝ) * m.2)
      simp [Assembly.move_zero]
    have hγ : ∀ t, I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (γ t) := fun t => by
      have := h1 (t : ℝ) ⟨t.2.1, t.2.2⟩
      have h16 : I.P.LT / 16 ≤ rmin I.P.L2 I.P.L3 I.P.LT (Assembly.move (bulkProj I.D p) m.1 ((t : ℝ) * m.2)) := this
      have := I.P.R_lt_LT
      exact lt_of_lt_of_le (by linarith) h16
    obtain ⟨γ', hγ0, hγp⟩ := bulk_lift I γ p h0 hγ
    have hp1 : bulkProj I.D (γ' 1) = Assembly.move (bulkProj I.D p) m.1 m.2 := by
      rw [hγp]
      show Assembly.move (bulkProj I.D p) m.1 (((1 : unitInterval) : ℝ) * m.2) = _
      simp
    have hS2 : Assembly.MovesStayIn {z | I.P.LT / 16 ≤ rmin I.P.L2 I.P.L3 I.P.LT z}
        (bulkProj I.D (γ' 1)) ms := by rw [hp1]; exact h2
    obtain ⟨p', hp', hc⟩ := ih (γ' 1) (fun m' hm' => hb m' (by simp [hm'])) hS2
    refine ⟨p', ?_, ?_⟩
    · rw [hp', hp1, Assembly.runMoves_cons]
    · have step : BulkLink I (bulkMap I p) (bulkMap I (γ' 1)) :=
        Or.inr (Or.inr (Or.inl ⟨p, γ' 1, m.1, m.2, hb m (by simp), hp1,
          fun s hs => h1 s hs, rfl, rfl⟩))
      have := dbc_trans (dbc_link step) hc
      rwa [show 1 + ms.length = (m :: ms).length by simp [add_comm]] at this

theorem dbc_rot_int (I : ConstructionInput) (n : ℤ) (p : I.D.P) :
    I.D.rot (2 * Real.pi * n) p = p := by
  induction n using Int.induction_on with
  | zero => simp [I.D.rot_zero]
  | succ k ih =>
    have : 2 * Real.pi * (((k : ℤ) + 1 : ℤ) : ℝ) = 2 * Real.pi * ((k : ℤ) : ℝ) + 2 * Real.pi := by
      push_cast; ring
    rw [this, I.D.rot_add, I.D.rot_two_pi, ih]
  | pred k ih =>
    have : 2 * Real.pi * ((-(k : ℤ) - 1 : ℤ) : ℝ) + 2 * Real.pi = 2 * Real.pi * ((-(k : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    have h2 := I.D.rot_add (2 * Real.pi * ((-(k : ℤ) - 1 : ℤ) : ℝ)) (2 * Real.pi) p
    rw [this, I.D.rot_two_pi, ih] at h2
    exact h2.symm

/-- Two bulk points over the same base point differ by a rotation `t ∈ [0, 2π]`. -/
theorem dbc_rot_Icc (I : ConstructionInput) (p q : BulkCover I.D)
    (h : bulkProj I.D p = bulkProj I.D q) : ∃ t ∈ Icc (0 : ℝ) (2 * Real.pi), q.1 = I.D.rot t p.1 := by
  obtain ⟨t, ht⟩ := I.D.fibre_orbit p.1 q.1 (Subtype.ext h)
  have hpi : 0 < 2 * Real.pi := by positivity
  set n : ℤ := ⌊t / (2 * Real.pi)⌋ with hn
  have h1 := Int.floor_le (t / (2 * Real.pi))
  have h2 := Int.lt_floor_add_one (t / (2 * Real.pi))
  refine ⟨t - 2 * Real.pi * n, ⟨?_, ?_⟩, ?_⟩
  · have := (le_div_iff₀ hpi).1 h1; linarith
  · have := (div_lt_iff₀ hpi).1 h2; nlinarith
  · rw [ht]
    have : t = (t - 2 * Real.pi * n) + 2 * Real.pi * n := by ring
    conv_lhs => rw [this]
    rw [I.D.rot_add, dbc_rot_int]

/-- Translation by an element of `Γ ⊂ Π̂` brings a bulk point to a bounded base point. -/
theorem dbc_translate (I : ConstructionInput) (p : BulkCover I.D) :
    ∃ p0 : BulkCover I.D, bulkMap I p0 = bulkMap I p ∧
      rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p0) = rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) ∧
      DbxBox 3 (bulkProj I.D p0) := by
  obtain ⟨γ, hγ, hb⟩ := dbx_gamma_box (bulkProj I.D p)
  let g : Pihat := ⟨L γ, Pi_le_Pihat (GammaP_le_Pi (L_mem_GammaP hγ))⟩
  have hproj : bulkProj I.D (g • p) = γ * bulkProj I.D p := by
    simp [bulkProj, I.D.proj_lift, g]
  refine ⟨g • p, bulkMap_invariant I g p, ?_, by rw [hproj]; exact hb⟩
  exact rTot_lift I.D g p.1

/-- From a bulk point with `r ≥ L_T/4`: at most four links to a grid point with bounded coordinates. -/
theorem dbc_to_grid (I : ConstructionInput) (p : BulkCover I.D)
    (hp : I.P.LT / 4 ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p)) :
    ∃ n ≤ 4, ∃ p1 : BulkCover I.D, DbcChain I n (bulkMap I p) (bulkMap I p1) ∧
      Assembly.AllGood (bulkProj I.D p1) ∧ DbxBox 20 (bulkProj I.D p1) := by
  obtain ⟨p0, hm, hr, hbx⟩ := dbc_translate I p
  have hr5 : I.P.LT / 5 ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p0) := by
    rw [hr]; linarith [I.P.LT_pos]
  obtain ⟨ms, hlen, hms, hgood, hstay⟩ := Assembly.escape_to_grid I.P.LT_pos I.P.L2_ge I.P.L3_ge _ hr5
  obtain ⟨p1, hp1, hc⟩ := dbc_moves I ms p0 (fun m hm' => (hms m hm').trans (by norm_num)) hstay
  refine ⟨ms.length, hlen, p1, ?_, by rw [hp1]; exact hgood, ?_⟩
  · rw [← hm]; exact hc
  · rw [hp1]; exact dbx_escape_box ms hlen hms hbx

end DbcSec

/-- **B4 (combinatorial; true for every construction input).** Two points of `M` with `r ≥ L_T/4` are joined by a chain
of at most `24` elementary links. Proof plan: lift both to bulk points (`bulk_far_points`); translate by `Π̂` to bounded
coordinates (fundamental domain of the lattice; `bulkMap_invariant`); `Assembly.escape_to_grid` (`≤ 4` moves of size `≤ 1/2`
inside `{r_min ≥ L_T/16}`) at each end; `Assembly.grid_moves` (6 moves inside `{r_min ≥ min(L₂,L₃)/4 ≥ L_T}`); lift each
intermediate point with `bulk_lift` along the (continuous) move; consecutive lifts differ by a fibre step
(`exists_rot_Icc`), at most one per move. Links: `≤ 4 + 6 + 4` moves and `≤ 3` fibre steps ≤ 24 (each junction needs `≤ 1`). -/
theorem bulk_chain (I : ConstructionInput) (x y : I.sevenManifold.M) (hx : I.P.LT / 4 ≤ I.rM x)
    (hy : I.P.LT / 4 ≤ I.rM y) :
    ∃ n : ℕ, n ≤ 24 ∧ ∃ z : ℕ → I.sevenManifold.M, z 0 = x ∧ z n = y ∧ ∀ i < n, BulkLink I (z i) (z (i + 1)) := by
  obtain ⟨px, hpx, hrx⟩ := bulk_far_points I x hx
  obtain ⟨py, hpy, hry⟩ := bulk_far_points I y hy
  obtain ⟨n1, hn1, p1, c1, g1, b1⟩ := dbc_to_grid I px (by rw [hrx]; exact hx)
  obtain ⟨n2, hn2, p2, c2, g2, b2⟩ := dbc_to_grid I py (by rw [hry]; exact hy)
  have hL2 := I.P.L2_pos
  have hL3 := I.P.L3_pos
  have hmin : I.P.LT ≤ min I.P.L2 I.P.L3 / 4 := by
    have := le_min I.P.L2_ge I.P.L3_ge; linarith
  obtain ⟨ms, hlen, hbd, hrun, hstay⟩ := dbx_grid_moves (LT := I.P.LT) hL2 hL3 g1 g2 b1 b2
  have hstay' : Assembly.MovesStayIn {z | I.P.LT / 16 ≤ rmin I.P.L2 I.P.L3 I.P.LT z}
      (bulkProj I.D p1) ms := by
    intro k hk s hs
    have := hstay k hk s hs
    have h' : min I.P.L2 I.P.L3 / 4 ≤ rmin I.P.L2 I.P.L3 I.P.LT _ := this
    show I.P.LT / 16 ≤ rmin I.P.L2 I.P.L3 I.P.LT _
    linarith [I.P.LT_pos]
  obtain ⟨p3, hp3, c3⟩ := dbc_moves I ms p1 hbd hstay'
  rw [hrun] at hp3
  obtain ⟨t, ht0, ht⟩ := dbc_rot_Icc I p3 p2 hp3
  have hr3 : I.P.LT / 16 ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p3) := by
    have := Assembly.rmin_ge_of_allGood (LT := I.P.LT) hL2 hL3 g2
    rw [hp3]; linarith [I.P.LT_pos]
  have hfib : BulkLink I (bulkMap I p3) (bulkMap I p2) := Or.inl ⟨p3, p2, t, ht0, ht, hr3, rfl, rfl⟩
  have all := dbc_trans c1 (dbc_trans c3 (dbc_trans (dbc_link hfib) (dbc_symm c2)))
  rw [hpx, hpy] at all
  obtain ⟨z, h0, hn, hl⟩ := all
  exact ⟨_, by omega, z, h0, hn, hl⟩

/-- Distance along a chain: `d(z 0, z m) ≤ m · c` if every link has `d ≤ c`. -/
theorem dpg_chain_dist (D : G2Datum) (c : ℝ≥0∞) (z : ℕ → D.M)
    (h : ∀ i, bdist D (z i) (z (i + 1)) ≤ c) (m : ℕ) : bdist D (z 0) (z m) ≤ m * c := by
  induction m with
  | zero => simp [bdist, riemannianEDist_self]
  | succ m ih =>
    have t := riemannianEDist_triangle (I := 𝓘₇)
      (x := TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) (z 0))
      (y := TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) (z m))
      (z := TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) (z (m + 1)))
    calc bdist D (z 0) (z (m + 1)) ≤ bdist D (z 0) (z m) + bdist D (z m) (z (m + 1)) := t
      _ ≤ m * c + c := add_le_add ih (h m)
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * c := by push_cast; ring

/-- **`diam_bulk` with the uniformity of the Atiyah–Hitchin package (from the lemmas B1–B4).** -/
theorem diam_bulk_Y (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ C : ℝ, ∀ k (x y : (Sf.datum hI k).M), (Sf.datum hI k).LT / 4 ≤ (Sf.datum hI k).r x →
      (Sf.datum hI k).LT / 4 ≤ (Sf.datum hI k).r y →
      bdist (Sf.datum hI k) x y ≤ ENNReal.ofReal (C * (Sf.datum hI k).Lb) := by
  obtain ⟨C₂, k₂, h₂⟩ := bulk_fibre_dist hI hF Sf Yc hY
  obtain ⟨C₃, k₃, h₃⟩ := bulk_move_dist hI hF Sf Yc hY
  choose B hB using fun k ↦ dp_finite_diam (Sf.datum hI k)
  set C₁ : ℝ := max (max C₂ C₃) 0 with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  set k₀ := max k₂ k₃ with hk₀
  refine ⟨24 * C₁ + ∑ k ∈ Finset.range k₀, |B k| / (Sf.datum hI k).Lb, fun k x y hx hy ↦ ?_⟩
  have hLbpos : 0 < (Sf.datum hI k).Lb := Assembly.G2Datum.Lb_pos _
  have hsum : 0 ≤ ∑ k ∈ Finset.range k₀, |B k| / (Sf.datum hI k).Lb :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (abs_nonneg _) (Assembly.G2Datum.Lb_pos _).le
  by_cases hk : k₀ ≤ k
  · -- chain of at most 24 links, each of length `≤ C₁ L_b`
    obtain ⟨n, hn, z, hz0, hzn, hlink⟩ := bulk_chain (Is (k + Sf.N₀)) x y hx hy
    have hmono : ∀ C : ℝ, C ≤ C₁ → ENNReal.ofReal (C * (Sf.datum hI k).Lb) ≤
        ENNReal.ofReal (C₁ * (Sf.datum hI k).Lb) :=
      fun C hC ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC hLbpos.le)
    have hc2 : C₂ ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
    have hc3 : C₃ ≤ C₁ := (le_max_right _ _).trans (le_max_left _ _)
    have comm : ∀ a b : (Sf.datum hI k).M, bdist (Sf.datum hI k) a b = bdist (Sf.datum hI k) b a :=
      fun a b ↦ riemannianEDist_comm
    have hlk : ∀ i < n, bdist (Sf.datum hI k) (z i) (z (i + 1)) ≤ ENNReal.ofReal (C₁ * (Sf.datum hI k).Lb) := by
      intro i hi
      have hl := hlink i hi
      have b1 := h₂ k ((le_max_left _ _).trans hk)
      have b2 := h₃ k ((le_max_right _ _).trans hk)
      rcases hl with hl | hl | hl | hl
      · exact (b1 _ _ hl).trans (hmono _ hc2)
      · exact (comm (z i) (z (i + 1))).le.trans ((b1 _ _ hl).trans (hmono _ hc2))
      · exact (b2 _ _ hl).trans (hmono _ hc3)
      · exact (comm (z i) (z (i + 1))).le.trans ((b2 _ _ hl).trans (hmono _ hc3))
    set z' : ℕ → (Sf.datum hI k).M := fun i ↦ z (min i n) with hz'
    have hall : ∀ i, bdist (Sf.datum hI k) (z' i) (z' (i + 1)) ≤ ENNReal.ofReal (C₁ * (Sf.datum hI k).Lb) := by
      intro i
      by_cases hi : i < n
      · have e1 : min i n = i := min_eq_left hi.le
        have e2 : min (i + 1) n = i + 1 := min_eq_left hi
        simp only [hz', e1, e2]
        exact hlk i hi
      · have e1 : min i n = n := min_eq_right (not_lt.1 hi)
        have e2 : min (i + 1) n = n := min_eq_right (by omega)
        simp only [hz', e1, e2, bdist, riemannianEDist_self]
        exact bot_le
    have hch := dpg_chain_dist (Sf.datum hI k) _ z' hall n
    have e0 : z' 0 = x := by simp [hz', hz0]
    have en : z' n = y := by simp [hz', hzn]
    rw [e0, en] at hch
    refine hch.trans ?_
    have h24 : (n : ℝ≥0∞) ≤ 24 := by exact_mod_cast hn
    calc (n : ℝ≥0∞) * ENNReal.ofReal (C₁ * (Sf.datum hI k).Lb)
        ≤ 24 * ENNReal.ofReal (C₁ * (Sf.datum hI k).Lb) := by gcongr
      _ = ENNReal.ofReal (24 * (C₁ * (Sf.datum hI k).Lb)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 24), ENNReal.ofReal_ofNat]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [mul_nonneg hsum hLbpos.le]
  · have hkk : k ∈ Finset.range k₀ := Finset.mem_range.2 (not_le.1 hk)
    refine (hB k x y).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : |B k| / (Sf.datum hI k).Lb ≤ ∑ j ∈ Finset.range k₀, |B j| / (Sf.datum hI j).Lb :=
      Finset.single_le_sum (f := fun j ↦ |B j| / (Sf.datum hI j).Lb)
        (fun j _ ↦ div_nonneg (abs_nonneg _) (Assembly.G2Datum.Lb_pos _).le) hkk
    have h2 : |B k| ≤ (∑ j ∈ Finset.range k₀, |B j| / (Sf.datum hI j).Lb) * (Sf.datum hI k).Lb := by
      calc |B k| = |B k| / (Sf.datum hI k).Lb * (Sf.datum hI k).Lb := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hLbpos.le
    have h3 : 0 ≤ 24 * C₁ * (Sf.datum hI k).Lb := by positivity
    nlinarith [le_abs_self (B k)]

end Approx
end EinsteinSmallDiameter
