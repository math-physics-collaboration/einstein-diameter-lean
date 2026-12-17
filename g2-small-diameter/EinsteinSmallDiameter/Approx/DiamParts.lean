import EinsteinSmallDiameter.Approx.Verify
import EinsteinSmallDiameter.Approx.DiamPartsAux6
import EinsteinSmallDiameter.Approx.DiamBulkParts

/-!
# Decomposition of `fam_diam`

`fam_diam'` (same statement as `fam_diam`) is proved from two lemmas by the triangle inequality for the
Riemannian distance of `g_{φ_app}`:
* `diam_bulk` — two points with `r ≥ L_T/4 = 2r_c` are at distance `≤ C L_b` (escape to the grid, grid moves,
  horizontal lifts, fibre cost; `g_app = g_add ≍ θ̃² + g₀` there);
* `diam_core` — every point with `r ≤ L_T/4` is at distance `≤ C L_b` from a point with `r ≥ L_T/4`
  (core escape: radial curve in `Y` through the end chart `AH.endMap`, `g_app` close to `g_prod`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable {Is : ℕ → ConstructionInput}

/-- The distance of `g_{φ}` between two points of the manifold of a datum. -/
noncomputable def gDist (D : G2Datum) (x y : D.M) : ℝ≥0∞ :=
  riemannianEDist 𝓘(ℝ, E7) (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) x)
    (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) y)

section DiamCoreY

open Set
local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- `x ↦ C x log(1/x)` tends to `0` along `x → 0`. -/
theorem dpf_xlog_tendsto (C : ℝ) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun k ↦ C * ε k * Real.log (1 / ε k)) atTop (nhds 0) := by
  have h1 : Tendsto (fun k ↦ -C * (ε k * Real.log (ε k))) atTop (nhds (-C * (0 * Real.log 0))) :=
    (((Real.continuous_mul_log.tendsto 0).comp hε).const_mul (-C))
  simp only [zero_mul, mul_zero] at h1
  refine h1.congr (fun k ↦ ?_)
  rw [one_div, Real.log_inv]
  ring

/-- The hit-path property of an Atiyah–Hitchin package with constant `Cd`. -/
def DpHit (Cd : ℝ) (AH : AtiyahHitchinData) : Prop :=
  ∀ (y : AH.Y) (ρ : ℝ), AH.r y ≤ ρ → ∀ η : ℝ, 0 < η →
      ∃ (γ : ℝ → AH.Y) (T : ℝ), 0 ≤ T ∧ T ≤ 1 ∧ γ 0 = y ∧
        ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₄ 1 γ (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, AH.r (γ t) ≤ ρ) ∧ AH.r (γ T) = ρ ∧
        pathELength 𝓘₄ γ 0 T ≤ ENNReal.ofReal (Cd * (2 + 2 * ρ) + η)

/-- **`diam_core` with the uniformity of the Atiyah–Hitchin package (uses `err ≤ δ` for large `k`, the escape step
`dpe_escape`, and `dp_finite_diam` for the finitely many remaining indices).** `diam_core` itself is not provable as stated:
`FamilyScales` does not tie `(Is N).AH` to a fixed package, and the constant `C` depends on it; `Top.target_of_inputs` has
`hY : ∀ N, (Is N).AH = Yc.ah`, which is exactly the extra hypothesis used here. -/
theorem diam_core_Y (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ C : ℝ, ∀ k (x : (Sf.datum hI k).M), (Sf.datum hI k).r x ≤ (Sf.datum hI k).LT / 4 →
      ∃ x' : (Sf.datum hI k).M, (Sf.datum hI k).LT / 4 ≤ (Sf.datum hI k).r x' ∧
        gDist (Sf.datum hI k) x x' ≤ ENNReal.ofReal (C * (Sf.datum hI k).Lb) := by
  obtain ⟨δ, hδpos, hδ⟩ := Assembly.exists_formInner_add_le
  obtain ⟨Cd, hCd0, hQ⟩ := dp_hit_path_Y Yc.ah Yc rfl
  have hQ' : DpHit Cd Yc.ah := hQ
  have hhit : ∀ N, DpHit Cd (Is N).AH := fun N ↦ by rw [hY N]; exact hQ'
  have hε : Tendsto (fun k ↦ (Sf.datum hI k).gs / (Sf.datum hI k).LT) atTop (nhds 0) :=
    (fam_scales hI Sf).gs_LT
  have htend := dpf_xlog_tendsto Sf.C hε
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((tendsto_order.1 htend).2 δ hδpos)
  choose B hB using fun k ↦ dp_finite_diam (Sf.datum hI k)
  refine ⟨(5 * Cd + 2) + ∑ k ∈ Finset.range k₀, |B k| / (Sf.datum hI k).Lb, fun k x hx ↦ ?_⟩
  have hgs := fam_gs_lt hI (k + Sf.N₀)
  have hLb := fam_LT_lt hI (k + Sf.N₀)
  have hτ := fam_τ₀_ne (Is := Is) (k + Sf.N₀)
  have hr1 : (Is (k + Sf.N₀)).P.r1 = (Is (k + Sf.N₀)).P.LT / 4 := hI.r1_eq _
  have hLbpos : 0 < (Sf.datum hI k).Lb := Assembly.G2Datum.Lb_pos _
  have hsum : 0 ≤ ∑ k ∈ Finset.range k₀, |B k| / (Sf.datum hI k).Lb :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (abs_nonneg _) (Assembly.G2Datum.Lb_pos _).le
  by_cases hk : k₀ ≤ k
  · have herr : (Sf.S k).err ≤ δ := by
      rw [Sf.err_eq k]; exact (hk₀ k hk).le
    have hlen : ∀ (F : Fam) (n : E3) (γ : ℝ → (Is (k + Sf.N₀)).AH.Y) (T : ℝ) (hT : 0 ≤ T)
        (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₄ 1 γ (Icc 0 T))
        (hr : ∀ t ∈ Icc 0 T, (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (γ t) < (Is (k + Sf.N₀)).P.r1)
        (ℓ' : ℝ≥0∞), 0 < ℓ' → pathELength 𝓘₄ γ 0 T ≤ ℓ' →
        riemannianEDist 𝓘₇
          (TauCeti.WithMetric.toWithMetric (Assembly.formMetricOf (Sf.S k).φ (Sf.S k).smooth (Sf.S k).positive)
            ((l4Inputs (Is (k + Sf.N₀))).coreMap F ⟨(n, γ 0), hr 0 ⟨le_rfl, hT⟩⟩))
          (TauCeti.WithMetric.toWithMetric (Assembly.formMetricOf (Sf.S k).φ (Sf.S k).smooth (Sf.S k).positive)
            ((l4Inputs (Is (k + Sf.N₀))).coreMap F ⟨(n, γ T), hr T ⟨hT, le_rfl⟩⟩)) ≤
          ENNReal.ofReal (2 * (Is (k + Sf.N₀)).P.gs) * ℓ' := by
      intro F n γ T hT hγ hr ℓ' hℓ hle
      exact (dpc_length (Sf.S k) Yc (hY _).symm δ hδ herr F n γ T hT hγ hr).trans
        (mul_le_mul_right hle _)
    obtain ⟨x', hx', hd⟩ := dpe_escape (Sf.S k) hgs hLb hτ hr1 Cd hCd0 (hhit _)
      (ENNReal.ofReal (2 * (Is (k + Sf.N₀)).P.gs)) hlen x hx
    refine ⟨x', hx', ?_⟩
    refine hd.trans ?_
    have hg0 := (Is (k + Sf.N₀)).P.gs_pos
    have hLT0 := (Is (k + Sf.N₀)).P.LT_pos
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : 2 * (Is (k + Sf.N₀)).P.gs * (Cd * (2 + (Is (k + Sf.N₀)).P.LT / (2 * (Is (k + Sf.N₀)).P.gs)) + 1) =
        4 * (Is (k + Sf.N₀)).P.gs * Cd + Cd * (Is (k + Sf.N₀)).P.LT + 2 * (Is (k + Sf.N₀)).P.gs := by
      field_simp; ring
    rw [e1]
    show _ ≤ ((5 * Cd + 2) + ∑ k ∈ Finset.range k₀, |B k| / (Sf.datum hI k).Lb) * Scales.Lb (Is (k + Sf.N₀)).P
    have hLb' : (Is (k + Sf.N₀)).P.LT < Scales.Lb (Is (k + Sf.N₀)).P := hLb
    nlinarith [mul_nonneg hCd0 hg0.le, mul_nonneg hCd0 hLT0.le, mul_nonneg hsum hLbpos.le,
      mul_le_mul_of_nonneg_left hgs.le hCd0, mul_le_mul_of_nonneg_left hLb'.le hCd0]
  · obtain ⟨x', hx', -⟩ := dpe_escape (Sf.S k) hgs hLb hτ hr1 Cd hCd0 (hhit _) ⊤
      (fun F n γ T hT hγ hr ℓ' hℓ hle ↦ by rw [ENNReal.top_mul hℓ.ne']; exact le_top) x hx
    refine ⟨x', hx', (hB k x x').trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hkk : k ∈ Finset.range k₀ := Finset.mem_range.2 (not_le.1 hk)
    have h1 : |B k| / (Sf.datum hI k).Lb ≤ ∑ j ∈ Finset.range k₀, |B j| / (Sf.datum hI j).Lb :=
      Finset.single_le_sum (f := fun j ↦ |B j| / (Sf.datum hI j).Lb)
        (fun j _ ↦ div_nonneg (abs_nonneg _) (Assembly.G2Datum.Lb_pos _).le) hkk
    have h2 : |B k| ≤ (∑ j ∈ Finset.range k₀, |B j| / (Sf.datum hI j).Lb) * (Sf.datum hI k).Lb := by
      calc |B k| = |B k| / (Sf.datum hI k).Lb * (Sf.datum hI k).Lb := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hLbpos.le
    have h3 : 0 ≤ (5 * Cd + 2) * (Sf.datum hI k).Lb := by positivity
    nlinarith [le_abs_self (B k)]

end DiamCoreY

/-- Every point is a bulk point or joined to one (proved from `diam_core_Y`). -/
theorem diam_toBulk_Y (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k (x : (Sf.datum hI k).M),
      ∃ x' : (Sf.datum hI k).M, (Sf.datum hI k).LT / 4 ≤ (Sf.datum hI k).r x' ∧
        gDist (Sf.datum hI k) x x' ≤ ENNReal.ofReal (C * (Sf.datum hI k).Lb) := by
  obtain ⟨C, hC⟩ := diam_core_Y hI hF Sf Yc hY
  refine ⟨max C 0, le_max_right _ _, fun k x ↦ ?_⟩
  have hLb : 0 ≤ (Sf.datum hI k).Lb := (Assembly.G2Datum.Lb_pos _).le
  by_cases hx : (Sf.datum hI k).LT / 4 ≤ (Sf.datum hI k).r x
  · refine ⟨x, hx, ?_⟩
    simp [gDist, riemannianEDist_self]
  · obtain ⟨x', hx', hd⟩ := hC k x (le_of_not_ge hx)
    exact ⟨x', hx', hd.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hLb))⟩

/-- **`fam_diam'` with the uniformity hypothesis `hY` (from `diam_core_Y` and `diam_bulk_Y`).** This is the statement
`Top.target_of_inputs` can use: it has `Yc`, `hY` in scope (as `fam_L2Hyps2`). -/
theorem fam_diam_Y (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ C : ℝ, ∀ k (x y : (Sf.datum hI k).M),
      riemannianEDist 𝓘(ℝ, E7)
          (TauCeti.WithMetric.toWithMetric (Assembly.formMetric (Sf.datum hI k)) x)
          (TauCeti.WithMetric.toWithMetric (Assembly.formMetric (Sf.datum hI k)) y) ≤
        ENNReal.ofReal (C * (Sf.datum hI k).Lb) := by
  obtain ⟨Cb, hCb⟩ := diam_bulk_Y hI hF Sf Yc hY
  obtain ⟨Cc, hCc0, hCc⟩ := diam_toBulk_Y hI hF Sf Yc hY
  refine ⟨Cc + max Cb 0 + Cc, fun k x y ↦ ?_⟩
  have hLb : 0 ≤ (Sf.datum hI k).Lb := (Assembly.G2Datum.Lb_pos _).le
  obtain ⟨x', hx', hxx⟩ := hCc k x
  obtain ⟨y', hy', hyy⟩ := hCc k y
  have hb := (hCb k x' y' hx' hy').trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left Cb 0) hLb))
  have hyy' : gDist (Sf.datum hI k) y' y ≤ ENNReal.ofReal (Cc * (Sf.datum hI k).Lb) := by
    unfold gDist at hyy ⊢
    rwa [riemannianEDist_comm]
  have t1 := riemannianEDist_triangle (I := 𝓘(ℝ, E7))
    (x := TauCeti.WithMetric.toWithMetric (Assembly.formMetric (Sf.datum hI k)) x)
    (y := TauCeti.WithMetric.toWithMetric (Assembly.formMetric (Sf.datum hI k)) x')
    (z := TauCeti.WithMetric.toWithMetric (Assembly.formMetric (Sf.datum hI k)) y)
  have t2 := riemannianEDist_triangle (I := 𝓘(ℝ, E7))
    (x := TauCeti.WithMetric.toWithMetric (Assembly.formMetric (Sf.datum hI k)) x')
    (y := TauCeti.WithMetric.toWithMetric (Assembly.formMetric (Sf.datum hI k)) y')
    (z := TauCeti.WithMetric.toWithMetric (Assembly.formMetric (Sf.datum hI k)) y)
  have h0 : 0 ≤ max Cb 0 * (Sf.datum hI k).Lb := mul_nonneg (le_max_right _ _) hLb
  have h1 : 0 ≤ Cc * (Sf.datum hI k).Lb := mul_nonneg hCc0 hLb
  show gDist (Sf.datum hI k) x y ≤ _
  calc gDist (Sf.datum hI k) x y ≤ gDist (Sf.datum hI k) x x' + (gDist (Sf.datum hI k) x' y' + gDist (Sf.datum hI k) y' y) :=
        t1.trans (add_le_add le_rfl t2)
    _ ≤ ENNReal.ofReal (Cc * (Sf.datum hI k).Lb) + (ENNReal.ofReal (max Cb 0 * (Sf.datum hI k).Lb) + ENNReal.ofReal (Cc * (Sf.datum hI k).Lb)) :=
        add_le_add hxx (add_le_add hb hyy')
    _ = ENNReal.ofReal ((Cc + max Cb 0 + Cc) * (Sf.datum hI k).Lb) := by
        rw [← ENNReal.ofReal_add h0 h1, ← ENNReal.ofReal_add h1 (add_nonneg h0 h1)]
        congr 1
        ring

end Approx
end EinsteinSmallDiameter
