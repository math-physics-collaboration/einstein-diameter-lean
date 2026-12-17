import EinsteinSmallDiameter.Approx.ShellBoundsAux
import EinsteinSmallDiameter.Approx.BulkTorsionReduce
import EinsteinSmallDiameter.Approx.ShellSplitAux2
import EinsteinSmallDiameter.Approx.VerifyAux
import EinsteinSmallDiameter.Approx.AtlasParts

/-!
# Proof of `bt_band_diff` (the band difference of the bulk torsion)
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion

namespace ShellBoundsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Smoothness of the reading of the torsion of a smooth form on an open set where the chart is a
local diffeomorphism and the form is positive. -/
theorem sba_torsion_smoothOn {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N]
    (Φ : E7 → N) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) (τ : ℝ) (om : TauCeti.RoughForm 𝓘₇ N ℝ 3)
    (hom : TauCeti.IsSmoothForm 𝓘₇ ∞ om) {U : Set E7}
    (hinv : ∀ p ∈ U, (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible)
    (hpos : ∀ p ∈ U, IsPositive (atPoint (k := 3) om (Φ p))) :
    ContDiffOn ℝ ∞ (fun p => chartReading Φ (torsionOf τ om) p) U := by
  have hcd := sba_reading_cd Φ hΦ om hom
  have hposR : ∀ p ∈ U, IsPositive (chartReading Φ om p) := fun p hp =>
    apa_reading_pos Φ om p (hinv p hp) (hpos p hp)
  have e : ∀ p ∈ U, chartReading Φ (torsionOf τ om) p =
      extDeriv (chartReading Φ om) p - τ • Theta (chartReading Φ om p) := by
    intro p hp
    rw [sba_torsion_reading Φ hΦ τ om hom p]
    obtain ⟨B0, hB⟩ := hinv p hp
    let B : E7 ≃L[ℝ] E7 := B0
    have h1 : chartReading Φ om p = pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := 3) om (Φ p)) := by
      unfold chartReading pullAlt
      rw [← hB]; rfl
    have h2 : pullAlt (mfderiv 𝓘₇ 𝓘₇ Φ p) (Theta (atPoint (k := 3) om (Φ p))) =
        pullAlt (B : E7 →L[ℝ] E7) (Theta (atPoint (k := 3) om (Φ p))) := by
      rw [← hB]; rfl
    rw [h2, h1, Theta_pullAlt (hpos p hp) B]
  refine ContDiffOn.congr ?_ e
  exact (sba_extDeriv_cd hcd).contDiffOn.sub
    ((contDiffOn_Theta.comp hcd.contDiffOn hposR).const_smul τ)

/-- `|τ₀| r_c ≤ 1` along the family. -/
theorem sba_tau_rc {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (N : ℕ) :
    |Scales.τ₀ (Is N).P| * Scales.rc (Is N).P ≤ 1 := by
  obtain ⟨N₁, h⟩ := famV_rel hI
  obtain ⟨hn, hLT, hsq, -⟩ := h N
  have hK : (1 : ℝ) ≤ ((N + N₁ : ℕ) : ℝ) := by exact_mod_cast hn
  have h2 := (Is N).P.L2_pos
  have h3 : (Is N).P.L3 = (Is N).P.L2 := (hI.L2_eq_L3 N).symm
  have hT := (Is N).P.LT_pos
  have h3p : 0 < (Is N).P.L3 := by rw [h3]; exact h2
  have hpos : 0 < (Is N).P.LT / (2 * (Is N).P.L2 * (Is N).P.L3) := by positivity
  have hτ : |Scales.τ₀ (Is N).P| = (Is N).P.LT / ((Is N).P.L2 * (Is N).P.L3) := by
    unfold Scales.τ₀ Scales.mt
    rw [abs_of_neg (by linarith)]
    field_simp
  rw [hτ, h3]
  unfold Scales.rc
  have e : (Is N).P.LT / ((Is N).P.L2 * (Is N).P.L2) * ((Is N).P.LT / 8) =
      ((Is N).P.LT / (Is N).P.L2) ^ 2 / 8 := by field_simp
  rw [e, hsq]
  have : 3 / (5 * ((N + N₁ : ℕ) : ℝ)) ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- `g_s ≤ r_c` for large members. -/
theorem sba_gs_le_rc {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → (Is N).P.gs ≤ Scales.rc (Is N).P := by
  obtain ⟨N₁, h⟩ := bt_eps_formula hI
  refine ⟨4, fun N hN => ?_⟩
  obtain ⟨hn, hε⟩ := h N
  have hK : (4 : ℝ) ≤ ((N + N₁ : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg N₁ : (0 : ℝ) ≤ N₁)]
  have hpi := Real.pi_gt_three
  have hLT := (Is N).P.LT_pos
  have h1 : Scales.ε (Is N).P ≤ 1 / 8 := by
    rw [hε, div_le_iff₀ (by positivity)]; nlinarith
  unfold Scales.ε at h1
  unfold Scales.rc
  rw [div_le_iff₀ hLT] at h1
  linarith

/-- Dilating a chart by `c₀`: the reading of a positive 3-form at scale `s = ρ/2` in `Φ(c₀ ·)` is
`(2c₀)³` times the reading at scale `ρ` in `Φ` (composed with the dilation); the `C³` and metric bounds follow. -/
theorem sba_scale_add {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N]
    (Φ : E7 → N) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) (om : TauCeti.RoughForm 𝓘₇ N ℝ 3)
    {c₀ ρ A₀ : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1) (hρ : 0 < ρ)
    (hC3 : holderENormOn 3 0 (ball 0 c₀) (fun p ↦ ρ⁻¹ ^ 3 • chartReading Φ om p) ≤ ENNReal.ofReal A₀)
    (hmet : ∀ p ∈ ball (0 : E7) c₀, ∀ v : E7,
      A₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ρ⁻¹ ^ 3 • chartReading Φ om p) v‖ ^ 2)
    (hwpos : ∀ p ∈ ball (0 : E7) c₀, IsPositive (ρ⁻¹ ^ 3 • chartReading Φ om p)) :
    0 < A₀ ∧
    (∀ p, (ρ / 2)⁻¹ ^ 3 • chartReading (fun q => Φ (c₀ • q)) om p =
      (2 * c₀) ^ 3 • (ρ⁻¹ ^ 3 • chartReading Φ om (c₀ • p))) ∧
    holderENormOn 3 0 (ball 0 1) (fun p => (ρ / 2)⁻¹ ^ 3 • chartReading (fun q => Φ (c₀ • q)) om p) ≤
      ENNReal.ofReal (max ((2 * c₀) ^ 3 * A₀) (A₀ / (2 * c₀) ^ 2)) ∧
    ∀ p ∈ ball (0 : E7) 1, ∀ v : E7, (max ((2 * c₀) ^ 3 * A₀) (A₀ / (2 * c₀) ^ 2))⁻¹ * ‖v‖ ^ 2 ≤
      ‖frame ((ρ / 2)⁻¹ ^ 3 • chartReading (fun q => Φ (c₀ • q)) om p) v‖ ^ 2 := by
  have hA₀ : 0 < A₀ := by
    by_contra hneg
    rw [not_lt] at hneg
    have h0 := apa_enorm_le_holder 3 0 (s := Metric.ball (0 : E7) c₀)
      (fun p ↦ ρ⁻¹ ^ 3 • chartReading Φ om p) (x := 0) (Metric.mem_ball_self hc0)
    have h1 := h0.trans (hC3.trans (by rw [ENNReal.ofReal_of_nonpos hneg]))
    have h2 : ρ⁻¹ ^ 3 • chartReading Φ om 0 = 0 := enorm_eq_zero.1 (le_antisymm h1 zero_le)
    exact apa_pos_ne_zero (hwpos 0 (Metric.mem_ball_self hc0)) h2
  have hm : ∀ p ∈ Metric.ball (0 : E7) 1, c₀ • p ∈ Metric.ball (0 : E7) c₀ := by
    intro p hp
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg hc0.le]
    nlinarith
  have ht : 0 < 2 * c₀ := by positivity
  set t : ℝ := 2 * c₀ with htdef
  set s : ℝ := ρ / 2 with hsdef
  set A : ℝ := max (t ^ 3 * A₀) (A₀ / t ^ 2) with hAdef
  have hF4 : ∀ p, s⁻¹ ^ 3 • chartReading (fun q => Φ (c₀ • q)) om p =
      t ^ 3 • (ρ⁻¹ ^ 3 • chartReading Φ om (c₀ • p)) := by
    intro p
    rw [apa_reading_dil Φ hΦ _ c₀ p]
    simp only [smul_smul]
    congr 1
    simp only [hsdef, htdef]
    field_simp
  have hfun : (fun p => s⁻¹ ^ 3 • chartReading (fun q => Φ (c₀ • q)) om p) =
      t ^ 3 • (fun p => ρ⁻¹ ^ 3 • chartReading Φ om (c₀ • p)) := funext fun p => hF4 p
  refine ⟨hA₀, hF4, ?_, ?_⟩
  · rw [hfun]
    have h1 := holderENormOn_comp_smul 3 0 (lam := c₀) (c := 1) hc0
      (fun p => ρ⁻¹ ^ 3 • chartReading Φ om p)
    rw [mul_one] at h1
    have hmax : ENNReal.ofReal (max 1 (c₀ ^ (((3 : ℕ) : ℝ) + ((0 : ℝ≥0) : ℝ)))) = 1 := by
      rw [max_eq_left, ENNReal.ofReal_one]
      refine Real.rpow_le_one hc0.le hc1.le (by simp)
    calc _ ≤ ENNReal.ofReal (t ^ 3) * holderENormOn 3 0 (Metric.ball 0 1)
          (fun p => ρ⁻¹ ^ 3 • chartReading Φ om (c₀ • p)) := apa_holder_smul 3 0 _ _ (by positivity)
      _ ≤ ENNReal.ofReal (t ^ 3) * (1 * ENNReal.ofReal A₀) := by
          gcongr
          refine h1.trans ?_
          rw [hmax]
          gcongr
      _ = ENNReal.ofReal (t ^ 3 * A₀) := by
          rw [one_mul, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · intro p hp v
    rw [hF4 p]
    have hw := hwpos (c₀ • p) (hm p hp)
    rw [apa_frame_smul hw ht v, mul_pow]
    have hmt := hmet (c₀ • p) (hm p hp) v
    have hAinv : A⁻¹ ≤ t ^ 2 * A₀⁻¹ := by
      have h0 : 0 < A₀ / t ^ 2 := by positivity
      have := inv_anti₀ h0 (le_max_right (t ^ 3 * A₀) (A₀ / t ^ 2))
      calc A⁻¹ ≤ (A₀ / t ^ 2)⁻¹ := this
        _ = t ^ 2 * A₀⁻¹ := by rw [inv_div, div_eq_mul_inv]
    calc A⁻¹ * ‖v‖ ^ 2 ≤ t ^ 2 * A₀⁻¹ * ‖v‖ ^ 2 := by gcongr
      _ = t ^ 2 * (A₀⁻¹ * ‖v‖ ^ 2) := by ring
      _ ≤ _ := by gcongr

/-- Dilating the chart reading of `φ_app`: admissibility and the `C^{2,α}` bound at the scale `t = 2c₀`. -/
theorem sba_scale_form {c₀ C₀ : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1) (hC₀ : 0 < C₀) (sr : E7 → Alt 3)
    (hfb : holderENormOn 2 α₀ (ball 0 c₀) sr ≤ ENNReal.ofReal C₀)
    (hpos : ∀ p ∈ ball (0 : E7) c₀, IsPositive (sr p))
    (hm2 : ∀ p ∈ ball (0 : E7) c₀, ∀ v : E7, C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (sr p) v‖ ^ 2 ∧
      ‖frame (sr p) v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2) :
    (∀ p ∈ ball (0 : E7) 1, (2 * c₀) ^ 3 • sr (c₀ • p) ∈
      Existence.AtlasPartsAux5.apa5Adm (max (C₀ / (2 * c₀) ^ 2) ((2 * c₀) ^ 2 * C₀))) ∧
    holderENormOn 2 α₀ (ball 0 1) (fun p => (2 * c₀) ^ 3 • sr (c₀ • p)) ≤
      ENNReal.ofReal ((2 * c₀) ^ 3 * C₀) := by
  have hm : ∀ p ∈ Metric.ball (0 : E7) 1, c₀ • p ∈ Metric.ball (0 : E7) c₀ := by
    intro p hp
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg hc0.le]
    nlinarith
  have ht : 0 < 2 * c₀ := by positivity
  set t : ℝ := 2 * c₀ with htdef
  set Cb : ℝ := max (C₀ / t ^ 2) (t ^ 2 * C₀) with hCbdef
  have hCbpos : 0 < Cb := lt_max_of_lt_left (by positivity)
  refine ⟨fun p hp => ?_, ?_⟩
  · have hp' := hm p hp
    have hw := hpos _ hp'
    have hpos' : IsPositive (t ^ 3 • sr (c₀ • p)) := csAux_isPositive_smul hw ht.ne'
    have hm2' := hm2 _ hp'
    refine ⟨hpos', fun v => ?_⟩
    have hfr : ‖frame (t ^ 3 • sr (c₀ • p)) v‖ = t * ‖frame (sr (c₀ • p)) v‖ :=
      apa_frame_smul hw ht v
    rw [hfr, mul_pow]
    have h1 := (hm2' v).1
    have h2 := (hm2' v).2
    have hCb1 : C₀ / t ^ 2 ≤ Cb := le_max_left _ _
    have hCb2 : t ^ 2 * C₀ ≤ Cb := le_max_right _ _
    refine ⟨?_, ?_⟩
    · have hinvle : Cb⁻¹ ≤ t ^ 2 * C₀⁻¹ := by
        have h0 : 0 < C₀ / t ^ 2 := by positivity
        calc Cb⁻¹ ≤ (C₀ / t ^ 2)⁻¹ := inv_anti₀ h0 hCb1
          _ = t ^ 2 * C₀⁻¹ := by rw [inv_div, div_eq_mul_inv]
      calc Cb⁻¹ * ‖v‖ ^ 2 ≤ t ^ 2 * C₀⁻¹ * ‖v‖ ^ 2 := by gcongr
        _ = t ^ 2 * (C₀⁻¹ * ‖v‖ ^ 2) := by ring
        _ ≤ _ := by gcongr
    · calc t ^ 2 * ‖frame (sr (c₀ • p)) v‖ ^ 2 ≤ t ^ 2 * (C₀ * ‖v‖ ^ 2) := by gcongr
        _ = (t ^ 2 * C₀) * ‖v‖ ^ 2 := by ring
        _ ≤ Cb * ‖v‖ ^ 2 := by gcongr
  · have e : (fun p => t ^ 3 • sr (c₀ • p)) = t ^ 3 • (fun p => sr (c₀ • p)) := rfl
    rw [e]
    have h1 := holderENormOn_comp_smul 2 α₀ (lam := c₀) (c := 1) hc0 sr
    rw [mul_one] at h1
    have hmax : ENNReal.ofReal (max 1 (c₀ ^ (((2 : ℕ) : ℝ) + ((α₀ : ℝ≥0) : ℝ)))) = 1 := by
      rw [max_eq_left, ENNReal.ofReal_one]
      exact Real.rpow_le_one hc0.le hc1.le (by positivity)
    calc _ ≤ ENNReal.ofReal (t ^ 3) * holderENormOn 2 α₀ (Metric.ball 0 1) (fun p => sr (c₀ • p)) :=
          apa_holder_smul 2 α₀ _ _ (by positivity)
      _ ≤ ENNReal.ofReal (t ^ 3) * (1 * ENNReal.ofReal C₀) := by
          gcongr
          refine h1.trans ?_
          rw [hmax]
          gcongr
      _ = ENNReal.ofReal (t ^ 3 * C₀) := by
          rw [one_mul, ENNReal.ofReal_mul (by positivity)]

theorem sba_rho_def (D : G2Datum) (x : D.M) : D.ρ x = min (max (D.r x) D.gs) D.Lb := rfl

theorem sba_gs_eq {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) :
    (Sf.datum hI k).gs = (Is (k + Sf.N₀)).P.gs := rfl

theorem sba_LT_eq {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) :
    (Sf.datum hI k).LT = (Is (k + Sf.N₀)).P.LT := rfl

theorem sba_tau_eq {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) :
    (Sf.datum hI k).τ₀ = Scales.τ₀ (Is (k + Sf.N₀)).P := rfl

theorem sba_r_bulk {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ)
    (q : BulkCover (Is (k + Sf.N₀)).D) :
    (Sf.datum hI k).r (Sf.bulkMapD hI k q) = rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
      (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D q) :=
  bulkMap_radius (Is (k + Sf.N₀)) q

/-- The chart `Φ` of a bulk-type atlas chart is invertible on the chart ball. -/
theorem sba_inv {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (Sf : SolFamily Is)
    (G : HGeometry (Sf.datum hI) α₀) (k : ℕ) (x : (Sf.datum hI k).M)
    (Φ : E7 → BulkCover (Is (k + Sf.N₀)).D) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ)
    (hch : (G.atlas k).chart x = Sf.bulkMapD hI k ∘ Φ) :
    ∀ p ∈ Metric.ball (0 : E7) G.c₀, (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible := by
  have hf0 : ContMDiff 𝓘₇ 𝓘₇ ∞ (Sf.bulkMapD hI k) := bulkMap_smooth _
  have hld : IsLocalDiffeomorph 𝓘₇ 𝓘₇ ∞ (Sf.bulkMapD hI k) := bulkMap_localDiffeo _
  intro p hp
  have h1 := (G.atlas k).isInvertible x p hp
  have h2 := hld.isInvertible_mfderiv (by simp) (Φ p)
  have h3 : (mfderiv 𝓘₇ 𝓘₇ (Sf.bulkMapD hI k) (Φ p) : E7 →L[ℝ] E7).comp
      (mfderiv 𝓘₇ 𝓘₇ Φ p) = mfderiv 𝓘₇ 𝓘₇ ((G.atlas k).chart x) p := by
    rw [hch]
    exact (mfderiv_comp p ((hf0.mdifferentiable (by simp)) _) ((hΦ.mdifferentiable (by simp)) _)).symm
  exact apa_inv_of_comp h3 h2 h1

/-- Reading of `bulkMap^*φ_app` through `Φ` is the reading of `φ_app` through the atlas chart. -/
theorem sba_read_chart {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (Sf : SolFamily Is)
    (G : HGeometry (Sf.datum hI) α₀) (k : ℕ) (x : (Sf.datum hI k).M)
    (Φ : E7 → BulkCover (Is (k + Sf.N₀)).D) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ)
    (hch : (G.atlas k).chart x = Sf.bulkMapD hI k ∘ Φ) (p : E7) :
    chartReading Φ (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) (Sf.S k).φ) p =
      chartReading ((G.atlas k).chart x) (Sf.datum hI k).φ p := by
  rw [hch, apa_reading_comp (Sf.datum hI k).toSevenManifold (Sf.bulkMapD hI k) (bulkMap_smooth _) Φ hΦ _ _]
  rfl

/-- Radius facts for the chart ball: `r_c ≤ ρ(x)` and `ρ(x)/2 ≤ r_min` along `Φ`. -/
theorem sba_radius {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (Sf : SolFamily Is)
    (G : HGeometry (Sf.datum hI) α₀) (k : ℕ) (x : (Sf.datum hI k).M)
    (Φ : E7 → BulkCover (Is (k + Sf.N₀)).D)
    (hch : (G.atlas k).chart x = Sf.bulkMapD hI k ∘ Φ)
    (hr : ∀ p ∈ ball (0 : E7) G.c₀, Scales.rc (Is (k + Sf.N₀)).P ≤
      rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (Φ p)))
    (hgs : (Is (k + Sf.N₀)).P.gs ≤ Scales.rc (Is (k + Sf.N₀)).P) :
    Scales.rc (Is (k + Sf.N₀)).P ≤ (Sf.datum hI k).ρ x ∧
    ∀ q ∈ ball (0 : E7) G.c₀, (Sf.datum hI k).ρ x / 2 ≤
      rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (Φ q)) := by
  have hc0 : 0 < G.c₀ := G.c₀_pos
  have hx0 : x = Sf.bulkMapD hI k (Φ 0) := by
    have h1 := congrFun hch 0
    rw [(G.atlas k).chart_zero x] at h1
    exact h1
  have hr0 : Scales.rc (Is (k + Sf.N₀)).P ≤ (Sf.datum hI k).r x := by
    rw [hx0, sba_r_bulk]
    exact hr 0 (Metric.mem_ball_self hc0)
  have hLb : Scales.rc (Is (k + Sf.N₀)).P ≤ (Sf.datum hI k).Lb := by
    have h1 := (Sf.datum hI k).LT_lt
    rw [sba_LT_eq] at h1
    have h2 := (Is (k + Sf.N₀)).P.LT_pos
    unfold Scales.rc; linarith
  have hρ_ge : Scales.rc (Is (k + Sf.N₀)).P ≤ (Sf.datum hI k).ρ x := by
    rw [sba_rho_def]
    exact le_min (hr0.trans (le_max_left _ _)) hLb
  refine ⟨hρ_ge, fun q hq => ?_⟩
  have hcmp := ((G.atlas k).rho_compare x q hq).1
  have hch2 : (G.atlas k).chart x q = Sf.bulkMapD hI k (Φ q) := congrFun hch q
  rw [hch2] at hcmp
  have hrad := sba_r_bulk hI Sf k (Φ q)
  have hrr := hr q hq
  have hρle : (Sf.datum hI k).ρ (Sf.bulkMapD hI k (Φ q)) ≤
      rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (Φ q)) := by
    rw [sba_rho_def, hrad]
    refine (min_le_left _ _).trans (max_le le_rfl ?_)
    rw [sba_gs_eq]; linarith
  linarith

set_option maxHeartbeats 800000 in
/-- **`bt_band_diff`** (proof; `ShellBounds.bt_band_diff`). -/
theorem sba_band_diff {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (G : HGeometry (Sf.datum hI) α₀) (A₀ : ℝ) {Kt : ℝ → ℝ} (hT : ∀ k, TubeBounds (Sf.S k) Kt) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k : ℕ, k₀ ≤ k → ∀ (x : (Sf.datum hI k).M)
      (Φ : E7 → BulkCover (Is (k + Sf.N₀)).D), ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
      (G.atlas k).chart x = Sf.bulkMapD hI k ∘ Φ →
      (∀ p ∈ ball (0 : E7) G.c₀, Scales.rc (Is (k + Sf.N₀)).P ≤
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
          (bulkProj (Is (k + Sf.N₀)).D (Φ p))) →
      holderENormOn 3 0 (ball 0 G.c₀)
        (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) ≤
          ENNReal.ofReal A₀ →
      (∀ p ∈ ball (0 : E7) G.c₀, ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) v‖ ^ 2) →
      holderENormOn 1 α₀ (ball 0 G.c₀) (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 4 •
        chartReading Φ (torsionOf (Scales.τ₀ (Is (k + Sf.N₀)).P)
          (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is (k + Sf.N₀))) (Sf.S k).φ)) p) ≤
      holderENormOn 1 α₀ (ball 0 G.c₀) (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 4 •
        chartReading Φ (torsionOf (Scales.τ₀ (Is (k + Sf.N₀)).P) (phiAdd (Is (k + Sf.N₀)))) p) +
        torsionRHS (Sf.datum hI k) C := by
  have hc0 : 0 < G.c₀ := G.c₀_pos
  have hc1 : G.c₀ < 1 := G.c₀_lt_one
  have ht : 0 < 2 * G.c₀ := by positivity
  set t : ℝ := 2 * G.c₀ with htdef
  set A : ℝ := max (t ^ 3 * A₀) (A₀ / t ^ 2) with hAdef
  set M : ℝ := max 1 (G.c₀⁻¹ ^ ((1 : ℝ) + (α₀ : ℝ))) with hMdef
  set C₀' : ℝ := max G.C₀ 1 with hC₀'def
  set A' : ℝ := max A 1 with hA'def
  set Bb : ℝ := t ^ 3 * C₀' with hBbdef
  set Cb : ℝ := max (C₀' / t ^ 2) (t ^ 2 * C₀') with hCbdef
  set Cadm : ℝ := max Cb (max A' (A' ^ 4)) with hCadmdef
  set B : ℝ := max A' Bb with hBdef
  have hC₀'pos : 0 < C₀' := lt_max_of_lt_right one_pos
  have hA'pos : 0 < A' := lt_max_of_lt_right one_pos
  have hBbpos : 0 < Bb := by positivity
  have hCbpos : 0 < Cb := lt_max_of_lt_left (by positivity)
  have hBnn : 0 ≤ B := le_trans hA'pos.le (le_max_left _ _)
  obtain ⟨Cθ, hCθ, hθ⟩ := Existence.AtlasPartsAux5.apa5_theta_comp Cadm hBnn
  obtain ⟨δ₁, K₁, hδ₁, -, -, hK₁⟩ := bt_aStd_bound
  obtain ⟨Nc, hNc⟩ := bt_cvec_near hI hδ₁
  obtain ⟨Ng, hNg⟩ := sba_gs_le_rc hI
  obtain ⟨k₂, hk₂⟩ := bt_index_large (max Nc Ng) Sf.N₀
  set CU : ℝ := |Kt A| * (2 * (5 * 4) + Cθ * (2 * (5 * 3) + 3)) with hCU
  refine ⟨t⁻¹ ^ 4 * (max 1 (G.c₀⁻¹ ^ ((1 : ℝ) + (α₀ : ℝ))) * (2 * CU)) * |Sf.C|, k₂, ?_⟩
  intro k hk x Φ hΦ hch hr hC3 hmet
  have hNN := hk₂ k hk
  have hNc' : Nc ≤ ((k + Sf.N₀ : ℕ) : ℝ) := (le_max_left _ _).trans hNN
  have hNg' : Ng ≤ ((k + Sf.N₀ : ℕ) : ℝ) := (le_max_right _ _).trans hNN
  have hLTpos := (Is (k + Sf.N₀)).P.LT_pos
  have h64 : ∀ p ∈ Metric.ball (0 : E7) G.c₀, (Is (k + Sf.N₀)).P.LT / 64 ≤
      rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (Φ p)) := by
    intro p hp
    refine le_trans ?_ (hr p hp)
    unfold Scales.rc; linarith

  have hρpos : 0 < (Sf.datum hI k).ρ x := csAux_rho_pos _ x
  set ρ := (Sf.datum hI k).ρ x with hρdef
  have hf0 : ContMDiff 𝓘₇ 𝓘₇ ∞ (Sf.bulkMapD hI k) := bulkMap_smooth _
  have hld : IsLocalDiffeomorph 𝓘₇ 𝓘₇ ∞ (Sf.bulkMapD hI k) := bulkMap_localDiffeo _
  have hch' : (G.atlas k).chart x = Sf.bulkMapD hI k ∘ Φ := hch
  have hinv := sba_inv hI Sf G k x Φ hΦ hch
  have hφpos : ∀ p ∈ Metric.ball (0 : E7) G.c₀, IsPositive (atPoint (phiAdd (Is (k + Sf.N₀))) (Φ p)) := by
    intro p hp
    obtain ⟨hnear, hrpos⟩ := hNc (k + Sf.N₀) hNc' _ (h64 p hp)
    have hb1 : cvec (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D (Φ p)) ∈
        Metric.ball (1 : Fin 4 → ℝ) δ₁ := by
      rw [mem_ball_iff_norm]; exact hnear
    exact (bt_phiAdd_pos_norm (Is (k + Sf.N₀)) (Φ p) (hK₁ _ hb1).1).1
  have hwpos : ∀ p ∈ Metric.ball (0 : E7) G.c₀, IsPositive (ρ⁻¹ ^ 3 •
      chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) := by
    intro p hp
    exact csAux_isPositive_smul (apa_reading_pos Φ _ p (hinv p hp) (hφpos p hp)) (inv_ne_zero hρpos.ne')
  have hm : ∀ p ∈ Metric.ball (0 : E7) 1, G.c₀ • p ∈ Metric.ball (0 : E7) G.c₀ := by
    intro p hp
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg hc0.le]
    nlinarith
  set s : ℝ := ρ / 2 with hsdef
  have hs : 0 < s := by positivity
  set Φ' : E7 → BulkCover (Is (k + Sf.N₀)).D := fun p => Φ (G.c₀ • p) with hΦ'def
  have hΦ' : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ' :=
    hΦ.comp ((contDiff_id.const_smul G.c₀).contMDiff)
  have hL1 := sba_scale_add Φ hΦ (phiAdd (Is (k + Sf.N₀))) hc0 hc1 hρpos hC3 hmet hwpos
  have hA₀ : 0 < A₀ := hL1.1
  have hF4 : (fun p => s⁻¹ ^ 3 • chartReading Φ' (phiAdd (Is (k + Sf.N₀))) p) =
      t ^ 3 • (fun p => ρ⁻¹ ^ 3 •
        chartReading Φ (phiAdd (Is (k + Sf.N₀))) (G.c₀ • p)) := funext hL1.2.1
  have hH4 : holderENormOn 3 0 (Metric.ball 0 1)
      (fun p => s⁻¹ ^ 3 • chartReading Φ' (phiAdd (Is (k + Sf.N₀))) p) ≤ ENNReal.ofReal A := hL1.2.2.1
  have hmet' : ∀ p ∈ Metric.ball (0 : E7) 1, ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤
      ‖frame (s⁻¹ ^ 3 • chartReading Φ' (phiAdd (Is (k + Sf.N₀))) p) v‖ ^ 2 := hL1.2.2.2

  set ωF := TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) (Sf.S k).φ with hωF
  have hωsm : TauCeti.IsSmoothForm 𝓘₇ ∞ ωF := (Sf.datum hI k).smooth.mpullback hf0
  have hA_pos : 0 < A := lt_max_of_lt_right (by positivity)
  have hωpos : ∀ q, IsPositive (atPoint (k := 3) ωF q) := fun q => sba_P_pos (Is (k + Sf.N₀)) (Sf.S k) q
  have hinv' : ∀ p ∈ Metric.ball (0 : E7) 1, (mfderiv 𝓘₇ 𝓘₇ Φ' p).IsInvertible := fun p hp =>
    AtlasPartsAux6.apa6_inv_dil Φ hΦ hc0.ne' p (hinv _ (hm p hp))
  set a : E7 → Alt 3 := fun p => s⁻¹ ^ 3 • chartReading Φ'
    (phiAdd (Is (k + Sf.N₀))) p with ha_def
  set b : E7 → Alt 3 := fun p => s⁻¹ ^ 3 • chartReading Φ' ωF p with hb_def
  set sr : E7 → Alt 3 := fun p => ρ⁻¹ ^ 3 • chartReading ((G.atlas k).chart x) (Sf.datum hI k).φ p with hsr
  have hsr_pos : ∀ p ∈ Metric.ball (0 : E7) G.c₀, IsPositive (sr p) := by
    intro p hp
    exact csAux_isPositive_smul (apa_reading_pos _ _ p ((G.atlas k).isInvertible x p hp)
      ((Sf.datum hI k).positive _)) (inv_ne_zero hρpos.ne')
  have hb_eq : ∀ p, b p = t ^ 3 • sr (G.c₀ • p) := by
    intro p
    show s⁻¹ ^ 3 • chartReading (fun p => Φ (G.c₀ • p)) ωF p = _
    rw [apa_reading_dil Φ hΦ _ G.c₀ p]
    have e : chartReading Φ ωF (G.c₀ • p) =
        chartReading ((G.atlas k).chart x) (Sf.datum hI k).φ (G.c₀ • p) :=
      sba_read_chart hI Sf G k x Φ hΦ hch _
    rw [e]
    simp only [hsr, smul_smul]
    congr 1
    simp only [hsdef, htdef]
    field_simp
  have hC₀ : 0 < G.C₀ := by
    have h := ((G.atlas k).metric_equiv x 0 (Metric.mem_ball_self hc0) (E7.e 0)).2
    have hv : E7.e 0 ≠ 0 := fun h0 => by
      have := congrArg (E7.coord 0) h0; simp at this
    have hfv : frame (sr 0) (E7.e 0) ≠ 0 := fun h0 => hv ((frame (sr 0)).injective (by simpa using h0))
    have hn1 : 0 < ‖frame (sr 0) (E7.e 0)‖ ^ 2 := by positivity
    have hn2 : 0 < ‖E7.e 0‖ ^ 2 := by
      have : 0 < ‖E7.e 0‖ := norm_pos_iff.2 hv
      positivity
    by_contra hneg
    rw [not_lt] at hneg
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hneg (neg_nonpos.2 hn2.le)]
  have hC₀le : G.C₀ ≤ C₀' := le_max_left _ _
  have ha_adm : ∀ p ∈ Metric.ball (0 : E7) 1, a p ∈ Existence.AtlasPartsAux5.apa5Adm Cadm := by
    intro p hp
    have ea : a p = t ^ 3 • (ρ⁻¹ ^ 3 • chartReading Φ
        (phiAdd (Is (k + Sf.N₀))) (G.c₀ • p)) := by
      have := congrFun hF4 p
      simpa using this
    have hpos : IsPositive (a p) := by
      have hform := congrFun hF4 p
      simp only [Pi.smul_apply] at hform
      rw [hform]
      exact csAux_isPositive_smul (hwpos (G.c₀ • p) (hm p hp)) ht.ne'
    have hn : ‖a p‖ ≤ A := by
      have h1 := (apa_enorm_le_holder 3 0 a hp).trans hH4
      rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff hA_pos.le] at h1
      exact h1
    have hlow : ∀ v : E7, A'⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (a p) v‖ ^ 2 := fun v =>
      le_trans (by gcongr; exact le_max_left _ _) (hmet' p hp v)
    exact Existence.AtlasPartsAux5.apa5_adm_mono (lt_max_of_lt_left hA'pos) (le_max_right _ _)
      (Existence.AtlasPartsAux5.apa5_adm_of_lower hpos hA'pos (hn.trans (le_max_left _ _)) hlow)
  have hsr_hm2 : ∀ p ∈ Metric.ball (0 : E7) G.c₀, ∀ v : E7, C₀'⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (sr p) v‖ ^ 2 ∧
      ‖frame (sr p) v‖ ^ 2 ≤ C₀' * ‖v‖ ^ 2 := fun p hp v => by
    have h := (G.atlas k).metric_equiv x p hp v
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hC₀ hC₀le) (sq_nonneg _)) h.1,
      h.2.trans (mul_le_mul_of_nonneg_right hC₀le (sq_nonneg _))⟩
  have hfb' : holderENormOn 2 α₀ (Metric.ball 0 G.c₀) sr ≤ ENNReal.ofReal C₀' :=
    ((G.atlas k).form_bound x).trans (ENNReal.ofReal_le_ofReal hC₀le)
  have hL2 := sba_scale_form hc0 hc1 hC₀'pos sr hfb' hsr_pos hsr_hm2
  have hb_adm : ∀ p ∈ Metric.ball (0 : E7) 1, b p ∈ Existence.AtlasPartsAux5.apa5Adm Cadm := by
    intro p hp
    rw [hb_eq]
    exact Existence.AtlasPartsAux5.apa5_adm_mono hCbpos (le_max_left _ _ : Cb ≤ Cadm) (hL2.1 p hp)
  have hAB : A ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  have hBbB : Bb ≤ B := le_max_right _ _
  have hBa : ∀ y ∈ Metric.ball (0 : E7) 1, ‖iteratedFDeriv ℝ 1 a y‖ₑ ≤ ENNReal.ofReal B ∧
      ‖iteratedFDeriv ℝ 2 a y‖ₑ ≤ ENNReal.ofReal B := fun y hy =>
    ⟨(Existence.AtlasPartsAux4.apa4_it_le 3 0 a (j := 1) (by norm_num) hy).trans
        (hH4.trans (ENNReal.ofReal_le_ofReal hAB)),
     (Existence.AtlasPartsAux4.apa4_it_le 3 0 a (j := 2) (by norm_num) hy).trans
        (hH4.trans (ENNReal.ofReal_le_ofReal hAB))⟩
  have hHb : holderENormOn 2 α₀ (Metric.ball 0 1) b ≤ ENNReal.ofReal Bb := by
    have e : b = fun p => t ^ 3 • sr (G.c₀ • p) := funext hb_eq
    rw [e]
    exact hL2.2
  have hBb : ∀ y ∈ Metric.ball (0 : E7) 1, ‖iteratedFDeriv ℝ 1 b y‖ₑ ≤ ENNReal.ofReal B ∧
      ‖iteratedFDeriv ℝ 2 b y‖ₑ ≤ ENNReal.ofReal B := fun y hy =>
    ⟨(Existence.AtlasPartsAux4.apa4_it_le 2 α₀ b (j := 1) (by norm_num) hy).trans
        (hHb.trans (ENNReal.ofReal_le_ofReal hBbB)),
     (Existence.AtlasPartsAux4.apa4_it_le 2 α₀ b (j := 2) (by norm_num) hy).trans
        (hHb.trans (ENNReal.ofReal_le_ofReal hBbB))⟩
  -- the centre and the scale
  have hgs_rc : (Is (k + Sf.N₀)).P.gs ≤ Scales.rc (Is (k + Sf.N₀)).P := hNg (k + Sf.N₀) hNg'
  obtain ⟨hρ_ge, hρ_le⟩ := sba_radius hI Sf G k x Φ hch hr hgs_rc
  have hsrc : Scales.rc (Is (k + Sf.N₀)).P ≤ 2 * s := by
    simp only [hsdef]; linarith
  have hs_le : ∀ p ∈ Metric.ball (0 : E7) 1,
      s ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (Φ' p)) := fun p hp => hρ_le _ (hm p hp)
  have hR : ∀ p ∈ Metric.ball (0 : E7) 1,
      Scales.rc (Is (k + Sf.N₀)).P ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (Φ' p)) ∧
      s ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (Φ' p)) := fun p hp => ⟨hr _ (hm p hp), hs_le p hp⟩
  have hpos' : ∀ p ∈ Metric.ball (0 : E7) 1,
      IsPositive (s⁻¹ ^ 3 • chartReading Φ' (phiAdd (Is (k + Sf.N₀))) p) := by
    intro p hp
    have hform := congrFun hF4 p
    simp only [Pi.smul_apply] at hform
    have hh := csAux_isPositive_smul (hwpos (G.c₀ • p) (hm p hp)) ht.ne'
    rw [← hform] at hh
    exact hh
  have hφpos' : ∀ p ∈ Metric.ball (0 : E7) 1, IsPositive (atPoint (phiAdd (Is (k + Sf.N₀))) (Φ' p)) :=
    fun p hp => hφpos _ (hm p hp)
  have hunit := sba_unit (Is (k + Sf.N₀)) (Sf.S k) (phiAdd_smooth hI (k + Sf.N₀)) (hT k) Φ' hΦ' hs hR hH4 hmet'
    hpos' hφpos' hinv' hθ hCθ.le ha_adm hBa hb_adm hBb (c2 := 3) (c3 := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hsrc (sba_tau_rc hI (k + Sf.N₀))
  obtain ⟨δ', hδcd, hδid, hδb⟩ := hunit
  -- smoothness of the two torsion readings
  set τ := Scales.τ₀ (Is (k + Sf.N₀)).P with hτdef
  have hRa := sba_torsion_smoothOn Φ hΦ τ (phiAdd (Is (k + Sf.N₀))) (phiAdd_smooth hI (k + Sf.N₀))
    (U := Metric.ball (0 : E7) G.c₀) hinv hφpos
  have hRp := sba_torsion_smoothOn Φ hΦ τ ωF hωsm
    (U := Metric.ball (0 : E7) G.c₀) hinv (fun p _ => hωpos (Φ p))
  set Fa : E7 → Alt 4 := fun p => ρ⁻¹ ^ 4 • chartReading Φ (torsionOf τ (phiAdd (Is (k + Sf.N₀)))) p with hFa
  set Fp : E7 → Alt 4 := fun p => ρ⁻¹ ^ 4 • chartReading Φ (torsionOf τ ωF) p with hFp
  have h1le : ((1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by simp
  have hFa1 : ContDiffOn ℝ (1 : ℕ) Fa (Metric.ball 0 G.c₀) := (hRa.of_le h1le).const_smul _
  have hFp1 : ContDiffOn ℝ (1 : ℕ) Fp (Metric.ball 0 G.c₀) := (hRp.of_le h1le).const_smul _
  have hD1 : ContDiffOn ℝ (1 : ℕ) (fun p => Fp p - Fa p) (Metric.ball 0 G.c₀) := hFp1.sub hFa1
  have htri := sba_holder_triangle α₀ (isOpen_ball (x := (0 : E7)) (ε := G.c₀)) (f₁ := Fp) (f₂ := Fa)
    (D := fun p => Fp p - Fa p) hFp1 hD1 (fun p _ => by simp)
  -- the difference in terms of the unit-ball difference
  have hdil : ∀ p ∈ Metric.ball (0 : E7) G.c₀, Fp p - Fa p = t⁻¹ ^ 4 • δ' (G.c₀⁻¹ • p) := by
    intro p hp
    have hq : G.c₀⁻¹ • p ∈ Metric.ball (0 : E7) 1 := by
      rw [mem_ball_zero_iff] at hp ⊢
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hc0.le]
      rw [inv_mul_lt_iff₀ hc0]; linarith
    have h1 := hδid _ hq
    have h2 : ∀ u : TauCeti.RoughForm 𝓘₇ (BulkCover (Is (k + Sf.N₀)).D) ℝ 4,
        chartReading Φ' u (G.c₀⁻¹ • p) = G.c₀ ^ 4 • chartReading Φ u p := by
      intro u
      have := apa_reading_dil Φ hΦ u G.c₀ (G.c₀⁻¹ • p)
      rwa [smul_inv_smul₀ hc0.ne'] at this
    have h2a := h2 (torsionOf τ ωF)
    have h2b := h2 (torsionOf τ (phiAdd (Is (k + Sf.N₀))))
    have h1' : s⁻¹ ^ 4 • (G.c₀ ^ 4 • chartReading Φ (torsionOf τ ωF) p -
        G.c₀ ^ 4 • chartReading Φ (torsionOf τ (phiAdd (Is (k + Sf.N₀)))) p) = δ' (G.c₀⁻¹ • p) := by
      rw [← h2a, ← h2b]; exact h1
    rw [← h1']
    simp only [hFp, hFa, smul_sub, smul_smul]
    have hcoef : ρ⁻¹ ^ 4 = t⁻¹ ^ 4 * (s⁻¹ ^ 4 * G.c₀ ^ 4) := by
      simp only [hsdef, htdef]
      field_simp
    rw [hcoef]
  have hbound : holderENormOn 1 α₀ (Metric.ball 0 G.c₀) (fun p => Fp p - Fa p) ≤
      ENNReal.ofReal (t⁻¹ ^ 4 * (max 1 (G.c₀⁻¹ ^ ((1 : ℝ) + (α₀ : ℝ))) *
        (2 * (|Kt A| * (2 * (5 * 4) + Cθ * (2 * (5 * 3) + 3)) * |τ| * |(Sf.S k).err|)))) := by
    rw [apa_holder_congr 1 α₀ (isOpen_ball (x := (0 : E7)) (ε := G.c₀)) hdil]
    exact sba_dil hc0 ht hδcd hδb
  refine htri.trans ?_
  refine add_le_add (le_refl _) (hbound.trans ?_)
  -- the arithmetic
  have hεlog : 0 ≤ Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) := by
    have hg0 : 0 < (Is (k + Sf.N₀)).P.gs := (Sf.datum hI k).gs_pos
    have hglt : (Is (k + Sf.N₀)).P.gs < (Is (k + Sf.N₀)).P.LT := (Sf.datum hI k).gs_lt
    have hε0 : 0 < Scales.ε (Is (k + Sf.N₀)).P := div_pos hg0 hLTpos
    refine mul_nonneg hε0.le (Real.log_nonneg ?_)
    unfold Scales.ε
    rw [one_div_div, le_div_iff₀ hg0]; linarith
  have hd : (Sf.datum hI k).gs = (Is (k + Sf.N₀)).P.gs ∧ (Sf.datum hI k).LT = (Is (k + Sf.N₀)).P.LT ∧
      (Sf.datum hI k).τ₀ = Scales.τ₀ (Is (k + Sf.N₀)).P :=
    ⟨sba_gs_eq hI Sf k, sba_LT_eq hI Sf k, sba_tau_eq hI Sf k⟩
  have herr : |(Sf.S k).err| = |Sf.C| * (Scales.ε (Is (k + Sf.N₀)).P *
      Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P)) := by
    rw [Sf.err_eq k, mul_assoc, abs_mul, abs_of_nonneg hεlog]
  unfold torsionRHS
  rw [hd.1, hd.2.1, hd.2.2]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have he : (Is (k + Sf.N₀)).P.gs / (Is (k + Sf.N₀)).P.LT * Real.log ((Is (k + Sf.N₀)).P.LT / (Is (k + Sf.N₀)).P.gs) =
      Scales.ε (Is (k + Sf.N₀)).P * Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) := by
    unfold Scales.ε; rw [one_div_div]
  rw [herr, mul_assoc _ ((Is (k + Sf.N₀)).P.gs / (Is (k + Sf.N₀)).P.LT), he]
  ring

end ShellBoundsAux
end Approx
end EinsteinSmallDiameter
