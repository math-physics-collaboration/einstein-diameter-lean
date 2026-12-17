import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTubeAux3
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTubeAux4
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsion
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLoc
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCut
import EinsteinSmallDiameter.Approx.ShellSplitAux
import EinsteinSmallDiameter.Approx.AtlasCptAux25
import EinsteinSmallDiameter.Approx.ShellReduce
import EinsteinSmallDiameter.Approx.ShellReduceAux2
import EinsteinSmallDiameter.Approx.ShellReduceAux7
import EinsteinSmallDiameter.Approx.ShellReduceAux5
import EinsteinSmallDiameter.Existence.BlowupReadingsAuxC6
import EinsteinSmallDiameter.Approx.Maps
import EinsteinSmallDiameter.Approx.ShellSplit
import EinsteinSmallDiameter.Approx.VerifyAux
import EinsteinSmallDiameter.Approx.ReducedFarStd
import EinsteinSmallDiameter.Approx.BulkTorsionAssembly

/-!
# Aux5 of `ShellBoundsLeavesTube`: lemmas of the near and far cases of `sblu_tube_pointRef'`

* `sbluC_reading_eq`: readings of pull-backs through two charts with `f ∘ Ψ = f' ∘ Ψ'` agree;
* `sbluC_cut_reading`, `sbluC_om_part`: the reading of `(1 − χ)g` (resp. of `bulkMap^*G`) with Leibniz in the jets of `χ`;
* `sbluC_phi_part`, `sbluC_near_phi`: the `φ_add`-reading in the lifted chart is a scaled small perturbation of an admissible form
  (`AtlasCpt25.adm_thicken` gives positivity and the metric bound, no pointwise closeness is needed);
* `sbluC_far`: the far case (`τ = id`, the datum vanishes);
* `sbluC_E_small`, `sbluC_E_smooth`, `sbluC_tau_rc_le`: copies of helpers of `ShellBoundsLeavesTorsion`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models BulkTorsion ShellReduceAux ShellReduceAux7 ShellReduceAux5

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-! ### Readings through pull-backs -/

theorem sbluC_pull_local {X Y : Type} [TopologicalSpace X] [ChartedSpace E7 X] [TopologicalSpace Y]
    [ChartedSpace E7 Y] {k : ℕ} (f : X → Y) (u : TauCeti.RoughForm 𝓘₇ Y ℝ k) (Ψ : E7 → X) (y : E7)
    (hΨ : MDifferentiableAt 𝓘₇ 𝓘₇ Ψ y) (hf : MDifferentiableAt 𝓘₇ 𝓘₇ f (Ψ y)) :
    chartReading Ψ (TauCeti.mpullback 𝓘₇ 𝓘₇ f u) y = chartReading (f ∘ Ψ) u y := by
  unfold chartReading
  rw [mfderiv_comp y hf hΨ]
  ext v
  rfl

/-- Two charts with `f ∘ Ψ = f' ∘ Ψ'` on the ball have the same readings of the pull-backs of one form. -/
theorem sbluC_reading_eq {X Z Y : Type} [TopologicalSpace X] [ChartedSpace E7 X] [IsManifold 𝓘₇ ∞ X]
    [TopologicalSpace Z] [ChartedSpace E7 Z] [IsManifold 𝓘₇ ∞ Z]
    [TopologicalSpace Y] [ChartedSpace E7 Y] [IsManifold 𝓘₇ ∞ Y] {k : ℕ}
    (f : X → Y) (f' : Z → Y) (hf : ContMDiff 𝓘₇ 𝓘₇ ∞ f) (hf' : ContMDiff 𝓘₇ 𝓘₇ ∞ f')
    (Ψ : E7 → X) (Ψ' : E7 → Z) (hΨ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Ψ (ball 0 1)) (hΨ' : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Ψ' (ball 0 1))
    (hcomm : ∀ v ∈ ball (0 : E7) 1, f (Ψ v) = f' (Ψ' v)) (u : TauCeti.RoughForm 𝓘₇ Y ℝ k)
    (y : E7) (hy : y ∈ ball (0 : E7) 1) :
    chartReading Ψ (TauCeti.mpullback 𝓘₇ 𝓘₇ f u) y = chartReading Ψ' (TauCeti.mpullback 𝓘₇ 𝓘₇ f' u) y := by
  have hyo : ball (0 : E7) 1 ∈ nhds y := isOpen_ball.mem_nhds hy
  rw [sbluC_pull_local f u Ψ y ((hΨ.contMDiffAt hyo).mdifferentiableAt (by simp))
      ((hf.mdifferentiable (by simp)) _),
    sbluC_pull_local f' u Ψ' y ((hΨ'.contMDiffAt hyo).mdifferentiableAt (by simp))
      ((hf'.mdifferentiable (by simp)) _)]
  have hev : (f ∘ Ψ) =ᶠ[nhds y] (f' ∘ Ψ') := by
    filter_upwards [hyo] with z hz
    exact hcomm z hz
  unfold chartReading
  rw [hev.self_of_nhds, hev.mfderiv_eq]
  rfl

/-! ### The cut-off product in a chart -/

/-- Jet bound of `χ ∘ Ψ` from the pointwise bounds of `sblc_chi_chart`. -/
theorem sbluC_chi_JB {X : Type} [TopologicalSpace X] [ChartedSpace E7 X] [IsManifold 𝓘₇ ∞ X]
    (χ : X → ℝ) (hχs : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ χ) (Ψ : E7 → X) (hΨ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Ψ (ball 0 1))
    {B : ℝ} (h0 : ∀ p ∈ ball (0 : E7) 1, ‖χ (Ψ p)‖ ≤ 1)
    (h1 : ∀ p ∈ ball (0 : E7) 1, ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ‖iteratedFDeriv ℝ m (fun v ↦ χ (Ψ v)) p‖ ≤ B) :
    JB 3 (ball (0 : E7) 1) (fun v ↦ χ (Ψ v)) (max 1 B) := by
  refine ⟨?_, fun i hi x hx ↦ ?_⟩
  · exact (contMDiffOn_iff_contDiffOn.1 (hχs.comp_contMDiffOn hΨ)).of_le (by simp)
  · rcases i with _ | i
    · simpa using (h0 x hx).trans (le_max_left _ _)
    · exact (h1 x hx (i + 1) (by omega) (by omega)).trans (le_max_right _ _)

/-- `(1 − χ)·g` in a chart: Leibniz with the jets of the cut-off. -/
theorem sbluC_cut_reading {X : Type} [TopologicalSpace X] [ChartedSpace E7 X] [IsManifold 𝓘₇ ∞ X] {k : ℕ}
    (g : TauCeti.RoughForm 𝓘₇ X ℝ k) (hgs : TauCeti.IsSmoothForm 𝓘₇ ∞ g) (χ : X → ℝ)
    (Ψ : E7 → X) (hΨ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Ψ (ball 0 1)) (t cχ b0 : ℝ) (hc : 0 ≤ cχ) (hb0 : 0 ≤ b0)
    (hχ : JB 3 (ball (0 : E7) 1) (fun v ↦ χ (Ψ v)) cχ)
    (hh : holderENormOn 3 0 (ball 0 1) (fun p ↦ t⁻¹ ^ k • chartReading Ψ g p) ≤ ENNReal.ofReal b0) :
    ContDiffOn ℝ 3 (fun y ↦ t⁻¹ ^ k • chartReading Ψ (fun q ↦ (1 - χ q) • g q) y) (ball 0 1) ∧
    holderENormOn 3 0 (ball 0 1) (fun y ↦ t⁻¹ ^ k • chartReading Ψ (fun q ↦ (1 - χ q) • g q) y) ≤
      ENNReal.ofReal ((3 + 3) * (2 ^ 3 * (1 + cχ) * b0)) := by
  have hJ : JB 3 (ball (0 : E7) 1) (fun v ↦ 1 - χ (Ψ v)) (‖(1 : ℝ)‖ + cχ) :=
    (JB.const (n := 3) (ball (0 : E7) 1) (1 : ℝ)).sub isOpen_ball hχ
  rw [norm_one] at hJ
  have hcd : ContDiffOn ℝ 3 (fun y ↦ t⁻¹ ^ k • chartReading Ψ g y) (ball 0 1) :=
    ((sbluB_reading_contDiffOn g hgs Ψ hΨ).of_le (by simp)).const_smul _
  have e1 : ∀ y, t⁻¹ ^ k • chartReading Ψ (fun q ↦ (1 - χ q) • g q) y =
      (1 - χ (Ψ y)) • (t⁻¹ ^ k • chartReading Ψ g y) := by
    intro y
    have key : chartReading Ψ (fun q ↦ (1 - χ q) • g q) y = (1 - χ (Ψ y)) • chartReading Ψ g y := by
      unfold chartReading
      ext v
      rfl
    rw [key, smul_comm]
  simp_rw [e1]
  exact ⟨hJ.1.smul hcd, sbluC_holder_mul (by linarith) hb0 hJ.1 hJ.2 hcd hh⟩

/-- The `om` part of the reference reading: the reading of `bulkMap^*G` in the lifted chart `ΨB` at scale `s`, from the
reading of the core datum `(1 − χ)g` in `Ψc` at scale `t = 7s/8`. -/
theorem sbluC_om_part {I : ConstructionInput} {k : ℕ} (F : Fam)
    (g : TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ k) (hgs : TauCeti.IsSmoothForm 𝓘₇ ∞ g)
    (χ : CoreCover I.P I.AH → ℝ)
    (GM : TauCeti.RoughForm 𝓘₇ I.sevenManifold.M ℝ k)
    (hcore : ∀ q, atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) GM) q = (1 - χ q) • atPoint g q)
    (Ψc : E7 → CoreCover I.P I.AH) (ΨB : E7 → BulkCover I.D) (s cχ b0 : ℝ) (hs : 0 < s) (hc : 0 ≤ cχ) (hb0 : 0 ≤ b0)
    (hΨc : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Ψc (ball 0 1)) (hΨB : ContMDiffOn 𝓘₇ 𝓘₇ ∞ ΨB (ball 0 1))
    (hcomm : ∀ v ∈ ball (0 : E7) 1, bulkMap I (ΨB v) = coreMap I F (Ψc v))
    (hχ : JB 3 (ball (0 : E7) 1) (fun v ↦ χ (Ψc v)) cχ)
    (hh : holderENormOn 3 0 (ball 0 1) (fun p ↦ (7 * s / 8)⁻¹ ^ k • chartReading Ψc g p) ≤ ENNReal.ofReal b0) :
    ContDiffOn ℝ 3 (fun y ↦ s⁻¹ ^ k • chartReading ΨB
      (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) GM) y) (ball 0 1) ∧
    holderENormOn 3 0 (ball 0 1) (fun y ↦ s⁻¹ ^ k • chartReading ΨB
      (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) GM) y) ≤
      ENNReal.ofReal ((3 + 3) * (|((7 : ℝ) / 8) ^ k| * ((3 + 3) * (2 ^ 3 * (1 + cχ) * b0)))) := by
  obtain ⟨h1, h2⟩ := sbluC_cut_reading g hgs χ Ψc hΨc (7 * s / 8) cχ b0 hc hb0 hχ hh
  have e : ∀ y ∈ ball (0 : E7) 1, s⁻¹ ^ k • chartReading ΨB (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) GM) y =
      ((7 : ℝ) / 8) ^ k • ((7 * s / 8)⁻¹ ^ k • chartReading Ψc (fun q ↦ (1 - χ q) • g q) y) := by
    intro y hy
    rw [sbluC_reading_eq (bulkMap I) (coreMap I F) (bulkMap_smooth I) (coreMap_smooth I F) ΨB Ψc hΨB hΨc
      hcomm GM y hy]
    have : chartReading Ψc (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) GM) y =
        chartReading Ψc (fun q ↦ (1 - χ q) • g q) y := by
      unfold chartReading
      congr 1
      exact hcore (Ψc y)
    rw [this, smul_smul, ← mul_pow]
    congr 1
    field_simp
  refine ⟨((h1.const_smul (((7 : ℝ) / 8) ^ k))).congr fun y hy ↦ e y hy, ?_⟩
  rw [holderENormOn_congr_open 3 0 isOpen_ball e]
  exact sbluC_holder_smul (by positivity) h1 h2 _

/-! ### The `φ_add` part of the reference reading: perturbation of an admissible form -/

open Existence.AtlasPartsAux5 in
theorem sbluC_phi_part {w η : E7 → Alt 3} {Aref b ε' C' : ℝ}
    (hw : ContDiffOn ℝ 3 w (ball 0 1)) (hη : ContDiffOn ℝ 3 η (ball 0 1))
    (hwA : holderENormOn 3 0 (ball 0 1) w ≤ ENNReal.ofReal Aref)
    (hwP : ∀ y ∈ ball (0 : E7) 1, IsPositive (w y) ∧ ∀ v : E7, Aref⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (w y) v‖ ^ 2)
    (hb0 : 0 ≤ b) (hηb : holderENormOn 3 0 (ball 0 1) η ≤ ENNReal.ofReal b) (hbε : b ≤ ε')
    (hth : ∀ w ∈ apa5Adm (max Aref (Aref ^ 4)), ∀ η' : Alt 3, ‖η'‖ ≤ ε' → w + η' ∈ apa5Adm C')
    (hC' : 0 < C') :
    ContDiffOn ℝ 3 (fun y ↦ ((7 : ℝ) / 8) ^ 3 • (w y + η y)) (ball 0 1) ∧
    holderENormOn 3 0 (ball 0 1) (fun y ↦ ((7 : ℝ) / 8) ^ 3 • (w y + η y)) ≤
      ENNReal.ofReal ((3 + 3) * (|((7 : ℝ) / 8) ^ 3| * ((3 + 3) * (max Aref 0 + b)))) ∧
    ∀ y ∈ ball (0 : E7) 1, IsPositive (((7 : ℝ) / 8) ^ 3 • (w y + η y)) ∧
      ∀ v : E7, (2 * C')⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (((7 : ℝ) / 8) ^ 3 • (w y + η y)) v‖ ^ 2 := by
  have ha0 : 0 ≤ max Aref 0 := le_max_right _ _
  have hwA' : holderENormOn 3 0 (ball 0 1) w ≤ ENNReal.ofReal (max Aref 0) :=
    hwA.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hsum := sbluC_holder_add ha0 hb0 hw hη hwA' hηb
  refine ⟨(hw.add hη).const_smul _, ?_, ?_⟩
  · exact sbluC_holder_smul (by positivity) (hw.add hη) hsum _
  · intro y hy
    have hJw := jb_of_holder_gen ha0 hw hwA'
    have hJη := jb_of_holder_gen hb0 hη hηb
    have hwn : ‖w y‖ ≤ max Aref 0 := hJw.norm0 hy
    have hηn : ‖η y‖ ≤ b := hJη.norm0 hy
    obtain ⟨hpos, hlow⟩ := hwP y hy
    have hne : 0 < ‖w y‖ := norm_pos_iff.mpr (apa_pos_ne_zero hpos)
    have hA : 0 < Aref := by
      by_contra h
      have : max Aref 0 = 0 := max_eq_right (not_lt.mp h)
      linarith
    have hwn' : ‖w y‖ ≤ Aref := by rwa [max_eq_left hA.le] at hwn
    have hmem := apa5_adm_of_lower hpos hA hwn' hlow
    have h2 := hth _ hmem (η y) (hηn.trans hbε)
    obtain ⟨hp2, hm2⟩ := h2
    have ht : (0 : ℝ) < 7 / 8 := by norm_num
    refine ⟨csAux_isPositive_smul hp2 ht.ne', fun v ↦ ?_⟩
    have e := apa_frame_smul hp2 ht v
    rw [e, mul_pow]
    have h1 := (hm2 v).1
    have h3 : (2 * C')⁻¹ * ‖v‖ ^ 2 = (C'⁻¹ * ‖v‖ ^ 2) / 2 := by field_simp
    rw [h3]
    nlinarith [sq_nonneg ‖frame (w y + η y) v‖]

/-! ### Positivity of the constant, the far case -/

theorem sbluC_A_pos {f : E7 → Alt 3} {A : ℝ} {y : E7} (hf : ContDiffOn ℝ 3 f (ball 0 1)) (hy : y ∈ ball (0 : E7) 1)
    (hh : holderENormOn 3 0 (ball 0 1) f ≤ ENNReal.ofReal A) (hp : IsPositive (f y)) : 0 < A := by
  have h1 := jb_of_holder_gen (le_max_right A 0) hf (hh.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hn : ‖f y‖ ≤ max A 0 := h1.norm0 hy
  have hne : 0 < ‖f y‖ := norm_pos_iff.mpr (apa_pos_ne_zero hp)
  by_contra h
  have : max A 0 = 0 := max_eq_right (not_lt.mp h)
  linarith

/-- The far case: near a point where the datum `om` vanishes on an open set, the identity chart is a reference chart. -/
theorem sbluC_far {X : Type} [TopologicalSpace X] [ChartedSpace E7 X] [IsManifold 𝓘₇ ∞ X] {k : ℕ}
    (φr : TauCeti.RoughForm 𝓘₇ X ℝ 3) (om : TauCeti.RoughForm 𝓘₇ X ℝ k) (Φ : E7 → X) (s A A₀ e : ℝ) (j : ℕ)
    (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) (Q : X → Prop) (hQ : IsOpen {x | Q x}) (hz : ∀ x, Q x → atPoint om x = 0)
    (p : E7) (hp : p ∈ ball (0 : E7) 1) (hpQ : Q (Φ p)) (he : 0 ≤ e) (hAA : A ≤ A₀)
    (hcd : ContDiffOn ℝ 3 (fun y ↦ s⁻¹ ^ 3 • chartReading Φ φr y) (ball 0 1))
    (h1 : holderENormOn 3 0 (ball 0 1) (fun y ↦ s⁻¹ ^ 3 • chartReading Φ φr y) ≤ ENNReal.ofReal A)
    (h2 : ∀ y ∈ ball (0 : E7) 1, ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ φr y) v‖ ^ 2)
    (h3 : ∀ y ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ φr y)) :
    ∃ (U : Set E7) (τ : E7 → E7) (ω₂ : E7 → Alt 3) (ωo : E7 → Alt k),
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ τ U ∧ Set.MapsTo τ U (ball 0 1) ∧
    ContDiffOn ℝ 3 ω₂ (ball 0 1) ∧ ContDiffOn ℝ j ωo (ball 0 1) ∧
    holderENormOn 3 0 (ball 0 1) ω₂ ≤ ENNReal.ofReal A₀ ∧
    (∀ y ∈ ball (0 : E7) 1, IsPositive (ω₂ y) ∧ ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ω₂ y) v‖ ^ 2) ∧
    holderENormOn j 0 (ball 0 1) ωo ≤ ENNReal.ofReal e ∧
    (∀ y ∈ U, s⁻¹ ^ 3 • chartReading Φ φr y = pullAlt (fderiv ℝ τ y) (ω₂ (τ y))) ∧
    (∀ y ∈ U, s⁻¹ ^ k • chartReading Φ om y = pullAlt (fderiv ℝ τ y) (ωo (τ y))) := by
  have hApos := sbluC_A_pos hcd hp h1 (h3 p hp)
  have hA₀ : 0 < A₀ := lt_of_lt_of_le hApos hAA
  refine ⟨ball 0 1 ∩ Φ ⁻¹' {x | Q x}, id, fun y ↦ s⁻¹ ^ 3 • chartReading Φ φr y, fun _ ↦ 0,
    isOpen_ball.inter (hQ.preimage hΦ.continuous), ⟨hp, hpQ⟩, contDiffOn_id, fun y hy ↦ hy.1, hcd,
    contDiffOn_const, h1.trans (ENNReal.ofReal_le_ofReal hAA), fun y hy ↦ ⟨h3 y hy, fun v ↦ ?_⟩, ?_, ?_, ?_⟩
  · refine le_trans ?_ (h2 y hy v)
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hApos hAA) (by positivity)
  · have := (JB.const (n := j) (ball (0 : E7) 1) (0 : Alt k)).2
    refine (holder_of_jets (B := 0) le_rfl (fun i hi x hx ↦ ?_)).trans ?_
    · exact (this i hi x hx).trans (by simp)
    · simp [he]
  · intro y hy
    simp [pullAlt_id]
  · intro y hy
    have h0 : atPoint om (Φ y) = 0 := hz _ hy.2
    have : chartReading Φ om y = 0 := by
      unfold chartReading
      have : om (Φ y) = 0 := h0
      rw [this]
      ext v
      rfl
    rw [this]
    ext v
    simp [pullAlt]

/-! ### The near case: the `φ_add` part -/

/-- `ω_F − φ_prod`, the form whose size is `err` (`ω_F = φ_core + dΓ + D`). -/
noncomputable def sbluC_E {I : ConstructionInput} {K : ℝ → ℝ} (S : ShellData I K) (F : Fam) :
    TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ 3 :=
  fun q ↦ (atPoint (omegaOf S F) q - atPoint (phiProd I.P I.AH) q : Alt 3)

theorem sbluC_omega_split {I : ConstructionInput} {K : ℝ → ℝ} (S : ShellData I K) (F : Fam) :
    omegaOf S F = phiProd I.P I.AH + sbluC_E S F := by
  funext q
  show _ = atPoint (phiProd I.P I.AH) q + (atPoint (omegaOf S F) q - atPoint (phiProd I.P I.AH) q)
  abel

open Existence.AtlasPartsAux5 in
theorem sbluC_near_phi {I : ConstructionInput} {K : ℝ → ℝ} (S : ShellData I K) (hL : ShellLow S) (F : Fam)
    (Ψc : E7 → CoreCover I.P I.AH) (ΨB : E7 → BulkCover I.D) (s Aref b ε' C' : ℝ) (hs : 0 < s)
    (hΨc : CoreAdmB I (7 * Scales.rc I.P / 8) (2 * Scales.rc I.P) Ψc (7 * s / 8) Aref)
    (hΨB : ContMDiffOn 𝓘₇ 𝓘₇ ∞ ΨB (ball 0 1))
    (hcomm : ∀ v ∈ ball (0 : E7) 1, bulkMap I (ΨB v) = coreMap I F (Ψc v))
    (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ (phiAdd I))
    (hE : TauCeti.IsSmoothForm 𝓘₇ ∞ (sbluC_E S F))
    (hEb : holderENormOn 3 0 (ball 0 1) (fun p ↦ (7 * s / 8)⁻¹ ^ 3 • chartReading Ψc (sbluC_E S F) p) ≤
      ENNReal.ofReal b)
    (hb0 : 0 ≤ b) (hbε : b ≤ ε')
    (hth : ∀ w ∈ apa5Adm (max Aref (Aref ^ 4)), ∀ η' : Alt 3, ‖η'‖ ≤ ε' → w + η' ∈ apa5Adm C')
    (hC' : 0 < C') :
    ContDiffOn ℝ 3 (fun y ↦ s⁻¹ ^ 3 • chartReading ΨB (phiAdd I) y) (ball 0 1) ∧
    holderENormOn 3 0 (ball 0 1) (fun y ↦ s⁻¹ ^ 3 • chartReading ΨB (phiAdd I) y) ≤
      ENNReal.ofReal ((3 + 3) * (|((7 : ℝ) / 8) ^ 3| * ((3 + 3) * (max Aref 0 + ε')))) ∧
    ∀ y ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading ΨB (phiAdd I) y) ∧
      ∀ v : E7, (2 * C')⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading ΨB (phiAdd I) y) v‖ ^ 2 := by
  obtain ⟨hs0, hΨ, hreg, hA, hlow, hpos⟩ := hΨc
  have hrc := sr_rc_pos I
  have hw : ContDiffOn ℝ 3 (fun y ↦ (7 * s / 8)⁻¹ ^ 3 • chartReading Ψc (phiProd I.P I.AH) y) (ball 0 1) :=
    ((sbluB_reading_contDiffOn _ (phiProd_smooth _ _) Ψc hΨ).of_le (by simp)).const_smul _
  have hη : ContDiffOn ℝ 3 (fun y ↦ (7 * s / 8)⁻¹ ^ 3 • chartReading Ψc (sbluC_E S F) y) (ball 0 1) :=
    ((sbluB_reading_contDiffOn _ hE Ψc hΨ).of_le (by simp)).const_smul _
  obtain ⟨h1, h2, h3⟩ := sbluC_phi_part (b := b) (ε' := ε') (C' := C') hw hη hA
    (fun y hy ↦ ⟨hpos y hy, hlow y hy⟩) hb0 hEb hbε hth hC'
  have hreg' : ∀ p ∈ ball (0 : E7) 1, 3 * Scales.rc I.P / 4 ≤ I.P.gs * I.AH.r (Ψc p).1.2 :=
    fun p hp ↦ by linarith [(hreg p hp).1]
  have hom := sblt_omega_reading S hL F Ψc ΨB hΨ hΨB hreg' hcomm
  have e : ∀ y ∈ ball (0 : E7) 1, s⁻¹ ^ 3 • chartReading ΨB (phiAdd I) y =
      ((7 : ℝ) / 8) ^ 3 • ((7 * s / 8)⁻¹ ^ 3 • chartReading Ψc (phiProd I.P I.AH) y +
        (7 * s / 8)⁻¹ ^ 3 • chartReading Ψc (sbluC_E S F) y) := by
    intro y hy
    rw [hom y hy, sbluC_omega_split S F, Existence.chartReading_add, ← smul_add, smul_smul, ← mul_pow]
    congr 1
    field_simp
  refine ⟨h1.congr fun y hy ↦ e y hy, ?_, fun y hy ↦ ?_⟩
  · rw [holderENormOn_congr_open 3 0 isOpen_ball e]
    exact h2.trans (ENNReal.ofReal_le_ofReal (by
      have : max Aref 0 + b ≤ max Aref 0 + ε' := by linarith
      have h0 : 0 ≤ |((7 : ℝ) / 8) ^ 3| := abs_nonneg _
      have h4 : 0 ≤ max Aref 0 := le_max_right _ _
      gcongr))
  · rw [e y hy]
    exact h3 y hy

/-! ### Copies of helpers of `ShellBoundsLeavesTorsion` -/

/-- `|τ₀| r_c ≤ 1` along the family. -/
theorem sbluC_tau_rc_le {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (N : ℕ) :
    |Scales.τ₀ (Is N).P| * Scales.rc (Is N).P ≤ 1 := by
  obtain ⟨N₁, h⟩ := famV_rel hI
  obtain ⟨hpos, ht, hsq, -, -, -⟩ := h N
  have hK : (1 : ℝ) ≤ ((N + N₁ : ℕ) : ℝ) := by exact_mod_cast hpos
  have hL2 := (Is N).P.L2_pos
  have hLT := (Is N).P.LT_pos
  have heq := hI.L2_eq_L3 N
  have hτ : |Scales.τ₀ (Is N).P| = (Is N).P.LT / (Is N).P.L2 ^ 2 := by
    unfold Scales.τ₀ Scales.mt
    rw [← heq, abs_of_neg (by
      have : 0 < (Is N).P.LT / (2 * (Is N).P.L2 * (Is N).P.L2) := by positivity
      linarith)]
    field_simp
  rw [hτ]
  unfold Scales.rc
  have : (Is N).P.LT / (Is N).P.L2 ^ 2 * ((Is N).P.LT / 8) = ((Is N).P.LT / (Is N).P.L2) ^ 2 / 8 := by
    field_simp
  rw [this, hsq, div_le_one (by norm_num : (0:ℝ) < 8), div_le_iff₀ (by positivity)]
  nlinarith

theorem sbluC_E_small {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ KE : ℝ → ℝ, (∀ A, 0 ≤ KE A) ∧ ∀ N : ℕ, ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S → ∀ F : Fam,
      CoreChartSmall (Is N) KE (3 * Scales.rc (Is N).P / 4) (2 * Scales.rc (Is N).P)
        (fun q ↦ (atPoint (omegaOf S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) 3 S.err := by
  refine ⟨fun A ↦ |K A| + |K A| + |K A|, fun A ↦ by positivity, ?_⟩
  intro N S hS hL F
  have herr : 0 ≤ S.err := by
    rw [hS, mul_assoc]; exact mul_nonneg (by linarith) (fam_epsLog_nonneg hI N)
  have hrc := sr_rc_pos (Is N)
  have hτ := sbluC_tau_rc_le hI N
  have T1 : CoreChartSmall (Is N) K (3 * Scales.rc (Is N).P / 4) (2 * Scales.rc (Is N).P)
      (fun q ↦ (atPoint (phiCore (Is N) S.φ₁ F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) 3 S.err :=
    ccs_mono (S.core_small F) (by linarith) le_rfl (fun A ↦ le_rfl)
  have T2 : CoreChartSmall (Is N) K (3 * Scales.rc (Is N).P / 4) (2 * Scales.rc (Is N).P)
      (fun q ↦ atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q) 3 S.err :=
    ccs_mono (hL.dΓ_small F) (by linarith) le_rfl (fun A ↦ le_rfl)
  have T3 : CoreChartSmall (Is N) (fun A ↦ |K A|) (3 * Scales.rc (Is N).P / 4) (2 * Scales.rc (Is N).P)
      (fun q ↦ (atPoint (S.D F) q : Alt 3)) 3 S.err :=
    ccs_mono (hL.D_small F) (by linarith) le_rfl (fun A ↦ by
      have h1 : K A * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err) ≤ |K A| * S.err := by
        calc _ ≤ |K A| * (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |K A| * (1 * S.err) := by gcongr
          _ = _ := by ring
      exact h1)
  have s1 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ (atPoint (phiCore (Is N) S.φ₁ F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) := by
    have h1 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiCore (Is N) S.φ₁ F) :=
      phiCore_smooth (Is N) F S.φ₁ S.φ₁_smooth (phiProd_smooth _ _) (aCore_smooth hI N F)
    have := h1.add (phiProd_smooth (Is N).P (Is N).AH).neg
    have e : (fun q ↦ (atPoint (phiCore (Is N) S.φ₁ F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) =
        phiCore (Is N) S.φ₁ F + -phiProd (Is N).P (Is N).AH := funext fun q ↦ sub_eq_add_neg _ _
    rw [e]; exact this
  have s2 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q) :=
    TauCeti.isSmoothForm_mextDeriv (p := ∞) (S.Γ_smooth F) (by simp)
  have s3 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (fun q ↦ (atPoint (S.D F) q : Alt 3)) := S.D_smooth F
  have s12 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ (atPoint (phiCore (Is N) S.φ₁ F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3) +
        atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q) := s1.add s2
  have hmx : ∀ x : ℝ, max (x * S.err) 0 = |x| * S.err ∨ max (x * S.err) 0 ≤ |x| * S.err := fun x ↦
    Or.inr (max_le (mul_le_mul_of_nonneg_right (le_abs_self x) herr) (mul_nonneg (abs_nonneg _) herr))
  have hmx' : ∀ x : ℝ, max (x * S.err) 0 ≤ |x| * S.err := fun x ↦
    max_le (mul_le_mul_of_nonneg_right (le_abs_self x) herr) (mul_nonneg (abs_nonneg _) herr)
  have key1 := ccs_add (K₃ := fun A ↦ |K A| + |K A|) (e₃ := S.err) T1 T2 s1 s2
    (om₃ := fun q ↦ (atPoint (phiCore (Is N) S.φ₁ F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3) +
      atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q) (fun q ↦ rfl)
    (fun A ↦ by nlinarith [hmx' (K A), hmx' (K A)])
  refine ccs_add (K₃ := fun A ↦ |K A| + |K A| + |K A|) (e₃ := S.err) key1 T3 s12 s3
    (fun q ↦ ?_) (fun A ↦ ?_)
  · show (atPoint (phiCore (Is N) S.φ₁ F) q + atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q +
      atPoint (S.D F) q : Alt 3) - atPoint (phiProd (Is N).P (Is N).AH) q = _
    show _ = (_ - _ + _) + _
    abel
  · have h1 := hmx' (|K A| + |K A|)
    have h2 : |(|K A| + |K A|)| = |K A| + |K A| := abs_of_nonneg (by positivity)
    rw [h2] at h1
    have h3 := hmx' (|K A|)
    have h4 : |(|K A|)| = |K A| := abs_abs _
    rw [h4] at h3
    nlinarith


theorem sbluC_E_smooth {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) {K : ℝ → ℝ} (N : ℕ)
    (S : ShellData (Is N) K) (F : Fam) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ (atPoint (omegaOf S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) := by
  have h1 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiCore (Is N) S.φ₁ F) :=
    phiCore_smooth (Is N) F S.φ₁ S.φ₁_smooth (phiProd_smooth _ _) (aCore_smooth hI N F)
  have h2 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q) :=
    TauCeti.isSmoothForm_mextDeriv (p := ∞) (S.Γ_smooth F) (by simp)
  have h3 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (fun q ↦ (atPoint (S.D F) q : Alt 3)) := S.D_smooth F
  have := ((h1.add h2).add h3).add (phiProd_smooth (Is N).P (Is N).AH).neg
  have e : (fun q ↦ (atPoint (omegaOf S F) q - atPoint (phiProd (Is N).P (Is N).AH) q : Alt 3)) =
      (fun q ↦ (atPoint (phiCore (Is N) S.φ₁ F) q + atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q +
        atPoint (S.D F) q + -(atPoint (phiProd (Is N).P (Is N).AH) q) : Alt 3)) := by
    funext q
    show (atPoint (phiCore (Is N) S.φ₁ F) q + atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q +
      atPoint (S.D F) q : Alt 3) - atPoint (phiProd (Is N).P (Is N).AH) q = _
    exact sub_eq_add_neg _ _
  rw [e]; exact this


end Approx
end EinsteinSmallDiameter
