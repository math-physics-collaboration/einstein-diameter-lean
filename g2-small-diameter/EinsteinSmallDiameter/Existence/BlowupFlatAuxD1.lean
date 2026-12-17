import EinsteinSmallDiameter.Existence.BlowupFlatAuxA1

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

/-!
# Helpers for `flat_limit_invariant` (`bfD_*`): chain rule for readings, bounds on the transition
maps of (B4'), continuity of `pullAlt`, allowed maps are isometries preserving the distance to `L`.
-/

namespace EinsteinSmallDiameter
namespace Existence
open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Chain rule for readings: if `Ψp = Ψw ∘ τ` on an open set `s ∋ c` with `τ` `C²` on `s`, then
`chartReading Ψp η c = pullAlt (Dτ c) (chartReading Ψw η (τ c))`. -/
theorem bfD_chart_comp {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]
    {Ψp Ψw : E7 → M} (hw : ContMDiff 𝓘₇ 𝓘₇ ∞ Ψw) {τ : E7 → E7} {s : Set E7} {c : E7}
    (hs : IsOpen s) (hc : c ∈ s) (hτ : ContDiffOn ℝ 2 τ s) (heq : ∀ p' ∈ s, Ψw (τ p') = Ψp p')
    {k : ℕ} (η : TauCeti.RoughForm 𝓘₇ M ℝ k) :
    chartReading Ψp η c = pullAlt (fderiv ℝ τ c) (chartReading Ψw η (τ c)) := by
  have hτd : DifferentiableAt ℝ τ c :=
    (hτ.contDiffAt (hs.mem_nhds hc)).differentiableAt (by norm_num)
  have hev : Ψp =ᶠ[𝓝 c] Ψw ∘ τ := by
    filter_upwards [hs.mem_nhds hc] with p' hp' using (heq p' hp').symm
  have h1 : mfderiv 𝓘₇ 𝓘₇ Ψp c = (mfderiv 𝓘₇ 𝓘₇ Ψw (τ c)).comp (fderiv ℝ τ c) := by
    rw [hev.mfderiv_eq]
    have hτm : MDifferentiableAt 𝓘₇ 𝓘₇ τ c := hτd.mdifferentiableAt
    have := mfderiv_comp c ((hw.mdifferentiableAt (by simp)) : MDifferentiableAt 𝓘₇ 𝓘₇ Ψw (τ c)) hτm
    rw [this, mfderiv_eq_fderiv]
    ext v
    simp [tangentSpaceCast]
    rfl
  have h2 : Ψp c = Ψw (τ c) := (heq c hc).symm
  unfold chartReading pullAlt
  rw [h1, h2]
  rfl

/-- Bounds from `holderENormOn 2 0 s (τ - g) ≤ ofReal ε`. -/
theorem bfD_trans_bound {s : Set E7} {c : E7} (hc : c ∈ s) (hs : IsOpen s) {τ : E7 → E7}
    (hτ : ContDiffOn ℝ 2 τ s) {g : AllowedMap} {ε : ℝ}
    (h : holderENormOn 2 0 s (fun p' => τ p' - g.toFun p') ≤ ENNReal.ofReal ε) :
    ‖τ c - g.toFun c‖ ≤ |ε| ∧
      ‖fderiv ℝ τ c - (g.A.toContinuousLinearEquiv : E7 →L[ℝ] E7)‖ ≤ |ε| := by
  have hτd : DifferentiableAt ℝ τ c :=
    (hτ.contDiffAt (hs.mem_nhds hc)).differentiableAt (by norm_num)
  have hgd : HasFDerivAt g.toFun (g.A.toContinuousLinearEquiv : E7 →L[ℝ] E7) c := by
    have := (g.A.toContinuousLinearEquiv : E7 →L[ℝ] E7).hasFDerivAt (x := c)
    exact this.add_const g.b
  have hfd : fderiv ℝ (fun p' => τ p' - g.toFun p') c =
      fderiv ℝ τ c - (g.A.toContinuousLinearEquiv : E7 →L[ℝ] E7) :=
    (hτd.hasFDerivAt.sub hgd).fderiv
  have hsum : ∀ j ∈ Finset.range 3, (⨆ x ∈ s, ‖iteratedFDeriv ℝ j (fun p' => τ p' - g.toFun p') x‖ₑ) ≤
      holderENormOn 2 0 s (fun p' => τ p' - g.toFun p') := fun j hj => by
    unfold holderENormOn
    refine le_trans ?_ le_self_add
    exact Finset.single_le_sum (f := fun j => ⨆ x ∈ s, ‖iteratedFDeriv ℝ j (fun p' => τ p' - g.toFun p') x‖ₑ)
      (fun _ _ => bot_le) hj
  have hconv : ∀ r : ℝ, ENNReal.ofReal r ≤ ENNReal.ofReal ε → 0 ≤ r → r ≤ |ε| := fun r hr h0 => by
    rcases (ENNReal.ofReal_le_ofReal_iff').1 hr with h | h
    · exact h.trans (le_abs_self _)
    · linarith [abs_nonneg ε]
  refine ⟨?_, ?_⟩
  · have h0 := (le_iSup₂ (f := fun p (_ : p ∈ s) =>
      ‖iteratedFDeriv ℝ 0 (fun p' => τ p' - g.toFun p') p‖ₑ) c hc).trans
      ((hsum 0 (by simp)).trans h)
    rw [← ofReal_norm, norm_iteratedFDeriv_zero] at h0
    exact hconv _ h0 (norm_nonneg _)
  · have h0 := (le_iSup₂ (f := fun p (_ : p ∈ s) =>
      ‖iteratedFDeriv ℝ 1 (fun p' => τ p' - g.toFun p') p‖ₑ) c hc).trans
      ((hsum 1 (by simp)).trans h)
    rw [← ofReal_norm, norm_iteratedFDeriv_one, hfd] at h0
    exact hconv _ h0 (norm_nonneg _)

/-- `pullAlt` is jointly continuous (sequence form). -/
theorem bfD_pullAlt_tendsto {k : ℕ} {B : ℕ → E7 →L[ℝ] E7} {B0 : E7 →L[ℝ] E7} {a : ℕ → Alt k}
    {a0 : Alt k} (hB : Tendsto B atTop (𝓝 B0)) (ha : Tendsto a atTop (𝓝 a0)) :
    Tendsto (fun n => pullAlt (B n) (a n)) atTop (𝓝 (pullAlt B0 a0)) := by
  have hc : Continuous (ContinuousAlternatingMap.compContinuousLinearMapCLM :
      (E7 →L[ℝ] E7) → (Alt k →L[ℝ] Alt k)) :=
    ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM
  have h0 : Tendsto (fun n => ContinuousAlternatingMap.compContinuousLinearMapCLM (B n)) atTop
      (𝓝 (ContinuousAlternatingMap.compContinuousLinearMapCLM B0)) := (hc.tendsto B0).comp hB
  have h1 := ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Alt k) (F := Alt k)).continuous.tendsto
    (ContinuousAlternatingMap.compContinuousLinearMapCLM B0, a0)).comp (h0.prodMk_nhds ha)
  exact h1

/-- An allowed map is an isometry `p ↦ A p + b` of `ℝ⁷`. -/
theorem bfD_allowed_dist (g : AllowedMap) (p q : E7) : dist (g.toFun p) (g.toFun q) = dist p q := by
  unfold AllowedMap.toFun
  rw [dist_add_right]
  exact g.A.dist_map p q

/-- Allowed maps preserve distances to `L`. -/
theorem bfD_allowed_infDist (m : FlatModel) {g : AllowedMap} (hg : g ∈ m.allowed) (p : E7) :
    infDist (g.toFun p) m.L = infDist p m.L := by
  have h1 : m.L = g.toFun '' m.L := by
    have := m.allowed_L g hg
    simpa [FlatModel.L] using this.symm
  have h2 : Isometry g.toFun := Isometry.of_dist_eq (bfD_allowed_dist g)
  conv_lhs => rw [h1]
  exact Metric.infDist_image h2

end Existence
end EinsteinSmallDiameter
