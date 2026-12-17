import EinsteinSmallDiameter.Approx.ShellBoundsTube4Aux1
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTubeAux5

/-!
# Aux2 of `ShellBoundsTube4`: the reading of `d((1 − χ)g)` in a chart on the unit ball

`st4_dcut_reading`: for a smooth 2-form `g`, a smooth cut-off `χ` and a chart `Ψ` smooth on the unit ball, the scaled
reading `t⁻³Ψ^*d((1−χ)g)` is `C³` with a bound linear in the three scaled quantities `t⁻²Ψ^*g` (`C³`), `t⁻³Ψ^*dg`
(`C³`) and the jets of `χ∘Ψ` (`t⁻¹D(χ∘Ψ)` in `C³`, i.e. four derivatives of `χ∘Ψ`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models BulkTorsion ShellReduceAux ShellReduceAux7 ShellReduceAux5 ShellBoundsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The constant of `st4_dcut_bound`. -/
noncomputable def st4cB : ℝ := Classical.choose st4_dcut_bound

theorem st4cB_nonneg : 0 ≤ st4cB := (Classical.choose_spec st4_dcut_bound).1

/-- Local form of `chartReading_mextDeriv` (chart smooth only on the unit ball). -/
theorem st4_reading_d_loc {X : Type} [TopologicalSpace X] [ChartedSpace E7 X] [IsManifold 𝓘₇ ∞ X] {k : ℕ}
    (Ψ : E7 → X) (hΨ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Ψ (ball 0 1)) (u : TauCeti.RoughForm 𝓘₇ X ℝ k)
    (hu : TauCeti.IsSmoothForm 𝓘₇ ∞ u) (y : E7) (hy : y ∈ ball (0 : E7) 1) :
    chartReading Ψ (TauCeti.mextDeriv u) y = extDeriv (chartReading Ψ u) y := by
  have hΨy : ContMDiffAt 𝓘₇ 𝓘₇ 2 Ψ y := (hΨ.contMDiffAt (isOpen_ball.mem_nhds hy)).of_le (by simp)
  have h1 := TauCeti.mpullback_mextDeriv_at (I := 𝓘₇) (I' := 𝓘₇) hΨy
    ((TauCeti.isSmoothForm_def 1 u).mp (hu.of_le (by simp)) (Ψ y))
  have h2 : chartReading Ψ u = TauCeti.mpullback 𝓘₇ 𝓘₇ Ψ u := by
    funext q; ext v; exact (TauCeti.mpullback_apply Ψ u q v).symm
  have h3 : chartReading Ψ (TauCeti.mextDeriv u) y =
      TauCeti.mpullback 𝓘₇ 𝓘₇ Ψ (TauCeti.mextDeriv u) y := by
    ext v; exact (TauCeti.mpullback_apply Ψ _ y v).symm
  rw [h3, h1, h2, TauCeti.mextDeriv_eq_extDeriv]

/-- **The reading of `d((1 − χ)g)`.** -/
theorem st4_dcut_reading {X : Type} [TopologicalSpace X] [ChartedSpace E7 X] [IsManifold 𝓘₇ ∞ X]
    (g : TauCeti.RoughForm 𝓘₇ X ℝ 2) (hgs : TauCeti.IsSmoothForm 𝓘₇ ∞ g) (χ : X → ℝ)
    (hχs : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ χ) (Ψ : E7 → X) (hΨ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Ψ (ball 0 1))
    {t cχ c1 b0 b1 : ℝ} (ht : 0 < t) (hcχ : 0 ≤ cχ) (hc1 : 0 ≤ c1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hχ : JB 3 (ball (0 : E7) 1) (fun v ↦ χ (Ψ v)) cχ)
    (hχ1 : JB 3 (ball (0 : E7) 1) (fun y ↦ t⁻¹ • fderiv ℝ (fun v ↦ χ (Ψ v)) y) c1)
    (hR : holderENormOn 3 0 (ball 0 1) (fun p ↦ t⁻¹ ^ 2 • chartReading Ψ g p) ≤ ENNReal.ofReal b0)
    (hdR : holderENormOn 3 0 (ball 0 1) (fun p ↦ t⁻¹ ^ 3 • chartReading Ψ (TauCeti.mextDeriv g) p) ≤
      ENNReal.ofReal b1) :
    ContDiffOn ℝ 3 (fun y ↦ t⁻¹ ^ 3 • chartReading Ψ
        (TauCeti.mextDeriv (fun q ↦ (1 - χ q) • g q)) y) (ball 0 1) ∧
    holderENormOn 3 0 (ball 0 1) (fun y ↦ t⁻¹ ^ 3 • chartReading Ψ
        (TauCeti.mextDeriv (fun q ↦ (1 - χ q) • g q)) y) ≤
      ENNReal.ofReal ((3 + 3) * ((3 + 3) * (2 ^ 3 * (‖(1 : ℝ)‖ + cχ) * b1) + (3 + 3) * (st4cB * c1 * b0))) := by
  have hhs : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun q ↦ (1 - χ q) • g q) := hgs.fun_smul (contMDiff_const.sub hχs)
  set R : E7 → Alt 2 := chartReading Ψ g with hRdef
  set f : E7 → ℝ := fun v ↦ 1 - χ (Ψ v) with hfdef
  have hJf : JB 3 (ball (0 : E7) 1) f (‖(1 : ℝ)‖ + cχ) := (JB.const (n := 3) (ball (0 : E7) 1) (1 : ℝ)).sub isOpen_ball hχ
  have hf1 : JB 3 (ball (0 : E7) 1) (fun y ↦ t⁻¹ • fderiv ℝ f y) c1 := by
    have e : ∀ y, t⁻¹ • fderiv ℝ f y = (-1 : ℝ) • (t⁻¹ • fderiv ℝ (fun v ↦ χ (Ψ v)) y) := by
      intro y
      simp only [hfdef, fderiv_const_sub]
      rw [smul_neg, neg_one_smul]
    have := hχ1.smul_const isOpen_ball (-1 : ℝ)
    refine ⟨this.1.congr fun y _ ↦ e y, fun i hi y hy ↦ ?_⟩
    have h2 : (fun y ↦ t⁻¹ • fderiv ℝ f y) = fun y ↦ (-1 : ℝ) • (t⁻¹ • fderiv ℝ (fun v ↦ χ (Ψ v)) y) :=
      funext e
    rw [h2]
    refine (this.2 i hi y hy).trans ?_
    simp
  have hRcd : ContDiffOn ℝ ∞ R (ball 0 1) := sbluB_reading_contDiffOn g hgs Ψ hΨ
  have hRcd3 : ContDiffOn ℝ 3 (fun y ↦ t⁻¹ ^ 2 • R y) (ball 0 1) :=
    (hRcd.of_le (by simp)).const_smul _
  have hdRid : ∀ y ∈ ball (0 : E7) 1, chartReading Ψ (TauCeti.mextDeriv g) y = extDeriv R y :=
    fun y hy ↦ st4_reading_d_loc Ψ hΨ g hgs y hy
  have hdRcd : ContDiffOn ℝ 3 (fun y ↦ t⁻¹ ^ 3 • extDeriv R y) (ball 0 1) := by
    have h1 : ContDiffOn ℝ 3 (fun y ↦ extDeriv R y) (ball 0 1) := by
      have e : (fun y ↦ extDeriv R y) = fun y ↦ Lalt 2 (fderiv ℝ R y) := rfl
      rw [e]
      have h4 : ContDiffOn ℝ 4 R (ball 0 1) := hRcd.of_le (by simp)
      exact (Lalt 2).contDiff.comp_contDiffOn (h4.fderiv_of_isOpen (m := 3) isOpen_ball (by norm_num))
    exact h1.const_smul _
  have hdR' : holderENormOn 3 0 (ball 0 1) (fun y ↦ t⁻¹ ^ 3 • extDeriv R y) ≤ ENNReal.ofReal b1 := by
    rw [← holderENormOn_congr_open 3 0 (f := fun y ↦ t⁻¹ ^ 3 • chartReading Ψ (TauCeti.mextDeriv g) y)
      isOpen_ball (fun y hy ↦ by simp only [hdRid y hy])]
    exact hdR
  obtain ⟨hcd, hbd⟩ := (Classical.choose_spec st4_dcut_bound).2 (f := f) (R := R) ht (by positivity) hc1 hb0 hb1
    hJf hf1 hRcd3 hR hdRcd hdR'
  have hid : ∀ y ∈ ball (0 : E7) 1, chartReading Ψ (TauCeti.mextDeriv (fun q ↦ (1 - χ q) • g q)) y =
      extDeriv (fun z ↦ f z • R z) y := by
    intro y hy
    rw [st4_reading_d_loc Ψ hΨ _ hhs y hy]
    congr 1
  refine ⟨hcd.congr fun y hy ↦ by simp only [hid y hy], ?_⟩
  rw [holderENormOn_congr_open 3 0 isOpen_ball (g := fun y ↦ t⁻¹ ^ 3 • extDeriv (fun z ↦ f z • R z) y)
    (fun y hy ↦ by simp only [hid y hy])]
  exact hbd

end Approx
end EinsteinSmallDiameter
