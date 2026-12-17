import EinsteinSmallDiameter.Existence.PackageSplit1AuxN3
import EinsteinSmallDiameter.Existence.PackageSplit1AuxC6
import EinsteinSmallDiameter.Existence.SolvInstJetAuxM
import EinsteinSmallDiameter.Existence.PackageSplit1AuxW
import EinsteinSmallDiameter.Existence.PackageSplit1AuxM

/-!
# Helpers of `PackageSplit1.lean` (jet identities): `noether_mu_bound`

`hj_noether_mu_bound` is the statement of `noether_mu_bound`. `dY(μv) = 0` by uniqueness of the weak derivative;
`SolvJetAux.noether_mu'` (`B(μ) = 𝔻 + τ₀⁻¹ ι T₁ ∧ μ/vol`), the chart estimate `hd_chartBil` for the bilinear term,
`|τ₀|⁻¹‖T̃₁‖_{C^{0,α}} ≤ 2 ε₂` from `H.torsion` and `gh_mu_wnorm`; `ε i = 2 K |ε₂ i| C_μ`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

theorem hj_alg1 (s c : ℝ) (X : Alt 1) (B : E7 →L[ℝ] E7) :
    s • (c • X).compContinuousLinearMap B = c • (s • X.compContinuousLinearMap B) := by
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    smul_eq_mul]
  ring

set_option maxRecDepth 200000 in
/-- scaled reading of `τ₀⁻¹ 𝔅₄₄(φ, T₁, f)`. -/
theorem hj_small_reading (G : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas G c₀ C₀ α)
    (f : TauCeti.RoughForm 𝓘₇ G.M ℝ 4) (x : G.M) :
    ∀ p ∈ ball (0 : E7) c₀, A.scaledReading (k := 1)
      (fun y => G.τ₀⁻¹ • sdoRatB44 (atPoint (k := 3) G.φ y) (atPoint (k := 4) G.T₁ y)
        (atPoint (k := 4) f y)) x p =
      G.τ₀⁻¹ • sdoRatB44 (A.scaledReading G.φ x p) (A.scaledReading (k := 4) G.T₁ x p)
        (A.scaledReading f x p) := by
  intro p hp
  have hρ := G.ρ_pos x
  have hs0 : (G.ρ x)⁻¹ ≠ 0 := (inv_pos.2 hρ).ne'
  obtain ⟨B, hB⟩ := be_exists_B (A.isInvertible x) hp
  have rφ : A.scaledReading G.φ x p = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 3) G.φ (A.chart x p)) := be_scaled (A.chart x) G.φ B hB _ hs0
  have rT : A.scaledReading (k := 4) G.T₁ x p = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 4) G.T₁ (A.chart x p)) := be_scaled (A.chart x) G.T₁ B hB _ hs0
  have rf : A.scaledReading f x p = pullAlt ((csnSc B hs0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (atPoint (k := 4) f (A.chart x p)) := be_scaled (A.chart x) f B hB _ hs0
  have hw : IsPositive (atPoint (k := 3) G.φ (A.chart x p)) := G.positive _
  rw [rT, rφ, rf, hd_rat44_nat hw B hs0]
  show ((G.ρ x)⁻¹ ^ 1) • chartReading (A.chart x) (fun y => G.τ₀⁻¹ • sdoRatB44 (atPoint (k := 3) G.φ y)
    (atPoint (k := 4) G.T₁ y) (atPoint (k := 4) f y)) p = _
  rw [pow_one]
  unfold chartReading
  rw [← hB]
  exact hj_alg1 _ _ _ _

set_option maxRecDepth 200000 in
theorem hj_noether_mu_bound (H : L2Hyps D α δ) : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
    ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (μ : S.V →L[ℝ] S.Y),
      (∀ v, S.toForm4 (μ v) = muGen (D i).φ (S.toVF v) (S.toFn v)) →
      ∀ v : S.V, ((H.G.atlas i).weightedNorm 0 δ 1
        (noetherForm (D i).φ (D i).τ₀ (S.toForm4 (μ v)) (S.dY (μ v)) -
          diracForm (D i).φ (S.toVF v) (S.toFn v))).toReal ≤ ε i * ‖v‖ := by
  obtain ⟨Cμ, hCμ0, hμ⟩ := gh_mu_wnorm H
  obtain ⟨K1, hK10, hK1⟩ := hd_chartBil (c₀ := H.G.c₀) (C₀ := H.G.C₀) (α := α)
    H.G.c₀_lt_one.le H.hα1.le
  obtain ⟨e, he, -, hT⟩ := H.torsion.ε₂
  refine ⟨fun i => 2 * K1 * |e i| * Cμ, ?_, Filter.Eventually.of_forall fun i S μ hμdef v => ?_⟩
  · have h : Tendsto (fun i => |e i|) atTop (𝓝 0) := by simpa using he.abs
    simpa using (h.const_mul (2 * K1)).mul_const Cμ
  have hτ := (D i).τ₀_ne
  have hτa : 0 < |(D i).τ₀| := abs_pos.2 hτ
  -- `dY (μ v) = 0`
  have hzero : S.dY (μ v) = 0 := by
    have hw0 : (H.G.atlas i).weightedNorm 0 δ 1 (0 : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 5) = 0 := by
      have := (H.G.atlas i).weightedNorm_zero_smul δ 1 0 (0 : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 5)
      simpa using this
    have hweak1 : (H.G.atlas i).HasWeakExtDeriv (S.toForm4 (μ v)) (S.dY (μ v)) := S.weakY (μ v)
    rw [hμdef v] at hweak1
    have hweak2 : (H.G.atlas i).HasWeakExtDeriv (muGen (D i).φ (S.toVF v) (S.toFn v))
        (0 : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 5) :=
      gh_weak_zero_C1 (H.G.atlas i) _ (gh_F_smooth (D i).φ (D i).smooth (D i).positive (S.toVF v)
        (S.toFn v) (S.c1V v).1 (S.c1V v).2)
    exact (H.G.atlas i).hasWeakExtDeriv_unique H.G.c₀_pos H.hα δ 1 (S.finY (μ v)).2
      (by rw [hw0]; exact ENNReal.zero_ne_top) hweak1 hweak2
  have hform : noetherForm (D i).φ (D i).τ₀ (S.toForm4 (μ v)) (S.dY (μ v)) -
      diracForm (D i).φ (S.toVF v) (S.toFn v) =
      fun y => (D i).τ₀⁻¹ • sdoRatB44 (atPoint (k := 3) (D i).φ y) (atPoint (k := 4) (D i).T₁ y)
        (atPoint (k := 4) (muGen (D i).φ (S.toVF v) (S.toFn v)) y) := by
    have hE : noetherForm (D i).φ (D i).τ₀ (muGen (D i).φ (S.toVF v) (S.toFn v)) 0 =
        diracForm (D i).φ (S.toVF v) (S.toFn v) +
          (show TauCeti.RoughForm 𝓘₇ (D i).M ℝ 1 from fun y => (D i).τ₀⁻¹ • sdoRatB44
            (atPoint (k := 3) (D i).φ y) (atPoint (k := 4) (D i).T₁ y)
            (atPoint (k := 4) (muGen (D i).φ (S.toVF v) (S.toFn v)) y)) := by
      rw [SolvJetAux.noether_mu']
      funext y
      exact congrArg (fun F : Alt 1 => atPoint (k := 1) (diracForm (D i).φ (S.toVF v) (S.toFn v)) y +
        (D i).τ₀⁻¹ • F) (SolvOpsAux.rat44_raw _ _ _).symm
    rw [hμdef v, hzero, hE]
    exact add_sub_cancel_left _ _
  rw [hform]
  set μf := muGen (D i).φ (S.toVF v) (S.toFn v) with hμf
  obtain ⟨hμfin, hμle⟩ := hμ i S v
  set Nμ := (H.G.atlas i).weightedNorm 0 δ 1 μf with hNμ
  set ε' : ℝ := 2 * K1 * |e i| with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have key : ∀ x, ScaleAtlas.weight (D i) δ 1 x *
      holderENormOn 0 α (ball (0 : E7) H.G.c₀)
        ((H.G.atlas i).scaledReading (k := 1)
          (fun y => (D i).τ₀⁻¹ • sdoRatB44 (atPoint (k := 3) (D i).φ y) (atPoint (k := 4) (D i).T₁ y)
            (atPoint (k := 4) μf y)) x) ≤ ENNReal.ofReal ε' * Nμ := by
    intro x
    have hadm := scaledReading_phi_admissible (D i) (H.G.atlas i) x
    set T : E7 → Alt 4 := (H.G.atlas i).scaledReading (k := 4) (D i).T₁ x with hTdef
    set m : E7 → Alt 4 := (H.G.atlas i).scaledReading μf x with hm
    have hEb := hK1 ((H.G.atlas i).scaledReading (D i).φ x) T m hadm
    have hcong : holderENormOn 0 α (ball (0 : E7) H.G.c₀)
        ((H.G.atlas i).scaledReading (k := 1)
          (fun y => (D i).τ₀⁻¹ • sdoRatB44 (atPoint (k := 3) (D i).φ y) (atPoint (k := 4) (D i).T₁ y)
            (atPoint (k := 4) μf y)) x) =
        holderENormOn 0 α (ball (0 : E7) H.G.c₀) ((D i).τ₀⁻¹ • fun p => hdB
          (atPoint (k := 3) ((H.G.atlas i).scaledReading (D i).φ x) p) (T p) (m p)) :=
      gh_h0_congr α _ (fun p hp => by
        rw [hj_small_reading (D i) (H.G.atlas i) μf x p hp, hd_rat44_eq]
        rfl)
    have hsm := holderENormOn_smul_of 0 α (ball (0 : E7) H.G.c₀) ((D i).τ₀⁻¹)
      (fun p => hdB (atPoint (k := 3) ((H.G.atlas i).scaledReading (D i).φ x) p) (T p) (m p))
      (fun j hj y _ => iteratedFDeriv_zero_smul _ _ j hj y (mem_univ y))
    have hτn : ‖((D i).τ₀)⁻¹‖ₑ = ENNReal.ofReal |(D i).τ₀|⁻¹ := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_inv]
    -- smallness of T̃
    have hT1 : (H.G.atlas i).weightedNorm 1 0 0 (D i).T₁ ≤ ENNReal.ofReal (e i * |(D i).τ₀|) := hT i
    have hTsm : holderENormOn 1 α (ball (0 : E7) H.G.c₀) T ≤ ENNReal.ofReal (e i * |(D i).τ₀|) := by
      have h1 : ScaleAtlas.weight (D i) 0 0 x * holderENormOn 1 α (ball (0 : E7) H.G.c₀) T ≤
          (H.G.atlas i).weightedNorm 1 0 0 (D i).T₁ := by
        rw [ScaleAtlas.weightedNorm_eq]
        exact le_iSup (fun x => ScaleAtlas.weight (D i) 0 0 x *
          holderENormOn 1 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading (D i).T₁ x)) x
      have hw00 : ScaleAtlas.weight (D i) 0 0 x = 1 := by
        unfold ScaleAtlas.weight G2Datum.w
        simp
      rw [hw00, one_mul] at h1
      exact h1.trans hT1
    have hTd : DifferentiableOn ℝ T (ball (0 : E7) H.G.c₀) := by
      have hT1s : TauCeti.IsSmoothForm 𝓘₇ 1 (D i).T₁ :=
        (SolvOpsAux.sdo_T₁_smooth (D i)).of_le (by simp)
      exact (((H.G.atlas i).contDiff_scaledReading (D i).T₁ hT1s x).differentiable (by simp)).differentiableOn
    have hT0 : holderENormOn 0 α (ball (0 : E7) H.G.c₀) T ≤ 2 * ENNReal.ofReal (|e i| * |(D i).τ₀|) := by
      have h := gh_h0_le_h1 (c := (0 : E7)) (r := H.G.c₀) H.hα1.le H.G.c₀_lt_one.le hTd
      refine h.trans ?_
      calc 2 * holderENormOn 1 α (ball (0 : E7) H.G.c₀) T ≤ 2 * ENNReal.ofReal (e i * |(D i).τ₀|) := by gcongr
        _ ≤ 2 * ENNReal.ofReal (|e i| * |(D i).τ₀|) := by
            gcongr
            exact le_abs_self _
    set a : ℝ≥0∞ := ENNReal.ofReal |(D i).τ₀|⁻¹ with ha
    have hττ : a * ENNReal.ofReal |(D i).τ₀| = 1 := by
      rw [ha, ← ENNReal.ofReal_mul (inv_nonneg.2 hτa.le), inv_mul_cancel₀ hτa.ne', ENNReal.ofReal_one]
    have haT : a * holderENormOn 0 α (ball (0 : E7) H.G.c₀) T ≤ 2 * ENNReal.ofReal |e i| := by
      calc a * holderENormOn 0 α (ball (0 : E7) H.G.c₀) T ≤ a * (2 * ENNReal.ofReal (|e i| * |(D i).τ₀|)) := by
            gcongr
        _ = 2 * ENNReal.ofReal |e i| * (a * ENNReal.ofReal |(D i).τ₀|) := by
            rw [ENNReal.ofReal_mul (abs_nonneg _)]; ring
        _ = 2 * ENNReal.ofReal |e i| := by rw [hττ, mul_one]
    have hw1 : ScaleAtlas.weight (D i) δ 1 x * holderENormOn 0 α (ball (0 : E7) H.G.c₀) m ≤ Nμ := by
      rw [hNμ, ScaleAtlas.weightedNorm_eq]
      exact le_iSup (fun x => ScaleAtlas.weight (D i) δ 1 x *
        holderENormOn 0 α (ball (0 : E7) H.G.c₀) ((H.G.atlas i).scaledReading μf x)) x
    rw [hcong]
    have hsm' : holderENormOn 0 α (ball (0 : E7) H.G.c₀) ((D i).τ₀⁻¹ • fun p => hdB
          (atPoint (k := 3) ((H.G.atlas i).scaledReading (D i).φ x) p) (T p) (m p)) =
        a * holderENormOn 0 α (ball (0 : E7) H.G.c₀) (fun p => hdB
          (atPoint (k := 3) ((H.G.atlas i).scaledReading (D i).φ x) p) (T p) (m p)) := by
      rw [← hτn]; exact hsm
    rw [hsm']
    set w1 := ScaleAtlas.weight (D i) δ 1 x
    set HT := holderENormOn 0 α (ball (0 : E7) H.G.c₀) T
    set Hm := holderENormOn 0 α (ball (0 : E7) H.G.c₀) m
    calc w1 * (a * holderENormOn 0 α (ball (0 : E7) H.G.c₀) (fun p => hdB
          (atPoint (k := 3) ((H.G.atlas i).scaledReading (D i).φ x) p) (T p) (m p)))
        ≤ w1 * (a * (ENNReal.ofReal K1 * HT * Hm)) := by gcongr
      _ = ENNReal.ofReal K1 * (a * HT) * (w1 * Hm) := by ring
      _ ≤ ENNReal.ofReal K1 * (2 * ENNReal.ofReal |e i|) * Nμ := by gcongr
      _ = ENNReal.ofReal ε' * Nμ := by
          rw [hε', ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
          simp only [ENNReal.ofReal_ofNat]; ring
  have hbound : (H.G.atlas i).weightedNorm 0 δ 1 (fun y => (D i).τ₀⁻¹ • sdoRatB44
      (atPoint (k := 3) (D i).φ y) (atPoint (k := 4) (D i).T₁ y) (atPoint (k := 4) μf y)) ≤
      ENNReal.ofReal ε' * Nμ :=
    (le_of_eq (ScaleAtlas.weightedNorm_eq (H.G.atlas i) 0 δ 1 _)).trans (iSup_le key)
  have hne : ENNReal.ofReal ε' * Nμ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin
  have h := ENNReal.toReal_mono hne hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε'0] at h
  refine h.trans ?_
  calc ε' * Nμ.toReal ≤ ε' * (Cμ * ‖v‖) := by gcongr
    _ = 2 * K1 * |e i| * Cμ * ‖v‖ := by ring

end Existence
end EinsteinSmallDiameter
