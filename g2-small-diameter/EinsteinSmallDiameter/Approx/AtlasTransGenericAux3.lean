import EinsteinSmallDiameter.Approx.AtlasTransGenericAux2
import EinsteinSmallDiameter.Approx.PointRef
import EinsteinSmallDiameter.Approx.ShellReduceAux6

/-!
# Transitions between raw charts: jets of a lift (R2; lemma `raw_lift_jets`)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem atg_pull_smul {k : ℕ} (B : E7 →L[ℝ] E7) (c : ℝ) (a : Alt k) :
    pullAlt B (c • a) = c • pullAlt B a := by
  ext v; rfl

theorem atg_it_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℝ} (hc : c ≠ 0) (f : E7 → F)
    (j : ℕ) (x : E7) :
    iteratedFDeriv ℝ j (fun p => c • f p) x = c • iteratedFDeriv ℝ j f x := by
  have h := ContinuousLinearEquiv.iteratedFDeriv_comp_left (𝕜 := ℝ) (f := f) (x := x) (i := j)
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) : F ≃L[ℝ] F)
  have e : (fun p => c • f p) = (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) : F ≃L[ℝ] F) ∘ f := by
    funext y; rfl
  rw [e, h]
  ext m
  rfl

/-- The derivative of the rescaled map `p ↦ λ⁻¹ τ(λ p)` is `Dτ(λp)`. -/
theorem atg_fderiv_resc {τ : E7 → E7} {lam : ℝ} (hlam : lam ≠ 0) {p : E7}
    (hd : DifferentiableAt ℝ τ (lam • p)) :
    fderiv ℝ (fun q => lam⁻¹ • τ (lam • q)) p = fderiv ℝ τ (lam • p) := by
  have h1 : HasFDerivAt (fun q : E7 => lam • q) (lam • ContinuousLinearMap.id ℝ E7) p :=
    (hasFDerivAt_id p).const_smul lam
  have h2 : HasFDerivAt (fun q : E7 => lam⁻¹ • τ (lam • q))
      (lam⁻¹ • ((fderiv ℝ τ (lam • p)).comp (lam • ContinuousLinearMap.id ℝ E7))) p :=
    (hd.hasFDerivAt.comp p h1).const_smul lam⁻¹
  rw [h2.fderiv]
  ext v
  simp [smul_smul, hlam]

/-- **Lemma T3.** -/
theorem raw_lift_jets' (c₀ A : ℝ) (hc : 0 < c₀) (hA : 0 < A) :
    ∃ C : ℝ, ∀ (D : G2Datum) (x y : D.M) (Φx Φy rx ry : E7 → D.M) (U : Set E7) (τ' : E7 → E7),
      RawChart D c₀ A x Φx rx → RawChart D c₀ A y Φy ry →
      D.ρ x / 2 ≤ D.ρ y → D.ρ y ≤ 2 * D.ρ x →
      IsOpen U → U ⊆ ball 0 (2 * c₀) → ContDiffOn ℝ ∞ τ' U → Set.MapsTo τ' U (ball 0 c₀) →
      (∀ q ∈ U, ry (τ' q) = rx q) →
      ∀ j, 1 ≤ j → j ≤ 3 → ∀ q ∈ U, ‖iteratedFDeriv ℝ j τ' q‖ ≤ C := by
  obtain ⟨C1, hC1⟩ := ShellReduceAux6.isometry_transfer_main (512 * max 1 c₀ ^ 6 * A * (1 + c₀⁻¹ ^ 2))
  have hl : 0 < 2 * c₀ := by positivity
  refine ⟨(2 * c₀) * max C1 0 * (1 + (2 * c₀)⁻¹) ^ 3, ?_⟩
  intro D x y Φx Φy rx ry U τ' hx hy hρ1 hρ2 hU hUb hτ hmaps heq j hj1 hj3 q hq
  set lam : ℝ := 2 * c₀ with hlamdef
  have hρx : 0 < D.ρ x := csAux_rho_pos D x
  have hρy : 0 < D.ρ y := csAux_rho_pos D y
  set t : ℝ := D.ρ y / D.ρ x with htdef
  have ht1 : 1 / 2 ≤ t := by
    rw [htdef, le_div_iff₀ hρx]; linarith
  have ht2 : t ≤ 2 := by
    rw [htdef, div_le_iff₀ hρx]; linarith
  have htpos : 0 < t := by linarith
  have hM1 : c₀ ≤ max 1 c₀ := le_max_right _ _
  -- the unit-scale forms
  obtain ⟨s1a, s1b, s1c⟩ := atg_scale (u := lam) hc hA (by linarith) (by linarith) hx.c3 hx.bound hx.pos
  obtain ⟨s2a, s2b, s2c⟩ := atg_scale (u := lam * t) hc hA (by nlinarith) (by nlinarith)
    hy.c3 hy.bound hy.pos
  set ω₁ : E7 → Alt 3 := fun p => lam ^ 3 • ((D.ρ x)⁻¹ ^ 3 • chartReading rx D.φ ((2 * c₀) • p)) with hω₁
  set ω₂ : E7 → Alt 3 := fun p => (lam * t) ^ 3 • ((D.ρ y)⁻¹ ^ 3 • chartReading ry D.φ ((2 * c₀) • p)) with hω₂
  set Ut : Set E7 := (fun p : E7 => lam • p) ⁻¹' U with hUt
  set tt : E7 → E7 := fun p => lam⁻¹ • τ' (lam • p) with htt
  have hlamc : Continuous (fun p : E7 => lam • p) := continuous_const_smul lam
  have hUto : IsOpen Ut := hU.preimage hlamc
  have hUtb : Ut ⊆ ball 0 1 := by
    intro p hp
    have := hUb hp
    rw [mem_ball_zero_iff] at this ⊢
    rw [norm_smul, Real.norm_of_nonneg hl.le] at this
    nlinarith
  have httc : ContDiffOn ℝ ∞ tt Ut :=
    ((hτ.comp (contDiff_const_smul lam).contDiffOn (fun p hp => hp))).const_smul lam⁻¹
  have httm : Set.MapsTo tt Ut (ball 0 1) := by
    intro p hp
    have h := hmaps hp
    rw [mem_ball_zero_iff] at h ⊢
    show ‖lam⁻¹ • τ' (lam • p)‖ < 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_lt_iff₀ hl]
    linarith
  have heq1 : ∀ p ∈ Ut, pullAlt (fderiv ℝ tt p) (ω₂ (tt p)) = ω₁ p := by
    intro p hp
    have hz : lam • p ∈ U := hp
    have hτd : DifferentiableAt ℝ τ' (lam • p) :=
      (hτ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hw : τ' (lam • p) ∈ ball (0 : E7) (2 * c₀) := by
      have := hmaps hz
      rw [mem_ball_zero_iff] at this ⊢; linarith
    have hryd : MDifferentiableAt 𝓘₇ 𝓘₇ ry (τ' (lam • p)) :=
      (hy.smooth.contMDiffAt (isOpen_ball.mem_nhds hw)).mdifferentiableAt (by simp)
    have hev : rx =ᶠ[nhds (lam • p)] ry ∘ τ' :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => (heq w hw).symm
    have hch := chartReading_chain D.φ (lam • p) hev hryd hτd
    rw [atg_fderiv_resc hl.ne' hτd]
    have e1 : ω₁ p = lam ^ 3 • (D.ρ x)⁻¹ ^ 3 • pullAlt (fderiv ℝ τ' (lam • p))
        (chartReading ry D.φ (τ' (lam • p))) := by
      simp only [hω₁, hlamdef] at hch ⊢
      rw [hch]
    have e2 : ω₂ (tt p) = ((lam * t) ^ 3 * (D.ρ y)⁻¹ ^ 3) •
        chartReading ry D.φ (τ' (lam • p)) := by
      simp only [hω₂, htt, hlamdef]
      have hh : (2 * c₀) * (2 * c₀)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      rw [smul_smul, smul_smul, hh, one_smul]
    rw [e1, e2, atg_pull_smul, smul_smul]
    congr 1
    rw [htdef]
    field_simp
  have hmain := hC1 Ut ω₁ ω₂ tt hUto hUtb s1a s2a s1b s2b (fun p hp => s1c p hp) (fun p hp => s2c p hp)
    httc httm heq1
  have hp0 : lam⁻¹ • q ∈ Ut := by
    show lam • (lam⁻¹ • q) ∈ U
    rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]; exact hq
  have h0 := hmain j hj1 (by omega) _ hp0
  have hq' : lam • lam⁻¹ • q = q := by rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  have e3 : iteratedFDeriv ℝ j tt (lam⁻¹ • q) =
      lam⁻¹ • lam ^ j • iteratedFDeriv ℝ j τ' q := by
    have := atg_it_smul (inv_ne_zero hl.ne') (fun p => τ' (lam • p)) j (lam⁻¹ • q)
    rw [show tt = fun p => lam⁻¹ • τ' (lam • p) from rfl, this,
      iteratedFDeriv_comp_dilation lam hl τ' j (lam⁻¹ • q), hq']
  rw [e3, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hl.le, norm_pow,
    Real.norm_of_nonneg hl.le] at h0
  set T := ‖iteratedFDeriv ℝ j τ' q‖ with hT
  have hT0 : 0 ≤ T := norm_nonneg _
  have hli : 0 < lam⁻¹ := inv_pos.2 hl
  have e4 : T = lam * lam⁻¹ ^ j * (lam⁻¹ * (lam ^ j * T)) := by
    have h1 : lam⁻¹ ^ j * lam ^ j = 1 := by rw [← mul_pow, inv_mul_cancel₀ hl.ne', one_pow]
    calc T = (lam * lam⁻¹) * (lam⁻¹ ^ j * lam ^ j) * T := by
          rw [mul_inv_cancel₀ hl.ne', h1]; ring
      _ = _ := by ring
  have hj' : lam⁻¹ ^ j ≤ (1 + lam⁻¹) ^ 3 := by
    calc lam⁻¹ ^ j ≤ (1 + lam⁻¹) ^ j := by gcongr; linarith
      _ ≤ (1 + lam⁻¹) ^ 3 := pow_le_pow_right₀ (by linarith) hj3
  rw [e4]
  calc lam * lam⁻¹ ^ j * (lam⁻¹ * (lam ^ j * T)) ≤ lam * lam⁻¹ ^ j * max C1 0 := by
        gcongr
        exact h0.trans (le_max_left _ _)
    _ ≤ lam * (1 + lam⁻¹) ^ 3 * max C1 0 := by gcongr
    _ = _ := by ring

end Approx
end EinsteinSmallDiameter
