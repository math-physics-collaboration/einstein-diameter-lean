import EinsteinSmallDiameter.Existence.SolvInstL2FormsAux
import EinsteinSmallDiameter.Existence.ChartSystemAuxNat
import TauCeti.Analysis.InnerProductSpace.Comass
import EinsteinSmallDiameter.Existence.ThetaSmooth
open scoped Manifold ContDiff RealInnerProductSpace Topology
open Bundle TauCeti MeasureTheory Filter
set_option warn.classDefReducibility false
namespace EinsteinSmallDiameter
namespace Existence
namespace L2FormsAux

theorem altInnerK_eq (k : ℕ) (η ζ : Alt k) :
    altInnerK k η ζ = TauCeti.alternatingFormInner E7 k η ζ := by
  rw [G2.inner_expand]
  unfold altInnerK G2.ecoef
  rw [one_div]

theorem altInnerK_bounds (k : ℕ) (η : Alt k) :
    ‖η‖ ^ 2 ≤ altInnerK k η η ∧ altInnerK k η η ≤ ((Nat.choose 7 k : ℕ) : ℝ) * ‖η‖ ^ 2 := by
  rw [altInnerK_eq]
  have h1 := ContinuousAlternatingMap.norm_le_sqrt_alternatingFormInner_self η
  have h2 := ContinuousAlternatingMap.sqrt_alternatingFormInner_self_le η
  have h0 := alternatingFormInner_self_nonneg (V := E7) (k := k) η
  have hfr : Module.finrank ℝ E7 = 7 := by unfold E7; exact finrank_euclideanSpace_fin
  rw [hfr] at h2
  constructor
  · calc ‖η‖ ^ 2 ≤ (√(alternatingFormInner E7 k η η)) ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt h0
  · calc alternatingFormInner E7 k η η = (√(alternatingFormInner E7 k η η)) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ (√((Nat.choose 7 k : ℕ) : ℝ) * ‖η‖) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem altInnerK_pull_isometry {k : ℕ} (A : E7 ≃L[ℝ] E7) (hA : ∀ v, ‖A v‖ = ‖v‖) (η ζ : Alt k) :
    altInnerK k (pullAlt (A : E7 →L[ℝ] E7) η) (pullAlt (A : E7 →L[ℝ] E7) ζ) = altInnerK k η ζ := by
  rw [altInnerK_eq, altInnerK_eq]; exact csn_formInner_pullAlt A hA η ζ

theorem innerKφ_pull_std {k : ℕ} (A : E7 ≃L[ℝ] E7) (η ζ : Alt k) :
    innerKφ (pullAlt (A : E7 →L[ℝ] E7) stdPhi) η ζ =
      altInnerK k (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η)
        (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ) :=
  csn_in_eq (altInnerK k)
    (fun U hU x y => altInnerK_pull_isometry U (norm_apply_of_pullAlt_phi0 U hU) x y) A η ζ

/-- Equivariance of the `g_om`-inner product of `k`-forms. -/
theorem innerKφ_pull {k : ℕ} {om : Alt 3} (hom : IsPositive om) (B : E7 ≃L[ℝ] E7) (η ζ : Alt k) :
    innerKφ (pullAlt (B : E7 →L[ℝ] E7) om) (pullAlt (B : E7 →L[ℝ] E7) η)
      (pullAlt (B : E7 →L[ℝ] E7) ζ) = innerKφ om η ζ := by
  obtain ⟨A, rfl⟩ := hom
  have h1 : pullAlt (B : E7 →L[ℝ] E7) (pullAlt (A : E7 →L[ℝ] E7) stdPhi) =
      pullAlt (((B.trans A : E7 ≃L[ℝ] E7)) : E7 →L[ℝ] E7) stdPhi := by
    rw [← pullAlt_comp]; rfl
  have h2 : ∀ θ : Alt k, pullAlt ((((B.trans A).symm : E7 ≃L[ℝ] E7)) : E7 →L[ℝ] E7)
      (pullAlt (B : E7 →L[ℝ] E7) θ) = pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) θ := by
    intro θ
    rw [← pullAlt_comp]
    congr 1
    ext v; simp
  rw [h1, innerKφ_pull_std, innerKφ_pull_std, h2, h2]

theorem innerKφ_nonneg {k : ℕ} (om : Alt 3) (η : Alt k) : 0 ≤ innerKφ om η η := by
  unfold innerKφ
  rw [altInnerK_eq]; exact alternatingFormInner_self_nonneg _

theorem innerKφ_bounds {k : ℕ} (om : Alt 3) (η : Alt k) :
    formNorm om η ^ 2 ≤ innerKφ om η η ∧
      innerKφ om η η ≤ ((Nat.choose 7 k : ℕ) : ℝ) * formNorm om η ^ 2 := by
  unfold innerKφ formNorm
  exact altInnerK_bounds k _

theorem continuousAt_pullAlt_pair {X : Type*} [TopologicalSpace X] {k : ℕ}
    {B : X → E7 →L[ℝ] E7} {η : X → Alt k} {x₀ : X} (hB : ContinuousAt B x₀)
    (hη : ContinuousAt η x₀) :
    ContinuousAt (fun x => pullAlt (B x) (η x)) x₀ := by
  have h := (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := E7) (F := E7) (G := ℝ) (ι := Fin k)).continuousAt.comp hB
  exact h.clm_apply hη

theorem continuous_pullAlt_pair {X : Type*} [TopologicalSpace X] {k : ℕ}
    {B : X → E7 →L[ℝ] E7} {η : X → Alt k} (hB : Continuous B) (hη : Continuous η) :
    Continuous fun x => pullAlt (B x) (η x) :=
  continuous_iff_continuousAt.2 fun _ =>
    continuousAt_pullAlt_pair hB.continuousAt hη.continuousAt

theorem continuous_altInnerK {X : Type*} [TopologicalSpace X] {k : ℕ}
    {η ζ : X → Alt k} (hη : Continuous η) (hζ : Continuous ζ) :
    Continuous fun x => altInnerK k (η x) (ζ x) := by
  unfold altInnerK
  refine continuous_const.mul (continuous_finsetSum _ fun f _ => ?_)
  exact ((continuous_eval_const _).comp hη).mul ((continuous_eval_const _).comp hζ)

/-- The `g_ω`-inner product of `k`-forms is continuous in a continuous family of positive
3-forms and continuous families of `k`-forms. -/
theorem continuous_innerKφ {X : Type*} [TopologicalSpace X] {k : ℕ} {om : X → Alt 3}
    (hom : Continuous om) (hpos : ∀ x, IsPositive (om x)) {η ζ : X → Alt k}
    (hη : Continuous η) (hζ : Continuous ζ) :
    Continuous fun x => innerKφ (om x) (η x) (ζ x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨U, hU, F, hF, hFw⟩ := exists_local_frame (hpos x₀)
  have hV : om ⁻¹' U ∈ 𝓝 x₀ := hom.continuousAt.preimage_mem_nhds hU
  obtain ⟨A₀, hA₀, -⟩ := hFw _ (mem_of_mem_nhds hU)
  have hG : ContinuousAt (fun x => F (om x)) x₀ :=
    ((hF.contDiffAt hU).continuousAt).comp hom.continuousAt
  have hinv : ContinuousAt (fun x => (F (om x)).inverse) x₀ := by
    have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (F (om x₀)) := by
      rw [← hA₀]; exact contDiffAt_map_inverse A₀
    exact ContinuousAt.comp (f := fun x => F (om x)) (g := ContinuousLinearMap.inverse) h1.continuousAt hG
  have h2 : ContinuousAt (fun x => altInnerK k (pullAlt ((F (om x)).inverse) (η x))
      (pullAlt ((F (om x)).inverse) (ζ x))) x₀ := by
    have hc : Continuous (fun p : Alt k × Alt k => altInnerK k p.1 p.2) :=
      continuous_altInnerK continuous_fst continuous_snd
    have hp : ContinuousAt (fun x => (pullAlt ((F (om x)).inverse) (η x),
        pullAlt ((F (om x)).inverse) (ζ x))) x₀ :=
      (continuousAt_pullAlt_pair hinv hη.continuousAt).prodMk
        (continuousAt_pullAlt_pair hinv hζ.continuousAt)
    exact ContinuousAt.comp (g := fun p : Alt k × Alt k => altInnerK k p.1 p.2)
      (f := fun x => (pullAlt ((F (om x)).inverse) (η x), pullAlt ((F (om x)).inverse) (ζ x)))
      hc.continuousAt hp
  refine h2.congr ?_
  filter_upwards [hV] with x hx
  obtain ⟨A, hA, hom'⟩ := hFw _ hx
  have hinvA : (F (om x)).inverse = ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) := by
    rw [← hA]; exact ContinuousLinearMap.inverse_equiv A
  show altInnerK k (pullAlt ((F (om x)).inverse) (η x)) (pullAlt ((F (om x)).inverse) (ζ x)) =
    innerKφ (om x) (η x) (ζ x)
  rw [hinvA]
  have := innerKφ_pull_std A (η x) (ζ x)
  rw [← hom'] at this
  exact this.symm

theorem formNorm_pos {k : ℕ} {om : Alt 3} (_hom : IsPositive om) {ξ : Alt k} (hξ : ξ ≠ 0) :
    0 < formNorm om ξ := by
  unfold formNorm
  refine norm_pos_iff.2 fun h => hξ ?_
  have := pullAlt_pullAlt_symm (frame om : E7 ≃L[ℝ] E7) ξ
  rw [h] at this
  rw [← this]
  ext v; simp [pullAlt]

theorem innerKφ_pos {k : ℕ} {om : Alt 3} (hom : IsPositive om) {ξ : Alt k} (hξ : ξ ≠ 0) :
    0 < innerKφ om ξ ξ :=
  lt_of_lt_of_le (pow_pos (formNorm_pos hom hξ) 2) (innerKφ_bounds om ξ).1

theorem innerKφ_zero {k : ℕ} (w : Alt 3) : innerKφ w (0 : Alt k) 0 = 0 := by
  have := innerKφ_smul_left w 0 (0 : Alt k) 0
  simpa using this

theorem innerKφ_smul_smul {k : ℕ} (w : Alt 3) (r : ℝ) (η : Alt k) :
    innerKφ w (r • η) (r • η) = r ^ 2 * innerKφ w η η := by
  rw [innerKφ_smul_left, innerKφ_smul_right]; ring

/-- Uniform two-sided bounds of `⟨ξ,ξ⟩_{g_ω}` by `‖ξ‖²` over a compact set of positive forms
depending continuously on a parameter. -/
theorem exists_innerKφ_bounds {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {om : X → Alt 3} (hom : ContinuousOn om K) (hpos : ∀ x ∈ K, IsPositive (om x)) (k : ℕ) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x ∈ K, ∀ ξ : Alt k,
      m * ‖ξ‖ ^ 2 ≤ innerKφ (om x) ξ ξ ∧ innerKφ (om x) ξ ξ ≤ M * ‖ξ‖ ^ 2 := by
  have hS : IsCompact (K ×ˢ Metric.sphere (0 : Alt k) 1) := hK.prod (isCompact_sphere _ _)
  let f : X × Alt k → ℝ := fun p => innerKφ (om p.1) p.2 p.2
  have hf : ContinuousOn f (K ×ˢ Metric.sphere (0 : Alt k) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun p : ↥(K ×ˢ Metric.sphere (0 : Alt k) 1) => om p.1.1 :=
      (hom.mono (fun x hx => hx)).comp_continuous (continuous_fst.comp continuous_subtypeVal)
        (fun p => p.2.1)
    exact continuous_innerKφ h1 (fun p => hpos _ p.2.1)
      (continuous_snd.comp continuous_subtypeVal) (continuous_snd.comp continuous_subtypeVal)
  by_cases hne : (K ×ˢ Metric.sphere (0 : Alt k) 1).Nonempty
  · obtain ⟨p₁, hp₁, hmin⟩ := hS.exists_isMinOn hne hf
    obtain ⟨p₂, hp₂, hmax⟩ := hS.exists_isMaxOn hne hf
    have hne0 : ∀ p ∈ K ×ˢ Metric.sphere (0 : Alt k) 1, p.2 ≠ 0 := fun p hp h => by
      have := hp.2; rw [h] at this; simp at this
    have hm : 0 < f p₁ := innerKφ_pos (hpos _ hp₁.1) (hne0 _ hp₁)
    refine ⟨f p₁, f p₂, hm, lt_of_lt_of_le hm (isMinOn_iff.1 hmin _ hp₂), ?_⟩
    intro x hx ξ
    by_cases hξ : ξ = 0
    · subst hξ; simp [innerKφ_zero]
    · have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
      have hu : (‖ξ‖⁻¹ • ξ) ∈ Metric.sphere (0 : Alt k) 1 := by
        simp [norm_smul, hn.ne']
      have e : innerKφ (om x) ξ ξ = ‖ξ‖ ^ 2 * f (x, ‖ξ‖⁻¹ • ξ) := by
        show _ = ‖ξ‖ ^ 2 * innerKφ (om x) (‖ξ‖⁻¹ • ξ) (‖ξ‖⁻¹ • ξ)
        rw [innerKφ_smul_smul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne']; simp
      rw [e]
      have hmem : (x, ‖ξ‖⁻¹ • ξ) ∈ K ×ˢ Metric.sphere (0 : Alt k) 1 := ⟨hx, hu⟩
      constructor
      · have := isMinOn_iff.1 hmin _ hmem; nlinarith [sq_nonneg ‖ξ‖]
      · have := isMaxOn_iff.1 hmax _ hmem; nlinarith [sq_nonneg ‖ξ‖]
  · refine ⟨1, 1, one_pos, one_pos, fun x hx ξ => ?_⟩
    by_cases hξ : ξ = 0
    · subst hξ; simp [innerKφ_zero]
    · exfalso
      exact hne ⟨(x, ‖ξ‖⁻¹ • ξ), hx, by simp [norm_smul, (norm_pos_iff.2 hξ).ne']⟩

end L2FormsAux
end Existence
end EinsteinSmallDiameter
