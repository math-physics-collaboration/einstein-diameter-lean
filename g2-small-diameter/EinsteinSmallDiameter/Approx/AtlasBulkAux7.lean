import EinsteinSmallDiameter.Approx.AtlasBulkAux6

/-!
# Bulk atlas, auxiliary 7: the local cover of a neighbourhood by horizontal flows

For `p₀` with `R < r_min(π p₀)`: the map `X ↦ toE6 (π (hFlow X p₀))` has the invertible derivative
`ξ ↦ Σ ξ_a E_a(π p₀)` at `0` (the frame is dual to the coframe, `eLin_frameVec`), hence (inverse function theorem) its image of
a neighbourhood of `0` is a neighbourhood of `toE6 (π p₀)`; points over it are `rot_ψ (hFlow X p₀)` (`fibre_orbit`).
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem abx_hLift_zero (I : ConstructionInput) (p : BulkCover I.D) : hLift I 0 p = 0 := by
  have := abx_hLift_smul I 0 0 p
  simpa using this

theorem abx_hFlow_zero (I : ConstructionInput) (p : BulkCover I.D) : hFlow I 0 p = p := by
  rw [abx_hFlow_eq]
  have hv := abx_hVec_smooth1 I 0
  have := TauCeti.flowOf_eq_of_isMIntegralCurve hv (γ := fun _ => p)
    (isMIntegralCurve_const (by show hLift I 0 p = 0; exact abx_hLift_zero I p)) 1
  simpa using this

/-- The base map of the horizontal flow from `p₀`. -/
noncomputable def abxF0 (I : ConstructionInput) (p₀ : BulkCover I.D) (X : E6) : E6 :=
  toE6 (bulkProj I.D (hFlow I X p₀))

theorem abx_F0_zero (I : ConstructionInput) (p₀ : BulkCover I.D) :
    abxF0 I p₀ 0 = toE6 (bulkProj I.D p₀) := by
  unfold abxF0; rw [abx_hFlow_zero]

theorem abx_dom_zero (I : ConstructionInput) (p₀ : BulkCover I.D)
    (hR : I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p₀)) :
    ((1 : ℝ), p₀) ∈ TauCeti.flowDomain (hVec I (0 : E6)) := by
  refine abx_flowDomain I 0 p₀ ?_ ?_
  · simpa using hR
  · simp [abx_mt_nonneg]

theorem abx_F0_contDiffAt (I : ConstructionInput) (p₀ : BulkCover I.D)
    (hR : I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p₀)) :
    ContDiffAt ℝ ∞ (abxF0 I p₀) 0 := by
  have h := abx_hFlow_smoothAt I 0 p₀ (abx_dom_zero I p₀ hR)
  have h1 : ContMDiffAt 𝓘(ℝ, E6) (𝓘(ℝ, E6).prod 𝓘₇) ∞ (fun X : E6 => (X, p₀)) 0 :=
    contMDiffAt_id.prodMk contMDiffAt_const
  have h2 : ContMDiffAt 𝓘(ℝ, E6) 𝓘₇ ∞ (fun X : E6 => hFlow I X p₀) 0 :=
    ContMDiffAt.comp (g := fun z : E6 × BulkCover I.D => hFlow I z.1 z.2) (f := fun X : E6 => (X, p₀)) (0 : E6) h h1
  have h3 : ContMDiff 𝓘₇ 𝓘(ℝ, E6) ∞ (fun q : BulkCover I.D => toE6 (bulkProj I.D q)) :=
    contMDiff_toE6.comp (BulkTorsion.bt_bulkProj_smooth I.D)
  exact (contMDiffAt_iff_contDiffAt).1 ((h3 _).comp (0 : E6) h2)

theorem abx_F0_fderiv (I : ConstructionInput) (p₀ : BulkCover I.D)
    (hR : I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p₀)) (ξ : E6) :
    fderiv ℝ (abxF0 I p₀) 0 ξ = ∑ a : Fin 6, ξ a • frameVec I.P (bulkProj I.D p₀) a := by
  have hcd := abx_F0_contDiffAt I p₀ hR
  have hf : HasFDerivAt (abxF0 I p₀) (fderiv ℝ (abxF0 I p₀) 0) 0 :=
    (hcd.differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => abxF0 I p₀ (s • ξ)) (fderiv ℝ (abxF0 I p₀) 0 ξ) 0 := by
    have hl : HasDerivAt (fun s : ℝ => s • ξ) ξ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ
    have hf' : HasFDerivAt (abxF0 I p₀) (fderiv ℝ (abxF0 I p₀) 0) ((fun s : ℝ => s • ξ) 0) := by
      simpa using hf
    exact hf'.comp_hasDerivAt (0 : ℝ) hl
  have hv := abx_hVec_smooth1 I ξ
  set J : Set ℝ := {τ | (τ, p₀) ∈ TauCeti.flowDomain (hVec I ξ)} with hJdef
  have hJo : IsOpen J :=
    (TauCeti.isOpen_flowDomain hv).preimage (Continuous.prodMk_left p₀)
  have h0J : (0 : ℝ) ∈ J := TauCeti.mem_flowDomain_zero hv p₀
  have hcurve : IsMIntegralCurveOn (I := 𝓘₇) (fun s => TauCeti.flowOf (hVec I ξ) s p₀)
      (fun q => (hLift I ξ q : TangentSpace 𝓘₇ q)) J := TauCeti.isMIntegralCurveOn_flowOf hv p₀
  have h2 := abx_u_hasDerivAt I ξ hJo hcurve h0J
  rw [TauCeti.flowOf_zero] at h2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJo 0 h0J
  have h3 : (fun s : ℝ => abxF0 I p₀ (s • ξ)) =ᶠ[𝓝 0]
      (fun s => toE6 (bulkProj I.D (TauCeti.flowOf (hVec I ξ) s p₀))) := by
    have hm : {s : ℝ | |s| * 2 < ε} ∈ 𝓝 (0 : ℝ) := by
      have : IsOpen {s : ℝ | |s| * 2 < ε} :=
        isOpen_lt (continuous_abs.mul continuous_const) continuous_const
      exact this.mem_nhds (by simpa using hε)
    filter_upwards [hm] with s hs
    unfold abxF0
    rw [abx_hFlow_scale I ξ p₀ (ε := ε) (fun τ hτ => hball (by simpa using hτ)) hs]
  exact h1.unique (h2.congr_of_eventuallyEq h3)

theorem abx_F0_nhds (I : ConstructionInput) (p₀ : BulkCover I.D)
    (hR : I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p₀)) {U : Set E6} (hU : U ∈ 𝓝 (0 : E6)) :
    abxF0 I p₀ '' U ∈ 𝓝 (toE6 (bulkProj I.D p₀)) := by
  have hcd := abx_F0_contDiffAt I p₀ hR
  have hs : HasStrictFDerivAt (abxF0 I p₀) (fderiv ℝ (abxF0 I p₀) 0) 0 :=
    hcd.hasStrictFDerivAt_fderiv (by simp)
  set L := fderiv ℝ (abxF0 I p₀) 0 with hL
  have hinj : Function.Injective (L : E6 →ₗ[ℝ] E6) := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    have hξ' : L ξ = 0 := hξ
    rw [abx_F0_fderiv I p₀ hR] at hξ'
    ext i
    have := congrArg (eLin I.P (bulkProj I.D p₀) i) hξ'
    rw [map_sum, map_zero] at this
    simpa [eLin_frameVec] using this
  have hsurj : Function.Surjective (L : E6 →ₗ[ℝ] E6) := LinearMap.surjective_of_injective hinj
  let e : E6 ≃L[ℝ] E6 := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj)
  have hs' : HasStrictFDerivAt (abxF0 I p₀) (e : E6 →L[ℝ] E6) 0 := by
    have : (e : E6 →L[ℝ] E6) = L := rfl
    rw [this]; exact hs
  have hmap := hs'.map_nhds_eq_of_equiv
  rw [abx_F0_zero] at hmap
  rw [← hmap]
  exact image_mem_map hU

theorem abx_rotB_periodic (I : ConstructionInput) (p : BulkCover I.D) :
    Function.Periodic (fun t => rotB I t p) (2 * Real.pi) := by
  intro t
  refine Subtype.ext ?_
  show I.D.rot (t + 2 * Real.pi) p.1 = I.D.rot t p.1
  rw [I.D.rot_add, I.D.rot_two_pi]

/-- **Local cover.** If `R < r_min(π p₀)`, then for every `δ > 0` the points of a neighbourhood of `p₀` are
`rot_ψ (hFlow X p₀)` with `‖X‖ < δ`, `ψ ∈ [0, 2π]`. -/
theorem abx_local_cover (I : ConstructionInput) (p₀ : BulkCover I.D)
    (hR : I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p₀)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U ∈ 𝓝 p₀, ∀ p' ∈ U, ∃ X : E6, ‖X‖ < δ ∧ ∃ ψ ∈ Icc 0 (2 * Real.pi),
      p' = rotB I ψ (hFlow I X p₀) := by
  have hn : abxF0 I p₀ '' Metric.ball (0 : E6) δ ∈ 𝓝 (toE6 (bulkProj I.D p₀)) :=
    abx_F0_nhds I p₀ hR (Metric.ball_mem_nhds _ hδ)
  have hc : Continuous (fun p : BulkCover I.D => toE6 (bulkProj I.D p)) :=
    contMDiff_toE6.continuous.comp (BulkTorsion.bt_bulkProj_smooth I.D).continuous
  refine ⟨(fun p : BulkCover I.D => toE6 (bulkProj I.D p)) ⁻¹' (abxF0 I p₀ '' Metric.ball (0 : E6) δ),
    hc.continuousAt.preimage_mem_nhds hn, fun p' hp' => ?_⟩
  obtain ⟨X, hX, hXe⟩ := hp'
  refine ⟨X, by simpa using hX, ?_⟩
  have hproj : bulkProj I.D (hFlow I X p₀) = bulkProj I.D p' := toE6.injective hXe
  have hpr : I.D.proj (hFlow I X p₀).1 = I.D.proj p'.1 := Subtype.ext hproj
  obtain ⟨t, ht⟩ := I.D.fibre_orbit _ _ hpr
  have hp'eq : p' = rotB I t (hFlow I X p₀) := Subtype.ext ht
  have hpi := Real.pi_pos
  set n : ℤ := ⌊t / (2 * Real.pi)⌋ with hn
  have h1 := Int.floor_le (t / (2 * Real.pi))
  have h2 := Int.lt_floor_add_one (t / (2 * Real.pi))
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  refine ⟨t - n * (2 * Real.pi), ⟨by linarith, by linarith⟩, ?_⟩
  rw [hp'eq]
  exact ((abx_rotB_periodic I (hFlow I X p₀)).sub_int_mul_eq n).symm

end Approx
end EinsteinSmallDiameter
