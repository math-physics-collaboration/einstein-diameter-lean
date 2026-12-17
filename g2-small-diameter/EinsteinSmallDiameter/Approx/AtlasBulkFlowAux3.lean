import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux2

/-!
# Bulk atlas, flow auxiliary 3: the coframe readings `Φ^*eᵃ`

For a chart `Φ` of the bulk cover whose base `toE6 ∘ π ∘ Φ` agrees on an open set with a differentiable map `G`, the reading of
`coframeCover i` in `Φ` is `ξ ↦ eLin P (π Φ p) i (D G_p ξ)` (`abx_coframe_reading`); for `G = abxBase` it is the explicit
affine expression `abxE` in the chart vector (exponential gauge).
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `projD` of the differential of a chart whose base agrees with `G` on an open set. -/
theorem abx_projD_chart (I : ConstructionInput) (Φ : E7 → BulkCover I.D) {U : Set E7} (hΦ : ∀ p ∈ U, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ p)
    (hU : IsOpen U) (G : E7 → E6) (hG : ∀ p ∈ U, toE6 (bulkProj I.D (Φ p)) = G p)
    {p : E7} (hp : p ∈ U) (hGd : DifferentiableAt ℝ G p) (ξ : E7) :
    projD I (Φ p) (mfderiv 𝓘₇ 𝓘₇ Φ p ξ) = fderiv ℝ G p ξ := by
  ext i
  have h1 : ContMDiff 𝓘₇ 𝓘(ℝ, E6) ∞ (fun q : BulkCover I.D => toE6 (bulkProj I.D q)) :=
    contMDiff_toE6.comp (bt_bulkProj_smooth I.D)
  have h2 : ContMDiff 𝓘(ℝ, E6) 𝓘(ℝ, ℝ) ∞ (fun z : E6 => z i) :=
    (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).contDiff.contMDiff
  have hg : MDifferentiableAt 𝓘₇ 𝓘(ℝ, ℝ) (fun q : BulkCover I.D => toE6 (bulkProj I.D q) i) (Φ p) :=
    (h2.comp h1 (Φ p)).mdifferentiableAt (by simp)
  have hΦd : MDifferentiableAt 𝓘₇ 𝓘₇ Φ p := (hΦ p hp).mdifferentiableAt (by simp)
  have hc := congrArg (fun L => L ξ)
    (mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘(ℝ, ℝ)) p hg hΦd)
  refine (abx_coord_mfderiv I (Φ p) _ i).symm.trans (hc.symm.trans ?_)
  have hev : ((fun q : BulkCover I.D => toE6 (bulkProj I.D q) i) ∘ Φ) =ᶠ[nhds p] (fun p' => G p' i) := by
    filter_upwards [hU.mem_nhds hp] with p' hp'
    show toE6 (bulkProj I.D (Φ p')) i = G p' i
    rw [hG p' hp']
  have h3 : mfderiv 𝓘₇ 𝓘(ℝ, ℝ) ((fun q : BulkCover I.D => toE6 (bulkProj I.D q) i) ∘ Φ) p =
      mfderiv 𝓘₇ 𝓘(ℝ, ℝ) (fun p' => G p' i) p := hev.mfderiv_eq
  refine (congrArg (fun L => L ξ) h3).trans ?_
  have : fderiv ℝ (fun p' => G p' i) p = (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).comp (fderiv ℝ G p) :=
    ((EuclideanSpace.proj i : E6 →L[ℝ] ℝ).hasFDerivAt.comp p hGd.hasFDerivAt).fderiv
  rw [mfderiv_eq_fderiv, this]
  rfl

/-- **Coframe reading.** `Φ^*eᵃ_p (ξ) = eᵃ_{π Φ p}(D G_p ξ)`. -/
theorem abx_coframe_reading (I : ConstructionInput) (Φ : E7 → BulkCover I.D) {U : Set E7} (hΦ : ∀ p ∈ U, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ p)
    (hU : IsOpen U) (G : E7 → E6) (hG : ∀ p ∈ U, toE6 (bulkProj I.D (Φ p)) = G p)
    {p : E7} (hp : p ∈ U) (hGd : DifferentiableAt ℝ G p) (i : Fin 6) (ξ : E7) :
    chartReading Φ (coframeCover I.D i) p ![ξ] =
      eLin I.P (toE6.symm (G p)) i (fderiv ℝ G p ξ) := by
  have h := covAlt_succ I (Φ p) i (mfderiv 𝓘₇ 𝓘₇ Φ p ξ)
  rw [abx_projD_chart I Φ hΦ hU G hG hp hGd ξ] at h
  have e1 : chartReading Φ (coframeCover I.D i) p ![ξ] = covAlt I (Φ p) i.succ ![mfderiv 𝓘₇ 𝓘₇ Φ p ξ] := by
    show (coframeCover I.D i (Φ p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ p) ![ξ] = _
    rfl
  rw [e1, h]
  have : bulkProj I.D (Φ p) = toE6.symm (G p) := by rw [← hG p hp]; simp
  rw [this]

/-- Reading of `eᵃ` in a chart whose base is `abxBase`: the explicit coframe readings `abxE` (exponential gauge). -/
theorem abx_coframe_reading_base (I : ConstructionInput) (Φ : E7 → BulkCover I.D) {U : Set E7} (hΦ : ∀ p ∈ U, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ p)
    (hU : IsOpen U) (s : ℝ) (u : E6)
    (hG : ∀ p ∈ U, toE6 (bulkProj I.D (Φ p)) = abxBase I.P s u p) {p : E7} (hp : p ∈ U) (i : Fin 6) (ξ : E7) :
    chartReading Φ (coframeCover I.D i) p ![ξ] = abxE I.P (s • v16 p) (s • v16 ξ) i := by
  rw [abx_coframe_reading I Φ hΦ hU _ hG hp (abx_base_hasFDerivAt I.P s u p).1 i ξ,
    abx_base_coframe]


/-! ### Hölder norm of an affine map -/

/-- All derivatives of order `≥ 2` of an affine map vanish. -/
theorem abx_affine_iter_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : V) (L : E7 →L[ℝ] V)
    (m : ℕ) (x : E7) : iteratedFDeriv ℝ (m + 2) (fun p : E7 => c + L p) x = 0 := by
  have e : iteratedFDeriv ℝ (m + 1 + 1) (fun p : E7 => c + L p) x =
      ((continuousMultilinearCurryRightEquiv' ℝ (m + 1) E7 V).symm ∘
        iteratedFDeriv ℝ (m + 1) fun y => fderiv ℝ (fun p : E7 => c + L p) y) x := iteratedFDeriv_succ_eq_comp_right
  have hf : (fun y => fderiv ℝ (fun p : E7 => c + L p) y) = fun _ => L := by
    funext y
    have : HasFDerivAt (fun p : E7 => c + L p) L y := L.hasFDerivAt.const_add c
    exact this.fderiv
  show iteratedFDeriv ℝ (m + 1 + 1) (fun p : E7 => c + L p) x = 0
  rw [e, hf, iteratedFDeriv_succ_const]
  exact (continuousMultilinearCurryRightEquiv' ℝ (m + 1) E7 V).symm.map_zero

/-- **`C^{k,0}` norm of an affine map on a ball.** -/
theorem abx_holder_affine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : V) (L : E7 →L[ℝ] V)
    {S : Set E7} {r : ℝ} (hr : 0 ≤ r) (hS : ∀ x ∈ S, ‖x‖ ≤ r) (m : ℕ) :
    holderENormOn (m + 2) 0 S (fun p : E7 => c + L p) ≤ ENNReal.ofReal (‖c‖ + ‖L‖ * r + ‖L‖) := by
  unfold holderENormOn
  have hz : ∀ j : ℕ, (⨆ x ∈ S, ‖iteratedFDeriv ℝ (j + 2) (fun p : E7 => c + L p) x‖ₑ) = 0 := by
    intro j
    refine le_antisymm (iSup₂_le fun x _ => ?_) zero_le
    rw [abx_affine_iter_zero, ← ofReal_norm, norm_zero]; simp
  have hh : eHolderNorm 0 (S.domRestrict (iteratedFDeriv ℝ (m + 2) (fun p : E7 => c + L p))) = 0 := by
    have : iteratedFDeriv ℝ (m + 2) (fun p : E7 => c + L p) = 0 := funext fun x => abx_affine_iter_zero c L m x
    rw [this]
    exact eHolderNorm_zero _ _
  rw [hh, add_zero, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [hz, Finset.sum_const_zero, zero_add]
  have h0 : (⨆ x ∈ S, ‖iteratedFDeriv ℝ 0 (fun p : E7 => c + L p) x‖ₑ) ≤ ENNReal.ofReal (‖c‖ + ‖L‖ * r) := by
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm, norm_iteratedFDeriv_zero]
    refine ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans ?_)
    have := (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hS x hx) (norm_nonneg L))
    linarith
  have h1 : (⨆ x ∈ S, ‖iteratedFDeriv ℝ 1 (fun p : E7 => c + L p) x‖ₑ) ≤ ENNReal.ofReal ‖L‖ := by
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm, norm_iteratedFDeriv_one]
    have : fderiv ℝ (fun p : E7 => c + L p) x = L := (L.hasFDerivAt.const_add c).fderiv
    rw [this]
  have hLr : 0 ≤ ‖L‖ * r := mul_nonneg (norm_nonneg _) hr
  have h01 := add_le_add h0 h1
  rw [zero_add, add_comm]
  refine h01.trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (norm_nonneg _)]

/-! ### The explicit coframe readings are affine in the chart vector -/

/-- The quadratic part of `abxE`: `abxE P w η i = η i + m̃ · abxBx i w η`. -/
noncomputable def abxBx (i : Fin 6) (w η : E6) : ℝ :=
  ![w 2 * η 1 - w 1 * η 2 + w 4 * η 3 - w 3 * η 4, 0, 0, 0, 0,
    w 3 * η 2 - w 2 * η 3 + w 4 * η 1 - w 1 * η 4] i

theorem abx_E_eq_Bx (P : Params) (w η : E6) (i : Fin 6) :
    abxE P w η i = η i + Scales.mt P * abxBx i w η := by
  fin_cases i <;> simp [abxE, abxBx]

theorem abxBx_bound (i : Fin 6) (w η : E6) : |abxBx i w η| ≤ 4 * ‖w‖ * ‖η‖ := by
  have hw : ∀ j : Fin 6, |w j| ≤ ‖w‖ := fun j => by simpa using PiLp.norm_apply_le w j
  have he : ∀ j : Fin 6, |η j| ≤ ‖η‖ := fun j => by simpa using PiLp.norm_apply_le η j
  have key : ∀ j k : Fin 6, |w j * η k| ≤ ‖w‖ * ‖η‖ := fun j k => by
    rw [abs_mul]; exact mul_le_mul (hw j) (he k) (abs_nonneg _) (norm_nonneg _)
  have n0 := norm_nonneg w
  have n1 := norm_nonneg η
  have k1 := key 2 1
  have k2 := key 1 2
  have k3 := key 4 3
  have k4 := key 3 4
  have k5 := key 3 2
  have k6 := key 2 3
  have k7 := key 4 1
  have k8 := key 1 4
  rw [abs_le] at k1 k2 k3 k4 k5 k6 k7 k8
  fin_cases i
  · simp only [abxBx]
    show |w 2 * η 1 - w 1 * η 2 + w 4 * η 3 - w 3 * η 4| ≤ _
    rw [abs_le]; constructor <;> nlinarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]
  all_goals first
    | (simp only [abxBx]; show |(0 : ℝ)| ≤ _; simp; positivity)
    | skip
  · simp only [abxBx]
    show |w 3 * η 2 - w 2 * η 3 + w 4 * η 1 - w 1 * η 4| ≤ _
    rw [abs_le]; constructor <;> nlinarith [k5.1, k5.2, k6.1, k6.2, k7.1, k7.2, k8.1, k8.2]

/-- `abxBx i` as a continuous bilinear map. -/
noncomputable def abxBxL (i : Fin 6) : E6 →L[ℝ] E6 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (abxBx i)
      (fun a b c => by unfold abxBx; fin_cases i <;> simp <;> ring)
      (fun c a b => by unfold abxBx; fin_cases i <;> simp <;> ring)
      (fun a b c => by unfold abxBx; fin_cases i <;> simp <;> ring)
      (fun c a b => by unfold abxBx; fin_cases i <;> simp <;> ring)) 4
    (fun w η => by
      show ‖abxBx i w η‖ ≤ _
      rw [Real.norm_eq_abs]; exact abxBx_bound i w η)

theorem abxBxL_apply (i : Fin 6) (w η : E6) : abxBxL i w η = abxBx i w η := rfl

theorem abxBxL_norm (i : Fin 6) : ‖abxBxL i‖ ≤ 4 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => by
      show ‖abxBx i w η‖ ≤ 4 * ‖w‖ * ‖η‖
      rw [Real.norm_eq_abs]; exact abxBx_bound i w η

/-- The coordinate functional `ξ ↦ κ s · (v16 ξ)ᵢ`. -/
noncomputable def abxCE (κ s : ℝ) (i : Fin 6) : E7 →L[ℝ] ℝ :=
  (κ * s) • (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).comp abxV16

/-- The quadratic part `p ↦ (ξ ↦ κ m̃ s² abxBx i (v16 p) (v16 ξ))`, as a continuous bilinear map. -/
noncomputable def abxTE (P : Params) (κ s : ℝ) (i : Fin 6) : E7 →L[ℝ] E7 →L[ℝ] ℝ :=
  (κ * Scales.mt P * s * s) • (abxBxL i).bilinearComp abxV16 abxV16

theorem abx_E_affine (P : Params) (κ s : ℝ) (i : Fin 6) (p ξ : E7) :
    κ * abxE P (s • v16 p) (s • v16 ξ) i = abxCE κ s i ξ + abxTE P κ s i p ξ := by
  rw [abx_E_eq_Bx]
  have h : abxBx i (s • v16 p) (s • v16 ξ) = s * s * abxBx i (v16 p) (v16 ξ) := by
    simp only [← abxBxL_apply, map_smul, smul_apply, smul_eq_mul]
    ring
  rw [h]
  simp only [abxCE, abxTE, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.bilinearComp_apply, abxV16_apply, smul_eq_mul, abxBxL_apply]
  simp only [PiLp.smul_apply, smul_eq_mul]
  have : (EuclideanSpace.proj i : E6 →L[ℝ] ℝ) (v16 ξ) = v16 ξ i := rfl
  rw [this]
  ring

theorem abxV16_norm : ‖abxV16‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [abxV16_apply, one_mul]; exact abx_v16_norm v

theorem abxCE_norm (κ s : ℝ) (i : Fin 6) : ‖abxCE κ s i‖ ≤ |κ * s| := by
  unfold abxCE
  refine (norm_smul _ _).trans_le ?_
  rw [Real.norm_eq_abs]
  have h1 : ‖(EuclideanSpace.proj i : E6 →L[ℝ] ℝ).comp abxV16‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h : ‖(EuclideanSpace.proj i : E6 →L[ℝ] ℝ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      simpa using PiLp.norm_apply_le x i
    nlinarith [abxV16_norm, norm_nonneg abxV16, norm_nonneg (EuclideanSpace.proj i : E6 →L[ℝ] ℝ)]
  nlinarith [abs_nonneg (κ * s), norm_nonneg ((EuclideanSpace.proj i : E6 →L[ℝ] ℝ).comp abxV16)]

theorem abxTE_norm (P : Params) {κ : ℝ} (hκ : 0 ≤ κ) (s : ℝ) (i : Fin 6) :
    ‖abxTE P κ s i‖ ≤ 4 * (κ * Scales.mt P * s ^ 2) := by
  have hm : 0 ≤ Scales.mt P := abx_mt_nonneg P
  have h5 : 0 ≤ κ * Scales.mt P * s * s := by
    rw [mul_assoc, mul_assoc]; exact mul_nonneg hκ (mul_nonneg hm (mul_self_nonneg s))
  have h6 : 0 ≤ 4 * (κ * Scales.mt P * s ^ 2) := by
    exact mul_nonneg (by norm_num) (by rw [mul_assoc]; exact mul_nonneg hκ (mul_nonneg hm (sq_nonneg s)))
  refine ContinuousLinearMap.opNorm_le_bound _ h6 fun p => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg h6 (norm_nonneg _)) fun ξ => ?_
  simp only [abxTE, smul_apply, ContinuousLinearMap.bilinearComp_apply, abxV16_apply,
    abxBxL_apply, smul_eq_mul, Real.norm_eq_abs]
  rw [abs_mul, abs_of_nonneg h5]
  have h1 := abxBx_bound i (v16 p) (v16 ξ)
  have h2 := abx_v16_norm p
  have h3 := abx_v16_norm ξ
  have h4 : 4 * ‖v16 p‖ * ‖v16 ξ‖ ≤ 4 * ‖p‖ * ‖ξ‖ := by
    have := norm_nonneg (v16 p); have := norm_nonneg (v16 ξ)
    have := norm_nonneg p; have := norm_nonneg ξ
    nlinarith [mul_le_mul h2 h3 (norm_nonneg _) (norm_nonneg _)]
  calc κ * Scales.mt P * s * s * |abxBx i (v16 p) (v16 ξ)| ≤ κ * Scales.mt P * s * s * (4 * ‖p‖ * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (h1.trans h4) h5
    _ = _ := by ring

/-- Scalar-to-`Alt 1` as a continuous linear map of norm `≤ 1` (isometry). -/
noncomputable def abxJ : (E7 →L[ℝ] ℝ) →L[ℝ] (E7 [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E7) (F := ℝ) (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap

theorem abxJ_apply (ℓ : E7 →L[ℝ] ℝ) (ξ : E7) : abxJ ℓ ![ξ] = ℓ ξ := rfl

theorem abxJ_norm (ℓ : E7 →L[ℝ] ℝ) : ‖abxJ ℓ‖ = ‖ℓ‖ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E7) (F := ℝ) (0 : Fin 1)).norm_map ℓ

theorem abxJ_opnorm : ‖abxJ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ℓ => by rw [one_mul]; exact (abxJ_norm ℓ).le

theorem abxJ_comp_norm (T : E7 →L[ℝ] E7 →L[ℝ] ℝ) : ‖abxJ.comp T‖ ≤ ‖T‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  nlinarith [abxJ_opnorm, norm_nonneg T, norm_nonneg abxJ]

/-- **`eᵃ` part, generic.** For a smooth chart `Φ` of the bulk cover whose base is `abxBase P s u` on the ball `B(0, r)`,
and every `m`, the scaled reading `ρ⁻¹ Φ^*eᵃ` has `C^{m+2,0}`-norm on the ball at most `|s|/ρ + 4 (m̃ s²/ρ)(r + 1)`
(it is AFFINE in the chart vector: exponential gauge). -/
theorem abx_e_reading_holder (I : ConstructionInput) (Φ : E7 → BulkCover I.D) {r : ℝ}
    (hΦ : ∀ p ∈ ball (0 : E7) r, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ p) (hr : 0 ≤ r) (s : ℝ) (u : E6) {ρ : ℝ} (hρ : 0 < ρ)
    (hG : ∀ p ∈ ball (0 : E7) r, toE6 (bulkProj I.D (Φ p)) = abxBase I.P s u p) (i : Fin 6) (m : ℕ) :
    holderENormOn (m + 2) 0 (ball 0 r) (fun p => ρ⁻¹ • chartReading Φ (coframeCover I.D i) p) ≤
      ENNReal.ofReal (|s| / ρ + 4 * (Scales.mt I.P * s ^ 2 / ρ) * (r + 1)) := by
  have hm : 0 ≤ Scales.mt I.P := abx_mt_nonneg I.P
  have hρ' : 0 ≤ ρ⁻¹ := inv_nonneg.2 hρ.le
  set c' : E7 [⋀^Fin 1]→L[ℝ] ℝ := abxJ (abxCE ρ⁻¹ s i) with hc'
  set L' : E7 →L[ℝ] (E7 [⋀^Fin 1]→L[ℝ] ℝ) := abxJ.comp (abxTE I.P ρ⁻¹ s i) with hL'
  have heq : ∀ p ∈ ball (0 : E7) r,
      ρ⁻¹ • chartReading Φ (coframeCover I.D i) p = c' + L' p := by
    intro p hp
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![v 0] := by funext j; fin_cases j; rfl
    rw [hv]
    rw [ContinuousAlternatingMap.smul_apply, abx_coframe_reading_base I Φ hΦ isOpen_ball s u hG hp i (v 0)]
    simp only [hc', hL', ContinuousAlternatingMap.add_apply, ContinuousLinearMap.comp_apply,
      abxJ_apply, smul_eq_mul]
    exact abx_E_affine I.P ρ⁻¹ s i p (v 0)
  rw [holderENormOn_congr_open (m + 2) 0 isOpen_ball heq]
  refine (abx_holder_affine c' L' hr (fun x hx => (mem_ball_zero_iff.1 hx).le) m).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have n1 : ‖c'‖ ≤ |s| / ρ := by
    rw [hc', abxJ_norm]
    refine (abxCE_norm _ _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_nonneg hρ', div_eq_inv_mul]
  have n2 : ‖L'‖ ≤ 4 * (Scales.mt I.P * s ^ 2 / ρ) := by
    have h2 := abxTE_norm I.P hρ' s i
    refine (abxJ_comp_norm _).trans (h2.trans (le_of_eq ?_))
    rw [div_eq_inv_mul]; ring
  have hL0 := norm_nonneg L'
  nlinarith [mul_le_mul_of_nonneg_right n2 hr]

end Approx
end EinsteinSmallDiameter
