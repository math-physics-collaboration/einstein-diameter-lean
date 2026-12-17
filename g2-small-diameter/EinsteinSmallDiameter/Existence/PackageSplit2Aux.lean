import EinsteinSmallDiameter.Existence.PackageSplit1
import EinsteinSmallDiameter.Existence.CoreVectorVAux2
import EinsteinSmallDiameter.Existence.BlowupKernelAux
import EinsteinSmallDiameter.Existence.SpacesIntegralsAux

/-!
# Helpers of `PackageSplit2.lean`

Pointwise inner-product algebra, smoothness of `Pκ`, the weighted sup bound, the integral identity
and bound behind `reduced_ineq_of_formula`, and the matrix equivalence `M`. Names `ps2_*`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric

namespace EinsteinSmallDiameter
namespace Existence

open Models Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

theorem ps2_isSmoothForm_P (D : G2Datum) (κ : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hκ : TauCeti.IsSmoothForm 𝓘₇ ∞ κ) : TauCeti.IsSmoothForm 𝓘₇ ∞ (D.P κ) := by
  have hUo : IsOpen {p : Alt 3 × Alt 3 | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  have h2 : TauCeti.IsSmoothForm 𝓘₇ ∞ (ofPt fun x => fderiv ℝ Theta (atPoint (k := 3) D.φ x) (atPoint (k := 3) κ x)) := by
    refine isSmoothForm_comp_natural (fun w η => fderiv ℝ Theta w η) _ hUo ?_ ?_ ?_ D.φ κ D.smooth hκ
      (fun x => D.positive x)
    · have hΘ : ContDiffOn ℝ ∞ Theta {w : Alt 3 | IsPositive w} := contDiffOn_Theta
      have hd := hΘ.fderiv_of_isOpen isOpen_setOf_isPositive (m := ∞) (by simp)
      exact (hd.comp (contDiff_fst.contDiffOn (s := {p : Alt 3 × Alt 3 | IsPositive p.1}))
        (fun ⦃p : Alt 3 × Alt 3⦄ (hp : IsPositive p.1) => hp)).clm_apply contDiff_snd.contDiffOn
    · intro p hp B; exact isPositive_pullAlt hp B
    · intro p hp B; exact fderiv_Theta_pullAlt hp B _
  have h1 : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv κ) :=
    TauCeti.isSmoothForm_mextDeriv hκ (by simp)
  have h3 := h1.add (h2.smul (-D.τ₀))
  convert h3 using 1
  funext x
  have key : ∀ (a b : Alt 4) (t : ℝ), a - t • b = a + (-t) • b := by intros; module
  exact key (atPoint (k := 4) (TauCeti.mextDeriv κ) x) _ D.τ₀

theorem ps2_ofReal_norm_le_holder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {c₀ : ℝ} (hc₀ : 0 < c₀) (f : E7 → F) :
    ENNReal.ofReal ‖f 0‖ ≤ holderENormOn 1 α (ball 0 c₀) f := by
  unfold holderENormOn
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ⨆ x ∈ ball (0 : E7) c₀, ‖iteratedFDeriv ℝ j f x‖ₑ)
    (fun _ _ => bot_le) (Finset.mem_range.2 (by norm_num : 0 < 2)))
  refine le_trans ?_ (le_iSup₂ (f := fun p (_ : p ∈ ball (0 : E7) c₀) => ‖iteratedFDeriv ℝ 0 f p‖ₑ)
    0 (mem_ball_self hc₀))
  rw [← ofReal_norm, norm_iteratedFDeriv_zero]

theorem ps2_formNorm_le_w (H : L2Hyps D α δ) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ i (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)), ∀ η x,
      formNorm ((D i).φ x) (S.toForm η x) ≤ Cs * (D i).w δ x * ‖η‖ := by
  refine ⟨(max H.G.C₀ 0) ^ ((3 : ℝ) / 2), Real.rpow_nonneg (le_max_right _ _) _, ?_⟩
  intro i S η x
  have hc₀ := H.G.c₀_pos
  have hC := (H.G.atlas i).C₀_pos hc₀ x
  have h1 := (H.G.atlas i).formNorm_le_chartReading hc₀ (S.toForm η) x
  set f : E7 → Alt 3 := fun p => ((D i).ρ x)⁻¹ ^ 3 • chartReading ((H.G.atlas i).chart x) (S.toForm η) p with hf
  have hmax : max H.G.C₀ 0 = H.G.C₀ := max_eq_left hC.le
  have hw0 : 0 < (D i).w δ x := by
    unfold G2Datum.w
    exact Real.rpow_pos_of_pos (div_pos ((D i).ρ_pos x) (by linarith [(D i).gs_pos, (D i).gs_lt, (D i).LT_lt])) _
  have h2 : ENNReal.ofReal (((D i).w δ x)⁻¹ * ‖f 0‖) ≤ (H.G.atlas i).weightedNorm 1 δ 0 (S.toForm η) := by
    unfold ScaleAtlas.weightedNorm
    refine le_trans ?_ (le_iSup _ x)
    rw [Real.rpow_zero, mul_one]
    exact le_trans (by rw [ENNReal.ofReal_mul (inv_nonneg.2 hw0.le)]) (mul_le_mul' le_rfl (ps2_ofReal_norm_le_holder hc₀ f))
  have h3 : ((D i).w δ x)⁻¹ * ‖f 0‖ ≤ ‖η‖ := by
    rw [S.normX]
    exact (ENNReal.ofReal_le_iff_le_toReal (S.finX η)).1 h2
  have h4 : ‖f 0‖ ≤ (D i).w δ x * ‖η‖ := by
    have := mul_le_mul_of_nonneg_left h3 hw0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hw0.ne', one_mul] at this
  have hCk : 0 ≤ H.G.C₀ ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hC.le _
  rw [hmax]
  have h1' : formNorm ((D i).φ x) (S.toForm η x) ≤ H.G.C₀ ^ ((3 : ℝ) / 2) * ‖f 0‖ := by
    have := h1; push_cast at this; exact this
  calc formNorm ((D i).φ x) (S.toForm η x) ≤ H.G.C₀ ^ ((3 : ℝ) / 2) * ‖f 0‖ := h1'
    _ ≤ H.G.C₀ ^ ((3 : ℝ) / 2) * ((D i).w δ x * ‖η‖) := by gcongr
    _ = _ := by ring

theorem ps2_pullAlt_smul {k : ℕ} (A : E7 →L[ℝ] E7) (r : ℝ) (η : Alt k) :
    pullAlt A (r • η) = r • pullAlt A η := by
  ext v; simp [pullAlt]

/-- `ζ ↦ ⟨η, ζ⟩_w` as a linear map. -/
noncomputable def ps2InnerR (w a : Alt 3) : Alt 3 →ₗ[ℝ] ℝ where
  toFun := fun ζ => inner3φ w a ζ
  map_add' := fun ζ ζ' => by
    unfold inner3φ altInner3
    simp only [pullAlt_add, ContinuousAlternatingMap.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := fun r ζ => by
    unfold inner3φ altInner3
    simp only [ps2_pullAlt_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring

theorem ps2_inner3φ_combo (w a c : Alt 3) (t : ℝ) (m : Fin 7 → ℝ) (K : Fin 7 → Alt 3) :
    inner3φ w a (c - t • ∑ b, m b • K b) = inner3φ w a c - t * ∑ b, m b * inner3φ w a (K b) := by
  show ps2InnerR w a _ = ps2InnerR w a c - t * ∑ b, m b * ps2InnerR w a (K b)
  rw [map_sub, map_smul, map_sum]
  simp [map_smul]

section ps2wedge
open G2 E7

set_option maxRecDepth 4000 in
/-- `topRatio_w(α ∧ β) = ⟨α, ⋆_w β⟩_w` for a 3-form `α`, a 4-form `β` (any `w`: both sides are
computed in the frame `frame w`, which is an automorphism). -/
theorem ps2_topRatio_wedge_eq_inner3φ (w : Alt 3) (α : Alt 3) (β : Alt 4) :
    topRatio w (ContinuousAlternatingMap.wedge α β) =
      inner3φ w α (starφ w four_add_three β) := by
  have hvol : volφ w (fun i => (frame w).symm (E7.e i)) = -1 := CoreVectorVAux2.vol_aux (frame w)
  unfold topRatio
  rw [hvol]
  unfold inner3φ starφ
  generalize frame w = A
  rw [pullAlt_symm_pullAlt, altInner3_eq_formInner]
  set B : E7 →L[ℝ] E7 := ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) with hB
  set α' := pullAlt B α with hα'
  set β' := pullAlt B β with hβ'
  set γ' := o7.formHodgeStar (deg7 (show 4 + 3 = 7 from rfl)) β' with hγ'
  have hβ : β' = o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) γ' := by
    rw [hγ', o7.formHodgeStar_formHodgeStar (deg7 (show 4 + 3 = 7 from rfl))
      (deg7 (show 3 + 4 = 7 from rfl))]
    norm_num
  obtain ⟨T, hT⟩ : ∃ T : Alt (3 + 4), T = ContinuousAlternatingMap.wedge α β := ⟨_, rfl⟩
  rw [← hT]
  have hpb : pullAlt B T = ContinuousAlternatingMap.wedge α' β' := by
    rw [hT]
    exact (ContinuousAlternatingMap.wedge_compContinuousLinearMap B α β).symm
  have h1 : T (fun i => A.symm (E7.e i)) = (pullAlt B T) (fun i => E7.e i) := rfl
  rw [h1, hpb]
  have h3 : ContinuousAlternatingMap.wedge α' β' =
      ContinuousAlternatingMap.wedge α' (o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) γ') :=
    congrArg (ContinuousAlternatingMap.wedge α') hβ
  have h2 : (ContinuousAlternatingMap.wedge α' β' : Alt (3 + 4)) (fun i => E7.e i) =
      TauCeti.alternatingFormInner E7 3 α' γ' *
        o7.volumeForm ((fun i => E7.e i) ∘ finCongr ((deg7 (show 3 + 4 = 7 from rfl)).trans (Fact.out)).symm) := by
    rw [h3]
    exact o7.wedge_formHodgeStar_apply _ _ _ _
  have h4 : o7.volumeForm ((fun i => E7.e i) ∘ finCongr ((deg7 (show 3 + 4 = 7 from rfl)).trans (Fact.out)).symm) = -1 := by
    have h2' : (fun i => E7.e i) ∘ finCongr ((deg7 (show 3 + 4 = 7 from rfl)).trans (Fact.out)).symm =
        ![e 0, e 1, e 2, e 3, e 4, e 5, e 6] := by
      funext i; fin_cases i <;> rfl
    rw [h2', vol_o7_e]
  rw [h2, h4]
  ring




end ps2wedge

theorem ps2_e_integrals (D : G2Datum) (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hκ : ∀ a, TauCeti.IsSmoothForm 𝓘₇ ∞ (κ a)) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (a : Fin 7) :
    Continuous (fun x : D.M => inner3φ (D.φ x) (η x)
        (starφ (D.φ x) Models.four_add_three (atPoint (k := 4) (D.P (κ a)) x))) ∧
      ∀ b, Continuous (fun x : D.M => inner3φ (D.φ x) (η x) (κ b x)) := by
  have hη0 : TauCeti.IsSmoothForm 𝓘₇ 0 η := hη.of_le (by simp)
  refine ⟨?_, fun b => bk_continuous_inner D η (κ b) hη0 ((hκ b).of_le (by simp))⟩
  have hP : TauCeti.IsSmoothForm 𝓘₇ 0 (D.P (κ a)) := (ps2_isSmoothForm_P D (κ a) (hκ a)).of_le (by simp)
  have h := siaI_continuous D η hη0 (D.P (κ a)) hP
  refine h.congr fun x => ?_
  unfold siaI siaW
  exact ps2_topRatio_wedge_eq_inner3φ _ _ _

/-- The residual `e_a = ⋆Pκ_a - τ₀ ∑ Mr_ab κ_b` of the reduced-operator assumption, as a pointwise 3-form. -/
noncomputable def ps2e (D : G2Datum) (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (Mr : Matrix (Fin 7) (Fin 7) ℝ) (a : Fin 7) (x : D.M) : Alt 3 :=
  starφ (D.φ x) Models.four_add_three (atPoint (k := 4) (D.P (κ a)) x) -
    D.τ₀ • ∑ b, Mr a b • atPoint (k := 3) (κ b) x

theorem ps2_core (D : G2Datum) (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hκ : ∀ a, TauCeti.IsSmoothForm 𝓘₇ ∞ (κ a)) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (Mr : Matrix (Fin 7) (Fin 7) ℝ) (a : Fin 7) :
    Integrable (fun z : TauCeti.WithMetric (formMetric D) =>
      inner3φ (D.φ z.ofWithMetric) (η z.ofWithMetric) (ps2e D κ Mr a z.ofWithMetric)) (Models.normVol D) ∧
    |D.τ₀|⁻¹ * (∫ z : TauCeti.WithMetric (formMetric D), inner3φ (D.φ z.ofWithMetric) (η z.ofWithMetric)
        (starφ (D.φ z.ofWithMetric) Models.four_add_three (atPoint (k := 4) (D.P (κ a)) z.ofWithMetric))
        ∂Models.normVol D) -
      (D.τ₀ / |D.τ₀|) * ∑ b, Mr a b * (D.PiK κ η) b =
    |D.τ₀|⁻¹ * ∫ z : TauCeti.WithMetric (formMetric D),
      inner3φ (D.φ z.ofWithMetric) (η z.ofWithMetric) (ps2e D κ Mr a z.ofWithMetric) ∂Models.normVol D := by
  obtain ⟨h1, h2⟩ := ps2_e_integrals D κ hκ η hη a
  have i1 := G2Datum.intU_integrable D _ h1
  have i2 := fun b => G2Datum.intU_integrable D _ (h2 b)
  have hpt : ∀ x : D.M, inner3φ (D.φ x) (η x) (ps2e D κ Mr a x) =
      inner3φ (D.φ x) (η x) (starφ (D.φ x) Models.four_add_three (atPoint (k := 4) (D.P (κ a)) x)) -
        D.τ₀ * ∑ b, Mr a b * inner3φ (D.φ x) (η x) (κ b x) := fun x =>
    ps2_inner3φ_combo _ _ _ _ _ _
  have iS : Integrable (fun z : TauCeti.WithMetric (formMetric D) =>
      D.τ₀ * ∑ b, Mr a b * inner3φ (D.φ z.ofWithMetric) (η z.ofWithMetric) (κ b z.ofWithMetric))
      (Models.normVol D) :=
    (integrable_finsetSum _ fun b _ => (i2 b).const_mul (Mr a b)).const_mul _
  have hint : Integrable (fun z : TauCeti.WithMetric (formMetric D) =>
      inner3φ (D.φ z.ofWithMetric) (η z.ofWithMetric) (ps2e D κ Mr a z.ofWithMetric)) (Models.normVol D) := by
    simp_rw [hpt]; exact i1.sub iS
  refine ⟨hint, ?_⟩
  simp_rw [hpt]
  rw [integral_sub i1 iS, integral_const_mul, integral_finsetSum _ fun b _ => (i2 b).const_mul (Mr a b)]
  simp only [integral_const_mul, G2Datum.PiK]
  have hτ : |D.τ₀| ≠ 0 := abs_ne_zero.2 D.τ₀_ne
  field_simp

theorem ps2_bound (D : G2Datum) (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hκ : ∀ a, TauCeti.IsSmoothForm 𝓘₇ ∞ (κ a)) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (Mr : Matrix (Fin 7) (Fin 7) ℝ) (a : Fin 7) (δ : ℝ)
    (Cs n ε : ℝ) (hCs : 0 ≤ Cs) (hn : 0 ≤ n) (hε : 0 ≤ ε)
    (hsup : ∀ x, formNorm (D.φ x) (η x) ≤ Cs * D.w δ x * n)
    (hred : ∫⁻ z : TauCeti.WithMetric (formMetric D), ENNReal.ofReal
        (formNorm (D.φ z.ofWithMetric) (ps2e D κ Mr a z.ofWithMetric) * D.w δ z.ofWithMetric)
        ∂Models.normVol D ≤ ENNReal.ofReal (ε * |D.τ₀|)) :
    |D.τ₀|⁻¹ * |∫ z : TauCeti.WithMetric (formMetric D),
      inner3φ (D.φ z.ofWithMetric) (η z.ofWithMetric) (ps2e D κ Mr a z.ofWithMetric) ∂Models.normVol D| ≤
      343 / 6 * Cs * n * ε := by
  obtain ⟨hint, -⟩ := ps2_core D κ hκ η hη Mr a
  set g := fun z : TauCeti.WithMetric (formMetric D) =>
      inner3φ (D.φ z.ofWithMetric) (η z.ofWithMetric) (ps2e D κ Mr a z.ofWithMetric) with hg
  set c : ℝ := 343 / 6 * (Cs * n) with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ z : TauCeti.WithMetric (formMetric D), ‖g z‖ ≤ c *
      (formNorm (D.φ z.ofWithMetric) (ps2e D κ Mr a z.ofWithMetric) * D.w δ z.ofWithMetric) := by
    intro z
    rw [Real.norm_eq_abs]
    refine (bk_inner3φ_abs_le _ _ _).trans ?_
    have h1 := hsup z.ofWithMetric
    have h2 : 0 ≤ formNorm (D.φ z.ofWithMetric) (ps2e D κ Mr a z.ofWithMetric) := norm_nonneg _
    calc 343 / 6 * (formNorm (D.φ z.ofWithMetric) (η z.ofWithMetric) *
          formNorm (D.φ z.ofWithMetric) (ps2e D κ Mr a z.ofWithMetric))
        ≤ 343 / 6 * ((Cs * D.w δ z.ofWithMetric * n) *
          formNorm (D.φ z.ofWithMetric) (ps2e D κ Mr a z.ofWithMetric)) := by gcongr
      _ = _ := by rw [hc]; ring
  have h1 : ENNReal.ofReal (∫ z, ‖g z‖ ∂Models.normVol D) ≤ ENNReal.ofReal (c * (ε * |D.τ₀|)) := by
    rw [ofReal_integral_norm_eq_lintegral_enorm hint]
    calc ∫⁻ z, ‖g z‖ₑ ∂Models.normVol D
        ≤ ∫⁻ z, ENNReal.ofReal c * ENNReal.ofReal
          (formNorm (D.φ z.ofWithMetric) (ps2e D κ Mr a z.ofWithMetric) * D.w δ z.ofWithMetric)
          ∂Models.normVol D := by
          refine lintegral_mono fun z => ?_
          rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul hc0]
          exact ENNReal.ofReal_le_ofReal (hpt z)
      _ = ENNReal.ofReal c * ∫⁻ z, ENNReal.ofReal
          (formNorm (D.φ z.ofWithMetric) (ps2e D κ Mr a z.ofWithMetric) * D.w δ z.ofWithMetric)
          ∂Models.normVol D := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal (ε * |D.τ₀|) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hc0]
  have h2 : ∫ z, ‖g z‖ ∂Models.normVol D ≤ c * (ε * |D.τ₀|) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have h3 : |∫ z, g z ∂Models.normVol D| ≤ ∫ z, ‖g z‖ ∂Models.normVol D := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := Models.normVol D) g
  have hτ : 0 < |D.τ₀| := abs_pos.2 D.τ₀_ne
  calc |D.τ₀|⁻¹ * |∫ z, g z ∂Models.normVol D| ≤ |D.τ₀|⁻¹ * (c * (ε * |D.τ₀|)) := by
        gcongr; exact h3.trans h2
    _ = 343 / 6 * Cs * n * ε := by rw [hc]; field_simp

theorem ps2_matrixEquiv (Mr : Matrix (Fin 7) (Fin 7) ℝ) (hMr : IsUnit Mr.det) (sg : ℝ)
    (hsg : sg * sg = 1) :
    ∃ M : EuclideanSpace ℝ (Fin 7) ≃L[ℝ] EuclideanSpace ℝ (Fin 7),
      (∀ v a, M v a = sg * ∑ b, Mr a b * v b) ∧
      ∀ v, ‖M.symm v‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin 7) (𝕜 := ℝ) Mr⁻¹‖ * ‖v‖ := by
  have hsg1 : |sg| = 1 := by
    have : |sg| * |sg| = 1 := by rw [← abs_mul, hsg]; simp
    nlinarith [abs_nonneg sg]
  have hm1 : Mr * Mr⁻¹ = 1 := Matrix.mul_nonsing_inv _ hMr
  have hm2 : Mr⁻¹ * Mr = 1 := Matrix.nonsing_inv_mul _ hMr
  let T := Matrix.toEuclideanCLM (n := Fin 7) (𝕜 := ℝ) Mr
  let Ti := Matrix.toEuclideanCLM (n := Fin 7) (𝕜 := ℝ) Mr⁻¹
  have hTTi : T * Ti = 1 := by
    simp only [T, Ti, ← map_mul, hm1, map_one]
  have hTiT : Ti * T = 1 := by
    simp only [T, Ti, ← map_mul, hm2, map_one]
  have l1 : ∀ x, (sg • Ti) ((sg • T) x) = x := fun x => by
    have := congrArg (fun L => L x) hTiT
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at this
    simp only [ContinuousLinearMap.smul_apply, map_smul, smul_smul, hsg, one_smul, this]
  have l2 : ∀ x, (sg • T) ((sg • Ti) x) = x := fun x => by
    have := congrArg (fun L => L x) hTTi
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at this
    simp only [ContinuousLinearMap.smul_apply, map_smul, smul_smul, hsg, one_smul, this]
  refine ⟨ContinuousLinearEquiv.equivOfInverse (sg • T) (sg • Ti) l1 l2, ?_, ?_⟩
  · intro v a
    have : (ContinuousLinearEquiv.equivOfInverse (sg • T) (sg • Ti) l1 l2) v = sg • T v := rfl
    rw [this]
    have hv : v = WithLp.toLp 2 (WithLp.ofLp v) := rfl
    simp only [T, PiLp.smul_apply, smul_eq_mul]
    rw [hv, Matrix.toEuclideanCLM_toLp]
    simp [Matrix.mulVec, dotProduct]
  · intro v
    have : (ContinuousLinearEquiv.equivOfInverse (sg • T) (sg • Ti) l1 l2).symm v = sg • Ti v := rfl
    rw [this, norm_smul, Real.norm_eq_abs, hsg1, one_mul]
    exact Ti.le_opNorm v

end Existence
end EinsteinSmallDiameter
