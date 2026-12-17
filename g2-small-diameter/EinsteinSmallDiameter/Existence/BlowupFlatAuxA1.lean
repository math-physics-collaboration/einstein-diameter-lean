import EinsteinSmallDiameter.Existence.PackageSpaces
import EinsteinSmallDiameter.Existence.ModelAmendments
import EinsteinSmallDiameter.Existence.SpacesLeavesAux
import EinsteinSmallDiameter.Existence.ChartSystemAuxNat2
import EinsteinSmallDiameter.Assembly.FormMetric

open scoped ContDiff Manifold NNReal ENNReal Topology RealInnerProductSpace
open Metric Filter Set

/-!
# Helpers for `BlowupFlat.lean` (`bfA_*`): form norms of pulled-back forms, continuity of `formNorm`,
weighted sup bound, coefficient norm bound.
-/

namespace EinsteinSmallDiameter
namespace Existence
open Models Construction Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem bfA_contract_inj (u : E7) (h : ∀ a b : E7, G2.phi0 ![u, a, b] = 0) : u = 0 := by
  by_contra hu
  have hu2 : 0 < ‖u‖ ^ 2 := by positivity
  have hcross : ∀ a, G2.cross u a = 0 := by
    intro a
    have h1 : ∀ w, ⟪G2.cross u a, w⟫ = 0 := fun w => by rw [G2.inner_cross]; exact h a w
    exact inner_self_eq_zero.1 (h1 _)
  have hc2 : ∀ a, ‖u‖ ^ 2 • a = ⟪u, a⟫ • u := by
    intro a
    have := G2.cross_cross u a
    rw [hcross a, hcross 0] at this
    exact (sub_eq_zero.1 this.symm).symm
  have hspan : (⊤ : Submodule ℝ E7) ≤ Submodule.span ℝ {u} := by
    intro a _
    rw [Submodule.mem_span_singleton]
    refine ⟨⟪u, a⟫ / ‖u‖ ^ 2, ?_⟩
    have := hc2 a
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hu2.ne', one_smul]
  have h1 := Submodule.finrank_mono hspan
  rw [finrank_top, finrank_span_singleton hu, G2.finrank_E7.out] at h1
  omega

theorem bfA_equiv_of_pos (B : E7 →L[ℝ] E7) (w : Alt 3) (s : ℝ)
    (hpos : IsPositive (s • pullAlt B w)) : ∃ e : E7 ≃L[ℝ] E7, (e : E7 →L[ℝ] E7) = B := by
  obtain ⟨A, hA⟩ := hpos
  have hinj : Function.Injective (B : E7 →ₗ[ℝ] E7) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : B v = 0 := hv
    have h0 : ∀ a b : E7, G2.phi0 ![A v, A a, A b] = 0 := by
      intro a b
      have h1 := congrArg (fun f : Alt 3 => f ![v, a, b]) hA
      simp only [ContinuousAlternatingMap.smul_apply] at h1
      have h2 : (pullAlt B w) ![v, a, b] = 0 := by
        rw [pullAlt_apply]
        have : (fun i => B (![v, a, b] i)) = ![0, B a, B b] := by
          funext i; fin_cases i <;> simp [hv']
        rw [this]
        exact ContinuousAlternatingMap.map_coord_zero _ 0 rfl
      rw [h2, smul_zero, pullAlt_apply, stdPhi_eq_phi0] at h1
      have h3 : (fun i => (A : E7 →L[ℝ] E7) (![v, a, b] i)) = ![A v, A a, A b] := by
        funext i; fin_cases i <;> rfl
      rw [h3] at h1
      exact h1.symm
    have h4 : A v = 0 := bfA_contract_inj _ (fun a b => by
      obtain ⟨a', rfl⟩ := A.surjective a
      obtain ⟨b', rfl⟩ := A.surjective b
      exact h0 a' b')
    exact A.injective (by rw [h4, map_zero])
  have hsurj := LinearMap.injective_iff_surjective.1 hinj
  refine ⟨ContinuousLinearEquiv.ofBijective B ?_ ?_, ?_⟩
  · exact LinearMap.ker_eq_bot.2 hinj
  · exact LinearMap.range_eq_top.2 hsurj
  · rfl

theorem bfA_pullAlt_smul_id {k : ℕ} (c : ℝ) (γ : Alt k) :
    pullAlt (c • ContinuousLinearMap.id ℝ E7) γ = c ^ k • γ := by
  ext v
  simp only [pullAlt_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousAlternatingMap.smul_apply]
  rw [ContinuousAlternatingMap.map_smul_univ]
  simp

theorem bfA_formNorm_scale {k : ℕ} {w : Alt 3} (hw : IsPositive w) {t : ℝ} (ht : 0 < t)
    (β : Alt k) : formNorm ((t ^ 3) • w) β = (t⁻¹) ^ k * formNorm w β := by
  obtain ⟨A, rfl⟩ := hw
  let E : E7 ≃L[ℝ] E7 := ContinuousLinearEquiv.equivOfInverse
    (t • (A : E7 →L[ℝ] E7))
    (((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp (t⁻¹ • ContinuousLinearMap.id ℝ E7))
    (fun v => by simp [smul_smul, ht.ne'])
    (fun v => by simp [smul_smul, ht.ne'])
  have hE1 : pullAlt (E : E7 →L[ℝ] E7) stdPhi = (t ^ 3) • pullAlt (A : E7 →L[ℝ] E7) stdPhi := by
    ext v
    have : (fun i => (E : E7 →L[ℝ] E7) (v i)) = fun i => t • A (v i) := by funext i; simp [E]
    simp only [pullAlt_apply, ContinuousAlternatingMap.smul_apply]
    rw [this, ContinuousAlternatingMap.map_smul_univ]
    simp
  have hE2 : (E.symm : E7 →L[ℝ] E7) =
      ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp (t⁻¹ • ContinuousLinearMap.id ℝ E7) := by
    ext v; simp [E]
  rw [← hE1, formNorm_eq, formNorm_eq, hE2, pullAlt_comp, bfA_pullAlt_smul_id, norm_smul]
  simp [abs_inv, abs_of_pos ht]

theorem bfA_formNorm_smul_right {k : ℕ} (w : Alt 3) (c : ℝ) (β : Alt k) :
    formNorm w (c • β) = |c| * formNorm w β := by
  unfold formNorm
  rw [csn_pullAlt_smul', norm_smul, Real.norm_eq_abs]

theorem bfA_formNorm_std {k : ℕ} (β : Alt k) : formNorm stdPhi β = ‖β‖ := by
  have h : pullAlt ((ContinuousLinearEquiv.refl ℝ E7 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi = stdPhi := by
    ext v; rfl
  have := formNorm_eq (ContinuousLinearEquiv.refl ℝ E7) β
  rw [h] at this
  rw [this]
  congr 1


theorem bfA_formNorm_natural {k : ℕ} {w : Alt 3} (hw : IsPositive w) (B : E7 ≃L[ℝ] E7)
    (η : Alt k) :
    formNorm (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) η) = formNorm w η := by
  obtain ⟨A, rfl⟩ := hw
  have e1 : pullAlt (B : E7 →L[ℝ] E7) (pullAlt (A : E7 →L[ℝ] E7) stdPhi) =
      pullAlt ((B.trans A : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
    rw [← pullAlt_comp]; rfl
  rw [e1, formNorm_eq, formNorm_eq, ← pullAlt_comp]
  congr 2
  ext v; simp

theorem bfA_localFrame {k₁ k₂ : ℕ} (Ψ : (E7 →L[ℝ] E7) → Alt k₁ → Alt k₂ → ℝ)
    (hΨ : Continuous (fun p : (E7 →L[ℝ] E7) × Alt k₁ × Alt k₂ => Ψ p.1 p.2.1 p.2.2))
    (G : Alt 3 → Alt k₁ → Alt k₂ → ℝ)
    (hG : ∀ (A : E7 ≃L[ℝ] E7) (a : Alt k₁) (b : Alt k₂),
      G (pullAlt (A : E7 →L[ℝ] E7) stdPhi) a b = Ψ ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) a b) :
    ContinuousOn (fun p : Alt 3 × Alt k₁ × Alt k₂ => G p.1 p.2.1 p.2.2) {p | IsPositive p.1} := by
  intro p hp
  obtain ⟨U, hU, F, hF, hFw⟩ := exists_local_frame hp
  obtain ⟨A₀, hA₀, -⟩ := hFw p.1 (mem_of_mem_nhds hU)
  have hinv : ContinuousAt (ContinuousLinearMap.inverse : (E7 →L[ℝ] E7) → (E7 →L[ℝ] E7)) (F p.1) := by
    rw [← hA₀]
    exact (contDiffAt_map_inverse (n := 0) A₀).continuousAt
  have hF1 : ContinuousAt (fun q : Alt 3 × Alt k₁ × Alt k₂ => F q.1) p :=
    (hF.continuousOn.continuousAt hU).comp continuousAt_fst
  have hI1 : ContinuousAt (fun q : Alt 3 × Alt k₁ × Alt k₂ => ContinuousLinearMap.inverse (F q.1)) p :=
    ContinuousAt.comp (g := ContinuousLinearMap.inverse) (f := fun q : Alt 3 × Alt k₁ × Alt k₂ => F q.1) hinv hF1
  have h3 : ContinuousAt (fun q : Alt 3 × Alt k₁ × Alt k₂ =>
      Ψ (ContinuousLinearMap.inverse (F q.1)) q.2.1 q.2.2) p :=
    hΨ.continuousAt.comp (f := fun q : Alt 3 × Alt k₁ × Alt k₂ =>
      (ContinuousLinearMap.inverse (F q.1), q.2.1, q.2.2)) (hI1.prodMk
        (continuousAt_snd.fst.prodMk continuousAt_snd.snd))
  refine (h3.congr ?_).continuousWithinAt
  have hev : ∀ᶠ q : Alt 3 × Alt k₁ × Alt k₂ in 𝓝 p, q.1 ∈ U :=
    continuous_fst.continuousAt.preimage_mem_nhds hU
  filter_upwards [hev] with q hq
  obtain ⟨A, hA, hAw⟩ := hFw q.1 hq
  have e1 : ContinuousLinearMap.inverse (F q.1) = ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) := by
    rw [← hA]; exact ContinuousLinearMap.inverse_equiv A
  show Ψ _ _ _ = G _ _ _
  rw [e1, hAw, hG]

theorem bfA_continuousOn_formNorm {k : ℕ} :
    ContinuousOn (fun p : Alt 3 × Alt k × Alt k => formNorm p.1 p.2.1) {p | IsPositive p.1} := by
  refine bfA_localFrame (fun L a _ => ‖pullAlt L a‖) ?_ (fun w a _ => formNorm w a) ?_
  · exact (slv_contDiff_pullAlt2.continuous.comp (continuous_fst.prodMk (continuous_snd.fst))).norm
  · intro A a b
    rw [formNorm_eq]

theorem bfA_reading_formNorm (D : G2Datum) (Ψ : E7 → D.M) (p : E7) {s W : ℝ} (hs : 0 < s)
    (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hpos : IsPositive (s⁻¹ ^ 3 • chartReading Ψ D.φ p)) :
    formNorm (s⁻¹ ^ 3 • chartReading Ψ D.φ p) ((W * s⁻¹ ^ 3) • chartReading Ψ η p) =
      |W| * formNorm (D.φ (Ψ p)) (η (Ψ p)) := by
  have hpos' : IsPositive (s⁻¹ ^ 3 • pullAlt (mfderiv 𝓘₇ 𝓘₇ Ψ p) (D.φ (Ψ p))) := hpos
  obtain ⟨e, he⟩ := bfA_equiv_of_pos _ _ _ hpos'
  have hc : ∀ {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k),
      chartReading Ψ u p = pullAlt (e : E7 →L[ℝ] E7) (u (Ψ p)) := by
    intro k u; rw [he]; rfl
  rw [hc, hc]
  have hz : IsPositive (pullAlt (e : E7 →L[ℝ] E7) (D.φ (Ψ p))) :=
    isPositive_pullAlt (D.positive (Ψ p)) e
  rw [bfA_formNorm_smul_right, bfA_formNorm_scale hz (inv_pos.2 hs)]
  have key : formNorm (pullAlt (e : E7 →L[ℝ] E7) (D.φ (Ψ p) : Alt 3))
      (pullAlt (e : E7 →L[ℝ] E7) (η (Ψ p) : Alt 3)) = formNorm (D.φ (Ψ p)) (η (Ψ p)) :=
    bfA_formNorm_natural (D.positive (Ψ p)) e _
  erw [key]
  rw [inv_inv, abs_mul, abs_of_pos (by positivity : 0 < s⁻¹ ^ 3)]
  have : s ^ 3 ≠ 0 := by positivity
  field_simp

theorem bfA_ofReal_norm_le_holder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {c₀ : ℝ} (hc₀ : 0 < c₀) (f : E7 → F) :
    ENNReal.ofReal ‖f 0‖ ≤ holderENormOn 1 α (ball 0 c₀) f := by
  unfold holderENormOn
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ⨆ x ∈ ball (0 : E7) c₀, ‖iteratedFDeriv ℝ j f x‖ₑ)
    (fun _ _ => bot_le) (Finset.mem_range.2 (by norm_num : 0 < 2)))
  refine le_trans ?_ (le_iSup₂ (f := fun p (_ : p ∈ ball (0 : E7) c₀) => ‖iteratedFDeriv ℝ 0 f p‖ₑ)
    0 (mem_ball_self hc₀))
  rw [← ofReal_norm, norm_iteratedFDeriv_zero]

theorem bfA_sup_bound {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    (hc₀ : 0 < c₀) (δ : ℝ) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (h : A.weightedNorm 1 δ 0 η ≤ 1) (z : D.M) :
    formNorm (D.φ z) (η z) ≤ C₀ ^ (((3 : ℕ) : ℝ) / 2) * D.w δ z := by
  have hC := A.C₀_pos hc₀ z
  have h1 := A.formNorm_le_chartReading hc₀ η z
  set f : E7 → Alt 3 := fun p => (D.ρ z)⁻¹ ^ 3 • chartReading (A.chart z) η p with hf
  have h2 := bfA_ofReal_norm_le_holder (α := α) hc₀ f
  have hw : 0 < D.w δ z := by
    unfold G2Datum.w
    have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
    exact Real.rpow_pos_of_pos (div_pos (D.ρ_pos z) hLb) _
  have h3 : ENNReal.ofReal ((D.w δ z)⁻¹ * D.ρ z ^ (0 : ℝ)) *
      holderENormOn 1 α (ball 0 c₀) f ≤ 1 :=
    le_trans (le_iSup (fun x => ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ (0 : ℝ)) *
      holderENormOn 1 α (ball 0 c₀) (fun p => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η p)) z) h
  rw [Real.rpow_zero, mul_one] at h3
  have h4 : ENNReal.ofReal ((D.w δ z)⁻¹ * ‖f 0‖) ≤ 1 := by
    rw [ENNReal.ofReal_mul (inv_pos.2 hw).le]
    exact le_trans (mul_le_mul' le_rfl h2) h3
  have h5 : (D.w δ z)⁻¹ * ‖f 0‖ ≤ 1 := by
    have := ENNReal.ofReal_le_one.1 h4
    exact this
  have h6 : ‖f 0‖ ≤ D.w δ z := by
    rw [inv_mul_le_iff₀ hw] at h5; linarith
  calc formNorm (D.φ z) (η z) ≤ C₀ ^ (((3 : ℕ) : ℝ) / 2) * ‖f 0‖ := h1
    _ ≤ C₀ ^ (((3 : ℕ) : ℝ) / 2) * D.w δ z :=
      mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hC.le _)

theorem bfA_ofReal_norm_le_holder' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {s : Set E7} {q : E7} (hq : q ∈ s) (f : E7 → F) :
    ENNReal.ofReal ‖f q‖ ≤ holderENormOn 1 α s f := by
  unfold holderENormOn
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ⨆ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ₑ)
    (fun _ _ => bot_le) (Finset.mem_range.2 (by norm_num : 0 < 2)))
  refine le_trans ?_ (le_iSup₂ (f := fun p (_ : p ∈ s) => ‖iteratedFDeriv ℝ 0 f p‖ₑ) q hq)
  rw [← ofReal_norm, norm_iteratedFDeriv_zero]

theorem bfA_w_ratio (D : G2Datum) (δ : ℝ) (z x : D.M) :
    (D.w δ x)⁻¹ * D.w δ z = (D.ρ z / D.ρ x) ^ δ := by
  unfold G2Datum.w
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  rw [mul_comm, ← div_eq_mul_inv, ← Real.div_rpow (div_nonneg (D.ρ_pos z).le hLb.le)
    (div_nonneg (D.ρ_pos x).le hLb.le), div_div_div_cancel_right₀ hLb.ne']

theorem bfA_coef_le (β : Alt 3) :
    ‖(WithLp.toLp 2 (fun n : Fin 35 => β (fun r => E7.e (incTriple n r))) :
      EuclideanSpace ℝ (Fin 35))‖ ≤ 6 * ‖β‖ := by
  have h1 : ∀ n : Fin 35, |β (fun r => E7.e (incTriple n r))| ≤ ‖β‖ := by
    intro n
    have := β.le_opNorm (fun r => E7.e (incTriple n r))
    have hn : ∀ r, ‖E7.e (incTriple n r)‖ = 1 := fun r => by
      have := G2.eb.orthonormal.1 (incTriple n r)
      rwa [G2.eb_apply] at this
    simpa [hn] using this
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have : ∑ n : Fin 35, ‖(β (fun r => E7.e (incTriple n r)))‖ ^ 2 ≤ ∑ n : Fin 35, ‖β‖ ^ 2 :=
    Finset.sum_le_sum fun n _ => by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h1 n) 2
  simp at this ⊢
  nlinarith [norm_nonneg β]

theorem bfA_tendsto_at {F : ℕ → E7 → ℝ} {f : E7 → ℝ} (h : TendstoLocallyUniformly F f atTop)
    (p : E7) : Tendsto (fun n => F n p) atTop (𝓝 (f p)) :=
  (tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (Set.mem_univ p)

theorem bfA_w_pos (D : G2Datum) (δ : ℝ) (z : D.M) : 0 < D.w δ z := by
  unfold G2Datum.w
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  exact Real.rpow_pos_of_pos (div_pos (D.ρ_pos z) hLb) _


end Existence
end EinsteinSmallDiameter
