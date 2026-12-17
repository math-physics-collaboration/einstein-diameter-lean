import EinsteinSmallDiameter.Existence.BlowupHyps
import EinsteinSmallDiameter.Existence.PackageSpaces
import EinsteinSmallDiameter.Existence.PackageSplit1AuxM
import EinsteinSmallDiameter.Existence.PackageSplit1AuxC4
import EinsteinSmallDiameter.Existence.PackageSplitStokes1
import EinsteinSmallDiameter.Existence.SpacesIntegralsAux

/-!
# `piK4_mu_bound`

`ps_piK4_mu_bound`: `‖π_K(μ(V,u))‖ ≤ C_k ‖(V,u)‖` uniformly. Proof: `μ = dβ`, `β = ι_Vψ + uφ` is `C¹`; Stokes for `C¹`
forms (`ps_stokes_pair`) turns `∫ κ_a∧dβ/vol` into `∫ β∧dκ_a/vol`, which is bounded by `35 sup(|β|/w_δ) ∫|dκ_a| w_δ ≤
35 C_β ‖(V,u)‖ C₁ |τ₀|` (`H.kernel.C₁` (d)).
(This file must not import `PackageSplit2Aux*`: `PackageSplit1.lean` imports it.)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2 Models Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

theorem ps4_ofReal_norm_le_holder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {c₀ : ℝ} (hc₀ : 0 < c₀) (f : E7 → F) :
    ENNReal.ofReal ‖f 0‖ ≤ holderENormOn 1 α (ball 0 c₀) f := by
  unfold holderENormOn
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ⨆ x ∈ ball (0 : E7) c₀, ‖iteratedFDeriv ℝ j f x‖ₑ)
    (fun _ _ => bot_le) (Finset.mem_range.2 (by norm_num : 0 < 2)))
  refine le_trans ?_ (le_iSup₂ (f := fun p (_ : p ∈ ball (0 : E7) c₀) => ‖iteratedFDeriv ℝ 0 f p‖ₑ)
    0 (mem_ball_self hc₀))
  rw [← ofReal_norm, norm_iteratedFDeriv_zero]

theorem ps4_formNorm_le_wn {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    (hc₀ : 0 < c₀) {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (δ : ℝ)
    (hfin : A.weightedNorm 1 δ 0 u ≠ ⊤) (x : D.M) :
    formNorm (D.φ x) (u x) ≤
      (max C₀ 0) ^ ((k : ℝ) / 2) * D.w δ x * (A.weightedNorm 1 δ 0 u).toReal := by
  have hC := A.C₀_pos hc₀ x
  have h1 : formNorm (D.φ x) (u x) ≤ C₀ ^ ((k : ℝ) / 2) *
      ‖(D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u 0‖ := A.formNorm_le_chartReading hc₀ u x
  set f : E7 → Alt k := fun p => (D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u p with hf
  have hmax : max C₀ 0 = C₀ := max_eq_left hC.le
  have hw0 : 0 < D.w δ x := by
    unfold G2Datum.w
    exact Real.rpow_pos_of_pos (div_pos (D.ρ_pos x) (by linarith [D.gs_pos, D.gs_lt, D.LT_lt])) _
  have h2 : ENNReal.ofReal ((D.w δ x)⁻¹ * ‖f 0‖) ≤ A.weightedNorm 1 δ 0 u := by
    unfold ScaleAtlas.weightedNorm
    refine le_trans ?_ (le_iSup _ x)
    rw [Real.rpow_zero, mul_one]
    exact le_trans (by rw [ENNReal.ofReal_mul (inv_nonneg.2 hw0.le)])
      (mul_le_mul' le_rfl (ps4_ofReal_norm_le_holder hc₀ f))
  have h3 : (D.w δ x)⁻¹ * ‖f 0‖ ≤ (A.weightedNorm 1 δ 0 u).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).1 h2
  have h4 : ‖f 0‖ ≤ D.w δ x * (A.weightedNorm 1 δ 0 u).toReal := by
    have := mul_le_mul_of_nonneg_left h3 hw0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hw0.ne', one_mul] at this
  have hCk : 0 ≤ C₀ ^ ((k : ℝ) / 2) := Real.rpow_nonneg hC.le _
  rw [hmax]
  calc formNorm (D.φ x) (u x) ≤ C₀ ^ ((k : ℝ) / 2) * ‖f 0‖ := h1
    _ ≤ C₀ ^ ((k : ℝ) / 2) * (D.w δ x * (A.weightedNorm 1 δ 0 u).toReal) := by gcongr
    _ = _ := by ring

theorem ps4_formNorm_add {k : ℕ} (w : Alt 3) (a b : Alt k) :
    formNorm w (a + b) ≤ formNorm w a + formNorm w b := by
  unfold formNorm
  rw [pullAlt_add]
  exact norm_add_le _ _

theorem ps4_pullAlt_smul {k : ℕ} (S : E7 →L[ℝ] E7) (c : ℝ) (a : Alt k) :
    pullAlt S (c • a) = c • pullAlt S a := by
  ext v; rfl

theorem ps4_formNorm_smul {k : ℕ} (w : Alt 3) (c : ℝ) (a : Alt k) :
    formNorm w (c • a) = |c| * formNorm w a := by
  unfold formNorm
  rw [ps4_pullAlt_smul, norm_smul, Real.norm_eq_abs]

theorem ps4_formNorm_self {w : Alt 3} (hw : IsPositive w) : formNorm w w = ‖(stdPhi : Alt 3)‖ := by
  have hwA : w = pullAlt ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := frame_spec hw
  show ‖pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) w‖ = _
  generalize frame w = A at hwA ⊢
  rw [hwA, pullAlt_symm_pullAlt]

theorem ps4_formNorm_E1 : ∃ c : ℝ, 0 ≤ c ∧ ∀ (w : Alt 3) (v : Alt 1), IsPositive w →
    formNorm w (pcnE1 w v) ≤ c * formNorm w v := by
  refine ⟨‖ghLw stdPhi‖, norm_nonneg (ghLw stdPhi), fun w v hw => ?_⟩
  have hwA : w = pullAlt ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := frame_spec hw
  have hfn : ∀ {k : ℕ} (X : Alt k), formNorm w X =
      ‖pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) X‖ := fun X => rfl
  set A : E7 ≃L[ℝ] E7 := frame w with hA
  set v' : Alt 1 := pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) v with hv'
  have hv : v = pullAlt (A : E7 →L[ℝ] E7) v' := by
    rw [hv', ← pullAlt_comp, ContinuousLinearEquiv.coe_symm_comp_coe, pullAlt_id]
  have hstd : IsPositive (stdPhi : Alt 3) := ⟨ContinuousLinearEquiv.refl ℝ E7, by simp⟩
  have e1 : pcnE1 w v = pullAlt (A : E7 →L[ℝ] E7) (pcnE1 stdPhi v') := by
    rw [← pcn_E1_pullAlt hstd A v', ← hwA, ← hv]
  rw [hfn (pcnE1 w v), e1, pullAlt_symm_pullAlt, hfn v]
  have := (ghLw stdPhi).le_opNorm v'
  rw [ghLw_apply] at this
  exact this

theorem ps4_formNorm_beta : ∃ c1 c2 : ℝ, 0 ≤ c1 ∧ 0 ≤ c2 ∧ ∀ (w : Alt 3) (v : Alt 1) (a : Alt 0),
    IsPositive w → formNorm w (pcnE1 w v + (a ![]) • w) ≤ c1 * formNorm w v + c2 * formNorm w a := by
  obtain ⟨c1, hc1, h1⟩ := ps4_formNorm_E1
  refine ⟨c1, ‖(stdPhi : Alt 3)‖, hc1, norm_nonneg _, fun w v a hw => ?_⟩
  refine (ps4_formNorm_add w _ _).trans ?_
  rw [ps4_formNorm_smul, ps4_formNorm_self hw]
  have ha : |a ![]| ≤ formNorm w a := by
    have h := ContinuousAlternatingMap.le_opNorm a ![]
    have e : formNorm w a = ‖a‖ := by
      unfold formNorm; rw [pcn_pullAlt_zero]
    rw [e, ← Real.norm_eq_abs]
    simpa using h
  have := h1 w v hw
  nlinarith [norm_nonneg (stdPhi : Alt 3), mul_le_mul_of_nonneg_right ha (norm_nonneg (stdPhi : Alt 3))]

theorem ps_piK4_mu_bound (H : L2Hyps D α δ) : ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ᶠ i in atTop,
    ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (v : S.V),
      ‖(D i).piK4 (H.κ i) (muGen (D i).φ (S.toVF v) (S.toFn v))‖ ≤ Ck * ‖v‖ := by
  obtain ⟨C₁, hC₁0, hκ1, -, hd⟩ := H.kernel.C₁
  obtain ⟨c1, c2, hc1, hc2, hbeta⟩ := ps4_formNorm_beta
  have hc₀ := H.G.c₀_pos
  set Kf : ℝ := (max H.G.C₀ 0) ^ (((1 : ℕ) : ℝ) / 2) with hKf
  set K0 : ℝ := (max H.G.C₀ 0) ^ (((0 : ℕ) : ℝ) / 2) with hK0
  have hKf0 : 0 ≤ Kf := Real.rpow_nonneg (le_max_right _ _) _
  have hK00 : 0 ≤ K0 := Real.rpow_nonneg (le_max_right _ _) _
  refine ⟨7 * (35 * ((c1 * Kf + c2 * K0) * C₁)), by positivity, Filter.Eventually.of_forall fun i S v => ?_⟩
  have hLb : 0 < (D i).Lb := (D i).gs_pos.trans ((D i).gs_lt.trans (D i).LT_lt)
  set V := S.toVF v with hV
  set u := S.toFn v with hu
  have hV1 : TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ (D i).φ V) := (S.c1V v).1
  have hu1 : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u := (S.c1V v).2
  have hfin := S.finV v
  have hnV := S.normV v
  set Nf := ((H.G.atlas i).weightedNorm 1 δ 0 (flatφ (D i).φ V)) with hNf
  set Nu := ((H.G.atlas i).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) with hNu
  have hNf_le : Nf.toReal ≤ ‖v‖ := by
    rw [hnV, ENNReal.toReal_add hfin.1 hfin.2]; linarith [ENNReal.toReal_nonneg (a := Nu)]
  have hNu_le : Nu.toReal ≤ ‖v‖ := by
    rw [hnV, ENNReal.toReal_add hfin.1 hfin.2]; linarith [ENNReal.toReal_nonneg (a := Nf)]
  set β : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 3 := fun x => atPoint (k := 3)
    (TauCeti.RoughForm.interior V (fun y => (Theta ((D i).φ y) : Alt 4))) x + u x • atPoint ((D i).φ) x with hβdef
  have hβ1 : TauCeti.IsSmoothForm 𝓘₇ 1 β := gh_F_smooth (D i).φ (D i).smooth (D i).positive V u hV1 hu1
  have hβeq : β = pcnEo (D i).φ (flatφ (D i).φ V) (TauCeti.RoughForm.ofFunction 𝓘₇ u) := (gh_F_eq (D i).φ V u).symm
  have hmu : muGen (D i).φ V u = TauCeti.mextDeriv β := rfl
  set Bv : ℝ := (c1 * Kf + c2 * K0) * ‖v‖ with hBv
  have hBv0 : 0 ≤ Bv := by positivity
  have hβb : ∀ x, formNorm ((D i).φ x) (β x) ≤ Bv * (D i).w δ x := by
    intro x
    have hw0 : 0 ≤ (D i).w δ x := Real.rpow_nonneg (div_pos ((D i).ρ_pos x) hLb).le _
    rw [hβeq]
    show formNorm ((D i).φ x) (pcnE1 ((D i).φ x) (atPoint (k := 1) (flatφ (D i).φ V) x) +
      (atPoint (k := 0) (TauCeti.RoughForm.ofFunction 𝓘₇ u) x ![]) • atPoint (k := 3) (D i).φ x) ≤ _
    refine (hbeta ((D i).φ x) _ _ ((D i).positive x)).trans ?_
    have h1 := ps4_formNorm_le_wn (H.G.atlas i) hc₀ (flatφ (D i).φ V) δ hfin.1 x
    have h2 := ps4_formNorm_le_wn (H.G.atlas i) hc₀ (TauCeti.RoughForm.ofFunction 𝓘₇ u) δ hfin.2 x
    have h1' : formNorm ((D i).φ x) (flatφ (D i).φ V x) ≤ Kf * (D i).w δ x * ‖v‖ :=
      h1.trans (mul_le_mul_of_nonneg_left hNf_le (by positivity))
    have h2' : formNorm ((D i).φ x) (TauCeti.RoughForm.ofFunction 𝓘₇ u x) ≤ K0 * (D i).w δ x * ‖v‖ :=
      h2.trans (mul_le_mul_of_nonneg_left hNu_le (by positivity))
    calc _ ≤ c1 * (Kf * (D i).w δ x * ‖v‖) + c2 * (K0 * (D i).w δ x * ‖v‖) :=
          add_le_add (mul_le_mul_of_nonneg_left h1' hc1) (mul_le_mul_of_nonneg_left h2' hc2)
      _ = Bv * (D i).w δ x := by simp only [hBv]; ring
  have hstep : ∀ a : Fin 7, |(((D i).piK4 (H.κ i)) (muGen (D i).φ V u)) a| ≤ 35 * (Bv * C₁) := by
    intro a
    have hκa : TauCeti.IsSmoothForm 𝓘₇ 1 (H.κ i a) := (H.kernel.smooth i a).of_le (by simp)
    rw [G2Datum.piK4_apply, hmu]
    have hst := SolvJetAux.ps_stokes_pair (D i) (H.κ i a) β hκa hβ1
    rw [hst]
    have hτ : 0 < |(D i).τ₀| := abs_pos.2 (D i).τ₀_ne
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hτ.le)]
    have hint : ‖∫ z, siaI (D i) β (TauCeti.mextDeriv (H.κ i a)) z.ofWithMetric ∂Models.normVol (D i)‖ ≤
        35 * (Bv * (C₁ * |(D i).τ₀|)) := by
      refine (norm_integral_le_lintegral_norm _).trans ?_
      have hle : ∀ z : TauCeti.WithMetric (formMetric (D i)), ENNReal.ofReal ‖siaI (D i) β (TauCeti.mextDeriv (H.κ i a)) z.ofWithMetric‖ ≤
          ENNReal.ofReal (35 * Bv) * ENNReal.ofReal (formNorm ((D i).φ z.ofWithMetric)
            (atPoint (k := 4) (TauCeti.mextDeriv (H.κ i a)) z.ofWithMetric) * (D i).w δ z.ofWithMetric) := by
        intro z
        rw [← ENNReal.ofReal_mul (by positivity), Real.norm_eq_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := sia_topRatio_wedge_le ((D i).positive z.ofWithMetric) (atPoint (k := 3) β z.ofWithMetric)
          (atPoint (k := 4) (TauCeti.mextDeriv (H.κ i a)) z.ofWithMetric)
        have h2 : formNorm ((D i).φ z.ofWithMetric) (atPoint (k := 3) β z.ofWithMetric) ≤
            Bv * (D i).w δ z.ofWithMetric := hβb _
        have h3 : 0 ≤ formNorm ((D i).φ z.ofWithMetric) (atPoint (k := 4) (TauCeti.mextDeriv (H.κ i a)) z.ofWithMetric) :=
          norm_nonneg _
        refine h1.trans ?_
        have := mul_le_mul_of_nonneg_right h2 h3
        nlinarith [this]
      have hl : ∫⁻ z, ENNReal.ofReal ‖siaI (D i) β (TauCeti.mextDeriv (H.κ i a)) z.ofWithMetric‖ ∂Models.normVol (D i) ≤
          ENNReal.ofReal (35 * Bv) * ENNReal.ofReal (C₁ * |(D i).τ₀|) := by
        calc _ ≤ ∫⁻ z, ENNReal.ofReal (35 * Bv) * ENNReal.ofReal (formNorm ((D i).φ z.ofWithMetric)
              (atPoint (k := 4) (TauCeti.mextDeriv (H.κ i a)) z.ofWithMetric) * (D i).w δ z.ofWithMetric) ∂Models.normVol (D i) :=
              lintegral_mono hle
          _ = ENNReal.ofReal (35 * Bv) * ∫⁻ z, ENNReal.ofReal (formNorm ((D i).φ z.ofWithMetric)
              (atPoint (k := 4) (TauCeti.mextDeriv (H.κ i a)) z.ofWithMetric) * (D i).w δ z.ofWithMetric) ∂Models.normVol (D i) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ _ := by gcongr; exact hd i a
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [← ENNReal.ofReal_mul (by positivity)] at hl
      exact hl.trans (le_of_eq (by congr 1; ring))
    rw [← Real.norm_eq_abs]
    calc |(D i).τ₀|⁻¹ * ‖∫ z, siaI (D i) β (TauCeti.mextDeriv (H.κ i a)) z.ofWithMetric ∂Models.normVol (D i)‖ ≤
        |(D i).τ₀|⁻¹ * (35 * (Bv * (C₁ * |(D i).τ₀|))) := mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hτ.le)
      _ = 35 * (Bv * C₁) := by field_simp
  refine (sia_norm_le_sum _).trans ?_
  calc ∑ a : Fin 7, |(((D i).piK4 (H.κ i)) (muGen (D i).φ V u)) a| ≤ ∑ _a : Fin 7, 35 * (Bv * C₁) :=
        Finset.sum_le_sum fun a _ => hstep a
    _ = 7 * (35 * ((c1 * Kf + c2 * K0) * C₁)) * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp only [nsmul_eq_mul, hBv]; push_cast; ring

end Existence
end EinsteinSmallDiameter
