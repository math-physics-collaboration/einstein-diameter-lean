import EinsteinSmallDiameter.Existence.LocalScaledParts
import EinsteinSmallDiameter.Existence.LocalScaledAux

/-!
# The scaled local estimate in the chart-local weighted norms, Route A gauge

The estimate: `‖η‖_{C^{1,α}_δ} ≤ C(‖Pη‖_{C^{0,α}_{δ;1}} + ‖dΘ'η‖_{C^{0,α}_{δ;1}} +
‖𝔤*η‖_{C^{0,α}_{δ;1}} + ‖η‖_{C^0_δ})`, with `C = C(α, c₀, C₀)`, for `|τ₀|L_b ≤ 1`, `δ ∈ [-1,0]`.
The definitions (`gaugeForm`, `dThetaPrime`, `gaugeT`, `weightedNormOn`) are in `LocalScaledDefs.lean`;
the two analytic parts are in `LocalScaledParts.lean`. Lemma: `lem_localscaled`.
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "R7" => EuclideanSpace ℝ (Fin 7)

set_option maxHeartbeats 800000 in
/-- **Lemma (scaled local estimate, half-ball form, Route A).** For `0 < α < 1`, `0 < c₀ < 1`, `C₀`
there is `C` such that for every datum `D` with `|τ₀| L_b ≤ 1`, scale atlas with constants
`c₀, C₀, α`, `δ ∈ [-1, 0]` and `C¹` 3-form `η` with finite `C^{1,α}_δ` norm:
`‖η‖_{C^{1,α}_δ}(half balls) ≤ C (‖Pη‖_{C^{0,α}_{δ;1}} + ‖dΘ'η‖_{C^{0,α}_{δ;1}}
  + ‖𝔤*(𝖳η)‖_{C^{0,α}_{δ;1}} + ‖η‖_{C^0_δ})`.
Proof: in the chart `Φ_x` rescaled by `ρ(x)` the three components become, by naturality
(`chartReading_mextDeriv`, `Theta_pullAlt`, frame transport), the operator `𝒟_{𝖳,φ_x}` of the
form `φ_x = ρ(x)^{-3}Φ_x^*φ` with constant `ρ(x)τ₀` (`|ρτ₀| ≤ 1`); its principal coefficients are
the frame transport of `dTSymbol` (`DTFactor.lean`) by `frame (φ_x(p))`, with left factor the
transport of `dTFactor` and `g = g_{φ_x}`; `isCompact_admissible` and `form_bound` give uniform
`C^{1,α}` bounds on these coefficients and ellipticity constants depending on `C₀`; then
`dirac_interior_estimate` on balls of radius `c₀/4` centred in `B_{c₀/2}` (rescaled to the unit
ball, `holderENormOn_comp_smul`); weights: `ρ` varies by a factor 2 on `Φ_x(B)` (`rho_compare`),
so `w_δ` by `2^{|δ|} ≤ 2`; the `C^0_δ` term from `formNorm_le_chartReading`-type comparison
(`metric_equiv`). Split into "chart expression of `𝒟_𝖳`" and
"estimate". -/
theorem lem_localscaled {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hc₀1 : c₀ < 1) :
    ∃ C : ℝ≥0, ∀ (D : G2Datum) (A : ScaleAtlas D c₀ C₀ α), |D.τ₀| * D.Lb ≤ 1 →
      ∀ δ ∈ Icc (-1 : ℝ) 0, ∀ η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3,
        TauCeti.IsSmoothForm 𝓘₇ 1 η → A.weightedNorm 1 δ 0 η ≠ ⊤ →
        A.weightedNormOn (c₀ / 2) 1 δ 0 η ≤
          C * (A.weightedNorm 0 δ 1 (D.P η) + A.weightedNorm 0 δ 1 (D.dThetaPrime η) +
            A.weightedNorm 0 δ 1 (D.gaugeT η) + ScaleAtlas.weightedSupNorm D δ η) := by
  obtain ⟨Λ, hΛ, cf, hcf⟩ := dt_chart_system' (C₀ := C₀) hc₀ hα hα1.le
  obtain ⟨Ce, hCe0, hCe⟩ := localscaled_euclid hα hα1 hc₀ hc₀1 hΛ
  set Tc : ℝ := ‖(cf.symm : EuclideanSpace ℝ (Fin 35) →L[ℝ] Alt 3)‖ with hTc
  set q : ℝ := C₀ ^ ((3 : ℝ) / 2) with hq
  set K : ℝ := Tc * (1 + 2 * Ce) * (2 * ‖(cf : Alt 3 →L[ℝ] EuclideanSpace ℝ (Fin 35))‖ * q + 2 * Λ)
    with hK
  refine ⟨K.toNNReal + 1, ?_⟩
  intro D A hτ δ hδ η hη hfin
  unfold ScaleAtlas.weightedNormOn
  refine iSup_le fun x => ?_
  have hC0 := A.C₀_pos hc₀ x
  have hq0 : 0 ≤ q := Real.rpow_nonneg hC0.le _
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  set W : ℝ := (D.w δ x)⁻¹ with hW
  have hW0 : 0 < W := by
    rw [hW, ScaleAtlas.w_inv_eq (D := D)]
    exact Real.rpow_pos_of_pos (div_pos (D.ρ_pos x) hLb) _
  have hρ0 : D.ρ x ^ (0 : ℝ) = 1 := Real.rpow_zero _
  rw [hρ0, mul_one]
  set nP := A.weightedNorm 0 δ 1 (D.P η) with hnP
  set nD := A.weightedNorm 0 δ 1 (D.dThetaPrime η) with hnD
  set nG := A.weightedNorm 0 δ 1 (D.gaugeT η) with hnG
  set S := ScaleAtlas.weightedSupNorm D δ η with hS
  have hCne : ((K.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  by_cases hT : nP + nD + nG + S = ⊤
  · rw [hT, ENNReal.mul_top hCne]; exact le_top
  have hS' : S ≠ ⊤ := fun h => hT (by rw [h]; simp)
  have hnG' : nG ≠ ⊤ := fun h => hT (by rw [h]; simp)
  have hnD' : nD ≠ ⊤ := fun h => hT (by rw [h]; simp)
  have hnP' : nP ≠ ⊤ := fun h => hT (by rw [h]; simp)
  obtain ⟨Ah, Kh, gh, Bh, F, hsys⟩ := hcf D A hτ η hη x δ
  dsimp only at hsys
  obtain ⟨hAc, hKc, hbd, hAH, hKH, hBH, hcl, hsym, hell, heq, hFb⟩ := hsys
  set Tf : ℝ := Λ * (nP.toReal + nD.toReal + nG.toReal) with hTf
  have hTf0 : 0 ≤ Tf := by positivity
  have hFb' : ENNReal.ofReal W * holderENormOn 0 α (ball 0 c₀) (fun q => F (show R7 from q)) ≤
      ENNReal.ofReal Tf := by
    refine hFb.trans (le_of_eq ?_)
    rw [hTf, ENNReal.ofReal_mul hΛ.le, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_toReal hnP',
      ENNReal.ofReal_toReal hnD', ENNReal.ofReal_toReal hnG']
  set Mf : ℝ := Tf / W with hMf
  have hMf0 : 0 ≤ Mf := by positivity
  have hHF : holderENormOn 0 α (ball 0 c₀) (fun q => F (show R7 from q)) ≤ ENNReal.ofReal Mf := by
    rw [hMf, ENNReal.ofReal_div_of_pos hW0]
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp [hW0])) (Or.inl (by simp))]
    rwa [mul_comm]
  rw [holderENormOn_zero_eq] at hHF
  have hMfb : ∀ p ∈ ball (0 : R7) c₀, ‖F p‖ ≤ Mf := by
    intro p hp
    have h1 : ENNReal.ofReal ‖F p‖ ≤ ENNReal.ofReal Mf := by
      refine le_trans ?_ (le_trans le_self_add hHF)
      calc ENNReal.ofReal ‖F p‖ = ‖F p‖ₑ := ofReal_norm _
        _ ≤ _ := le_iSup₂ (f := fun (p : E7) (_ : p ∈ ball (0 : E7) c₀) =>
          ‖F (show R7 from p)‖ₑ) (show E7 from p) hp
    exact (ENNReal.ofReal_le_ofReal_iff hMf0).1 h1
  have hFH : HolderOnWith Mf.toNNReal α F (ball 0 c₀) := by
    intro p hp q hq
    have h1 := edist_le_holder_domRestrict (α := α) (s := ball (0 : E7) c₀)
      (fun q => F (show R7 from q)) hp hq
    refine h1.trans ?_
    have h2 : eHolderNorm α ((ball (0 : E7) c₀).domRestrict (fun q => F (show R7 from q))) ≤
        ENNReal.ofReal Mf := le_trans le_add_self hHF
    exact mul_le_mul' h2 le_rfl
  set tS : ℝ := S.toReal with htS
  have htS0 : 0 ≤ tS := ENNReal.toReal_nonneg
  set nc : ℝ := ‖(cf : Alt 3 →L[ℝ] EuclideanSpace ℝ (Fin 35))‖ with hnc
  set mu : ℝ := 2 * nc * q * tS / W with hmu
  have hnc0 : 0 ≤ nc := norm_nonneg (cf : Alt 3 →L[ℝ] EuclideanSpace ℝ (Fin 35))
  have hmu0 : 0 ≤ mu := by positivity
  have hMub : ∀ p ∈ ball (0 : R7) c₀,
      ‖cf ((D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η (show E7 from p))‖ ≤ mu := by
    intro p hp
    have h1 := A.norm_reading_le_formNorm hc₀ η x p hp
    have hcomp := A.rho_compare x p hp
    have hWy : W ≤ 2 * (D.w δ (A.chart x p))⁻¹ :=
      w_inv_le_two_mul D hδ (by linarith [hcomp.1])
    have hfn0 : 0 ≤ formNorm (D.φ (A.chart x p)) (atPoint η (A.chart x p)) := by
      exact norm_nonneg _
    have hy : ENNReal.ofReal ((D.w δ (A.chart x p))⁻¹ *
        formNorm (D.φ (A.chart x p)) (η (A.chart x p))) ≤ S :=
      le_iSup (fun y => ENNReal.ofReal ((D.w δ y)⁻¹ * formNorm (D.φ y) (η y))) (A.chart x p)
    have hy' : (D.w δ (A.chart x p))⁻¹ * formNorm (D.φ (A.chart x p)) (atPoint η (A.chart x p)) ≤ tS :=
      (ENNReal.ofReal_le_iff_le_toReal hS').1 hy
    have hc1 : ‖cf ((D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η (show E7 from p))‖ ≤
        nc * ‖(D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η (show E7 from p)‖ :=
      (cf : Alt 3 →L[ℝ] EuclideanSpace ℝ (Fin 35)).le_opNorm _
    rw [hmu, le_div_iff₀ hW0]
    have h2 : W * ‖(D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η (show E7 from p)‖ ≤
        W * (q * formNorm (D.φ (A.chart x p)) (atPoint η (A.chart x p))) :=
      mul_le_mul_of_nonneg_left h1 hW0.le
    calc ‖cf ((D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η (show E7 from p))‖ * W
        ≤ nc * ‖(D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η (show E7 from p)‖ * W :=
          mul_le_mul_of_nonneg_right hc1 hW0.le
      _ = nc * (W * ‖(D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η (show E7 from p)‖) := by ring
      _ ≤ nc * (W * (q * formNorm (D.φ (A.chart x p)) (atPoint η (A.chart x p)))) :=
          mul_le_mul_of_nonneg_left h2 hnc0
      _ = nc * q * (W * formNorm (D.φ (A.chart x p)) (atPoint η (A.chart x p))) := by ring
      _ ≤ nc * q * (2 * ((D.w δ (A.chart x p))⁻¹ *
            formNorm (D.φ (A.chart x p)) (atPoint η (A.chart x p)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hnc0 hq0)
          calc W * formNorm (D.φ (A.chart x p)) (atPoint η (A.chart x p))
              ≤ (2 * (D.w δ (A.chart x p))⁻¹) * formNorm (D.φ (A.chart x p)) (atPoint η (A.chart x p)) :=
                mul_le_mul_of_nonneg_right hWy hfn0
            _ = _ := by ring
      _ ≤ nc * q * (2 * tS) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hnc0 hq0)
      _ = 2 * nc * q * tS := by ring
  have hu_cd : ContDiffOn ℝ 1 (fun p : R7 => cf ((D.ρ x)⁻¹ ^ 3 •
      chartReading (A.chart x) η (show E7 from p))) (ball 0 c₀) :=
    cf.contDiff.comp_contDiffOn ((chartReading_contDiffOn D A η hη x).const_smul _)
  have hFH' : HolderOnWith Mf.toNNReal α F (ball 0 c₀) := hFH
  obtain ⟨hk1, hk2⟩ := hCe hAc hKc hu_cd hbd hAH hKH hBH hcl hsym hell heq hMub hMfb hFH'
  rw [Real.coe_toNNReal _ hMf0] at hk1 hk2
  set u : R7 → EuclideanSpace ℝ (Fin 35) := fun p => cf ((D.ρ x)⁻¹ ^ 3 •
      chartReading (A.chart x) η (show E7 from p)) with hu
  set X : ℝ := mu + Mf + Mf with hX
  have hX0 : 0 ≤ X := by positivity
  set Tc' : ℝ := Tc with hTc'
  have hTc0 : 0 ≤ Tc := norm_nonneg (cf.symm : EuclideanSpace ℝ (Fin 35) →L[ℝ] Alt 3)
  have hg : (fun p : E7 => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η p) =
      (cf.symm : EuclideanSpace ℝ (Fin 35) →L[ℝ] Alt 3) ∘ (fun p : E7 => u (show R7 from p)) := by
    funext p; simp [hu]
  have hsub : ball (0 : R7) (c₀ / 2) ⊆ ball 0 c₀ := ball_subset_ball (by linarith)
  have hgb : ∀ p ∈ ball (0 : E7) (c₀ / 2),
      ‖(D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η p‖ ≤ Tc * mu := by
    intro p hp
    have := congrFun hg p
    rw [this]
    refine ((cf.symm : EuclideanSpace ℝ (Fin 35) →L[ℝ] Alt 3).le_opNorm _).trans ?_
    exact mul_le_mul_of_nonneg_left (hMub p (hsub hp)) hTc0
  have hdg : ∀ p : E7, fderiv ℝ (fun p : E7 => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η p) p =
      (cf.symm : EuclideanSpace ℝ (Fin 35) →L[ℝ] Alt 3).comp (fderiv ℝ u p) := by
    intro p
    rw [hg]
    exact cf.symm.comp_fderiv
  have hgd : ∀ p ∈ ball (0 : E7) (c₀ / 2),
      ‖fderiv ℝ (fun p : E7 => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η p) p‖ ≤
        Tc * (Ce * X) := by
    intro p hp
    rw [hdg]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hk1 p hp) hTc0
  have hgH : HolderOnWith (Tc * (Ce * X)).toNNReal α
      (fderiv ℝ (fun p : E7 => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η p))
      (ball (0 : E7) (c₀ / 2)) := by
    refine holderOnWith_of_dist_le' fun p hp q hq => ?_
    rw [Real.coe_toNNReal _ (by positivity), hdg, hdg]
    have h := dist_le_of_holderOnWith' hk2 hp hq
    rw [Real.coe_toNNReal _ (by positivity)] at h
    refine le_trans (dist_comp_le (cf.symm : EuclideanSpace ℝ (Fin 35) →L[ℝ] Alt 3) _ _) ?_
    calc _ ≤ Tc * (Ce * X * dist p q ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left h hTc0
      _ = _ := by ring
  have hfin := holderENormOn_one_le_of_bounds hgb hgd hgH
  have hWmu : W * mu = 2 * nc * q * tS := by rw [hmu]; field_simp
  have hWMf : W * Mf = Tf := by rw [hMf]; field_simp
  set Y : ℝ := nP.toReal + nD.toReal + nG.toReal with hY
  have hY0 : 0 ≤ Y := by positivity
  have hWX : W * X = 2 * nc * q * tS + 2 * (Λ * Y) := by
    rw [hX]; nlinarith [hWmu, hWMf, hTf]
  have hreal : W * (Tc * mu + Tc * (Ce * X) + Tc * (Ce * X)) ≤ K * (Y + tS) := by
    have e : K * (Y + tS) - W * (Tc * mu + Tc * (Ce * X) + Tc * (Ce * X)) =
        Tc * ((1 + 2 * Ce) * (2 * nc * q * Y + 2 * Λ * tS) + 2 * Λ * Y) := by
      have h1 : W * (Tc * mu + Tc * (Ce * X) + Tc * (Ce * X)) =
          Tc * (W * mu) + 2 * Tc * Ce * (W * X) := by ring
      rw [h1, hWmu, hWX, hK]; ring
    have : 0 ≤ Tc * ((1 + 2 * Ce) * (2 * nc * q * Y + 2 * Λ * tS) + 2 * Λ * Y) := by
      have : 0 ≤ nc * q := mul_nonneg hnc0 hq0
      positivity
    linarith
  have hKnn : 0 ≤ K := by
    rw [hK]
    have : 0 ≤ nc * q := mul_nonneg hnc0 hq0
    positivity
  calc ENNReal.ofReal W * holderENormOn 1 α (ball 0 (c₀ / 2))
        (fun p => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η p)
      ≤ ENNReal.ofReal W * (ENNReal.ofReal (Tc * mu) + ENNReal.ofReal (Tc * (Ce * X)) +
          ENNReal.ofReal (Tc * (Ce * X))) := by gcongr
    _ = ENNReal.ofReal (W * (Tc * mu + Tc * (Ce * X) + Tc * (Ce * X))) := by
        rw [ENNReal.ofReal_mul hW0.le, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (K * (Y + tS)) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal K * (nP + nD + nG + S) := by
        rw [ENNReal.ofReal_mul hKnn, hY, htS, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_toReal hnP',
          ENNReal.ofReal_toReal hnD', ENNReal.ofReal_toReal hnG', ENNReal.ofReal_toReal hS']
    _ ≤ ((K.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) * (nP + nD + nG + S) := by
        gcongr
        rw [ENNReal.ofReal]
        exact_mod_cast le_self_add

end Existence
end EinsteinSmallDiameter
