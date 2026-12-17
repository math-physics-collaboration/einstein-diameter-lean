import EinsteinSmallDiameter.Existence.G2Frame
import EinsteinSmallDiameter.Existence.Data

/-!
# Elementary properties of the weighted norms ((N3), (N4), and the
comparison of `C^0_δ` with the chart norm used in the uniform estimate for three-forms)

Lemmas: `weightedNorm_succ_le` (N4), `weightedNorm_le_of_nonpos` and
`weightedNorm_zero_le_of_nonpos` (N3), `formNorm_le_chartReading`,
`weightedSupNorm_le_weightedNorm`.

(N1) for `k = 1` and (N2) at the manifold level are stated with block U (they need the chart
transition lemma, the scaled local estimate); their Euclidean content is in `HolderBall.lean`.
-/

open Metric
open scoped NNReal ENNReal Manifold

namespace EinsteinSmallDiameter
namespace Existence

namespace G2Datum

variable (D : G2Datum)

/-- `g_s ≤ ρ ≤ L_b`, in particular `ρ > 0`. Proved. -/
theorem gs_le_ρ (x : D.M) : D.gs ≤ D.ρ x := by
  unfold ρ
  exact le_min (le_max_right _ _) (D.gs_lt.le.trans D.LT_lt.le)

/-- `ρ ≤ L_b`. Proved. -/
theorem ρ_le_Lb (x : D.M) : D.ρ x ≤ D.Lb := min_le_right _ _

/-- `ρ > 0`. Proved. -/
theorem ρ_pos (x : D.M) : 0 < D.ρ x := D.gs_pos.trans_le (D.gs_le_ρ x)

end G2Datum

/-- Helper (linear algebra of `formNorm_le_chartReading`): if `E = r A' B₀` satisfies
`C⁻¹|v|² ≤ |E v|²`, then `‖(A'⁻¹)^*η‖ ≤ C^{k/2} ‖r^k B₀^*η‖`. -/
theorem norm_pullAlt_symm_le_aux {k : ℕ} (A' B0 : E7 ≃L[ℝ] E7) {r : ℝ} (hr : 0 < r) (η : Alt k)
    {C : ℝ} (hC : 0 < C)
    (hE : ∀ v, C⁻¹ * ‖v‖ ^ 2 ≤ ‖r • A' (B0 v)‖ ^ 2) :
    ‖pullAlt ((A'.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η‖ ≤
      C ^ ((k : ℝ) / 2) *
        ‖r ^ k • η.compContinuousLinearMap ((B0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)‖ := by
  set Einv : E7 →L[ℝ] E7 := ((B0.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp
    (((A'.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp (r⁻¹ • ContinuousLinearMap.id ℝ E7)) with hEinv
  have hEv : ∀ w, ‖Einv w‖ ≤ Real.sqrt C * ‖w‖ := by
    intro w
    have h1 := hE (Einv w)
    have h2 : r • A' (B0 (Einv w)) = w := by
      simp [Einv, smul_smul, hr.ne']
    rw [h2] at h1
    have h3 : ‖Einv w‖ ^ 2 ≤ C * ‖w‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 hC.le
      rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at this
    calc ‖Einv w‖ = Real.sqrt (‖Einv w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (C * ‖w‖ ^ 2) := Real.sqrt_le_sqrt h3
      _ = _ := by rw [Real.sqrt_mul hC.le, Real.sqrt_sq (norm_nonneg _)]
  have hnorm : ‖Einv‖ ≤ Real.sqrt C := ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hEv
  have hid : pullAlt ((A'.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η =
      (r ^ k • η.compContinuousLinearMap ((B0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)).compContinuousLinearMap
        Einv := by
    ext v
    simp only [pullAlt_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply]
    have : (fun i => (B0 : E7 ≃L[ℝ] E7) (Einv (v i))) = fun i => r⁻¹ • A'.symm (v i) := by
      ext i; simp [Einv]
    have e : η (⇑((B0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ∘ ⇑Einv ∘ v) =
        η (fun i => r⁻¹ • A'.symm (v i)) := congrArg η this
    rw [e]
    have e2 := η.toContinuousMultilinearMap.map_smul_univ (fun _ => r⁻¹) (fun i => A'.symm (v i))
    have e3 : η (fun i => r⁻¹ • A'.symm (v i)) = (r⁻¹) ^ k * η (fun i => A'.symm (v i)) := by
      simpa using e2
    rw [e3, smul_eq_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne']
    simp
  rw [hid]
  refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Fintype.card_fin]
  have hk : C ^ ((k : ℝ) / 2) = Real.sqrt C ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hC.le]; congr 1; ring
  rw [hk, mul_comm]
  gcongr

namespace ScaleAtlas

variable {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)

/-- Helper: termwise comparison of weights gives comparison of weighted norms. -/
theorem weightedNorm_le_mul_aux {k : ℕ} (j : ℕ) (δ m δ' m' : ℝ) (C : ℝ≥0∞)
    (u : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ k)
    (h : ∀ x, ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ m) ≤
      C * ENNReal.ofReal ((D.w δ' x)⁻¹ * D.ρ x ^ m')) :
    A.weightedNorm j δ m u ≤ C * A.weightedNorm j δ' m' u := by
  unfold weightedNorm
  rw [ENNReal.mul_iSup]
  refine iSup_le fun x => le_iSup_of_le x ?_
  calc _ ≤ (C * ENNReal.ofReal ((D.w δ' x)⁻¹ * D.ρ x ^ m')) * _ :=
        by gcongr; exact h x
    _ = _ := mul_assoc _ _ _

/-- Helper: `w_δ⁻¹ = (ρ/L_b)^{-δ}`. -/
theorem w_inv_eq (δ : ℝ) (x : D.M) : (D.w δ x)⁻¹ = (D.ρ x / D.Lb) ^ (-δ) := by
  unfold G2Datum.w
  rw [Real.rpow_neg (div_nonneg (D.ρ_pos x).le (D.gs_pos.trans (D.gs_lt.trans D.LT_lt)).le)]


/-- **Lemma, (N4).** `‖u‖_{C^{j,α}_{δ;m+1}} ≤ L_b ‖u‖_{C^{j,α}_{δ;m}}` (because `ρ ≤ L_b`).
Proof: termwise in the `iSup` (`iSup_le`, `le_iSup_of_le`, `ENNReal.mul_le_mul`):
`w⁻¹ ρ^{m+1} = ρ · (w⁻¹ ρ^m) ≤ L_b · (w⁻¹ ρ^m)` (`Real.rpow_add` with `ρ > 0`,
`G2Datum.ρ_pos`, `G2Datum.ρ_le_Lb`; `w > 0` as a positive power), `ENNReal.ofReal_mul`,
`ENNReal.mul_iSup`. -/
theorem weightedNorm_succ_le {k : ℕ} (j : ℕ) (δ m : ℝ) (u : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ k) :
    A.weightedNorm j δ (m + 1) u ≤ ENNReal.ofReal D.Lb * A.weightedNorm j δ m u := by
  refine A.weightedNorm_le_mul_aux j δ (m + 1) δ m _ u fun x => ?_
  have hLb : 0 ≤ D.Lb := (D.gs_pos.trans (D.gs_lt.trans D.LT_lt)).le
  rw [← ENNReal.ofReal_mul hLb]
  apply ENNReal.ofReal_le_ofReal
  have hρ := D.ρ_pos x
  have hw : 0 ≤ (D.w δ x)⁻¹ := by
    unfold G2Datum.w
    exact inv_nonneg.2 (Real.rpow_nonneg (div_nonneg hρ.le hLb) _)
  have hp : 0 ≤ D.ρ x ^ m := Real.rpow_nonneg hρ.le _
  rw [Real.rpow_add hρ, Real.rpow_one]
  have := D.ρ_le_Lb x
  have h2 : 0 ≤ (D.w δ x)⁻¹ * D.ρ x ^ m := mul_nonneg hw hp
  nlinarith

/-- **Lemma, (N3) first half.** For `δ ≤ 0`: `‖u‖_{C^{j,α}_{δ;m}} ≤ ‖u‖_{C^{j,α}_{0;m}}`
(`w_δ ≥ 1` since `ρ/L_b ≤ 1` and `δ ≤ 0`: `Real.one_le_rpow_of_pos_of_le_one_of_nonpos`;
`w_0 = 1`). -/
theorem weightedNorm_le_of_nonpos {k : ℕ} (j : ℕ) {δ : ℝ} (hδ : δ ≤ 0) (m : ℝ)
    (u : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ k) :
    A.weightedNorm j δ m u ≤ A.weightedNorm j 0 m u := by
  have := A.weightedNorm_le_mul_aux j δ m 0 m 1 u fun x => ?_
  · simpa using this
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  have hρ := D.ρ_pos x
  have h0 : (D.w 0 x)⁻¹ = 1 := by simp [G2Datum.w]
  rw [h0, one_mul, one_mul, w_inv_eq]
  apply ENNReal.ofReal_le_ofReal
  have : (D.ρ x / D.Lb) ^ (-δ) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hρ.le hLb.le) ((div_le_one hLb).2 (D.ρ_le_Lb x)) (by linarith)
  have hp : 0 ≤ D.ρ x ^ m := Real.rpow_nonneg hρ.le _
  nlinarith

/-- **Lemma, (N3) second half.** For `δ ≤ 0`:
`‖u‖_{C^{j,α}_{0;m}} ≤ (L_b/g_s)^{|δ|} ‖u‖_{C^{j,α}_{δ;m}}` (`w_δ ≤ (L_b/g_s)^{|δ|}` because
`ρ/L_b ≥ g_s/L_b`, `Real.rpow_le_rpow_of_exponent_nonpos`-type monotonicity, and
`(g_s/L_b)^δ = (L_b/g_s)^{|δ|}` for `δ ≤ 0`). This is where the loss `W_δ` of the conditional existence theorem
comes from. -/
theorem weightedNorm_zero_le_of_nonpos {k : ℕ} (j : ℕ) {δ : ℝ} (hδ : δ ≤ 0) (m : ℝ)
    (u : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ k) :
    A.weightedNorm j 0 m u ≤
      ENNReal.ofReal ((D.Lb / D.gs) ^ |δ|) * A.weightedNorm j δ m u := by
  refine A.weightedNorm_le_mul_aux j 0 m δ m _ u fun x => ?_
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  have hρ := D.ρ_pos x
  have h0 : (D.w 0 x)⁻¹ = 1 := by simp [G2Datum.w]
  rw [h0, one_mul, w_inv_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hLb.le D.gs_pos.le) _)]
  apply ENNReal.ofReal_le_ofReal
  rw [abs_of_nonpos hδ, ← mul_assoc, ← Real.mul_rpow (div_nonneg hLb.le D.gs_pos.le)
    (div_nonneg hρ.le hLb.le)]
  have h1 : 1 ≤ D.Lb / D.gs * (D.ρ x / D.Lb) := by
    have : D.Lb / D.gs * (D.ρ x / D.Lb) = D.ρ x / D.gs := by field_simp
    rw [this, le_div_iff₀ D.gs_pos]; simpa using D.gs_le_ρ x
  have := Real.one_le_rpow h1 (by linarith : 0 ≤ -δ)
  have hp : 0 ≤ D.ρ x ^ m := Real.rpow_nonneg hρ.le _
  nlinarith

/-- Helper: `C₀ > 0` as soon as the manifold has a point (from `metric_equiv` at `p = 0`). -/
theorem C₀_pos (A : ScaleAtlas D c₀ C₀ α) (hc₀ : 0 < c₀) (x : D.M) : 0 < C₀ := by
  have hm := A.metric_equiv x 0 (mem_ball_self hc₀) (E7.e 0)
  set F := frame ((D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) D.φ 0)
  have hv : E7.e 0 ≠ 0 := fun h => by
    have := congrArg (E7.coord 0) h
    simp at this
  have h2 : 0 < ‖F (E7.e 0)‖ ^ 2 := by
    have : F (E7.e 0) ≠ 0 := fun h => hv (F.injective (by simpa using h))
    positivity
  have h3 : 0 < ‖E7.e 0‖ ^ 2 := by positivity
  by_contra hneg
  replace hneg := not_lt.1 hneg
  nlinarith [hm.2]

/-- **Lemma (pointwise size from the chart reading).** For every `x`,
`|u(x)|_{g_φ} ≤ C₀^{k/2} ‖(ρ(x)^{-k} Φ_x^*u)(0)‖`.
Proof: with `B₀ = DΦ_x(0)` (invertible, `isInvertible`) and `φ(x) = A^*φ₀` (`frame_spec`),
`φ_x(0) = ρ(x)^{-3} B₀^*φ(x) = (ρ(x)⁻¹ A B₀)^*φ₀`, so `ρ(x)⁻¹ A B₀` is a frame of `φ_x(0)`; the
reading is `β = (ρ⁻¹B₀)^*u(x)` (multilinearity), and `(A⁻¹)^*u(x) = ((ρ⁻¹AB₀)⁻¹)^*β`, so
`formNorm φ(x) u(x) = formNorm φ_x(0) β` (`formNorm_eq`); `metric_equiv` at `p = 0` (with
`norm_frame_apply_eq`) gives `‖(ρ⁻¹AB₀)⁻¹‖ ≤ C₀^{1/2}`, and
`‖β ∘ L‖ ≤ ‖β‖ ‖L‖^k` (`ContinuousMultilinearMap.opNorm_le_bound`). Uses `0 < c₀` so that
`0 ∈ B`. -/
theorem formNorm_le_chartReading (hc₀ : 0 < c₀) {k : ℕ}
    (u : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ k) (x : D.M) :
    formNorm (D.φ x) (atPoint u x) ≤
      C₀ ^ ((k : ℝ) / 2) * ‖(D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u 0‖ := by
  set Φ := A.chart x with hΦ
  obtain ⟨B0', hB0⟩ := A.isInvertible x 0 (mem_ball_self hc₀)
  let B0 : E7 ≃L[ℝ] E7 := B0'
  have hB0' : ∀ v : E7, B0 v = mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ 0 v := fun v => by
    show B0' v = _
    rw [← hB0]; rfl
  set r := (D.ρ x)⁻¹ with hr
  have hrpos : 0 < r := inv_pos.2 (D.ρ_pos x)
  obtain ⟨A', hA'⟩ := D.positive x
  rw [stdPhi_eq_phi0] at hA'
  have hA'' : D.φ x = pullAlt (A' : E7 →L[ℝ] E7) stdPhi := by rw [stdPhi_eq_phi0]; exact hA'
  -- readings at 0
  have hcomp : ∀ {j : ℕ} (w : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ j),
      chartReading Φ w 0 = (w x).compContinuousLinearMap ((B0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) := by
    intro j w
    have e : w (Φ 0) = w x := by rw [hΦ, A.chart_zero]
    unfold chartReading
    have : (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ 0 : E7 →L[ℝ] E7) = ((B0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) := by
      ext v; exact (hB0' v).symm
    rw [this]
    exact congrArg (fun η : Alt j => η.compContinuousLinearMap ((B0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) e
  let E : E7 ≃L[ℝ] E7 := ContinuousLinearEquiv.equivOfInverse
    (r • ((A' : E7 →L[ℝ] E7).comp ((B0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)))
    (((B0.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp (((A'.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp
      (r⁻¹ • ContinuousLinearMap.id ℝ E7)))
    (fun v => by simp [smul_smul, hrpos.ne'])
    (fun v => by simp [smul_smul, hrpos.ne'])
  have hE : ∀ v, E v = r • A' (B0 v) := fun v => by simp [E]
  have hframe : r ^ 3 • chartReading Φ D.φ 0 = pullAlt (E : E7 →L[ℝ] E7) stdPhi := by
    rw [hcomp, hA'']
    ext v
    change r ^ 3 * stdPhi (fun i => A' (B0 (v i))) = stdPhi (fun i => E (v i))
    have h1 : (fun i => E (v i)) = fun i => r • A' (B0 (v i)) := funext fun i => hE _
    rw [h1]
    have e2 := stdPhi.toContinuousMultilinearMap.map_smul_univ (fun _ => r)
      (fun i => A' (B0 (v i)))
    have e3 : stdPhi (fun i => r • A' (B0 (v i))) = (∏ _i : Fin 3, r) * stdPhi (fun i => A' (B0 (v i))) := e2
    rw [e3]
    simp
  have hmet := A.metric_equiv x 0 (mem_ball_self hc₀)
  simp only [hΦ] at hframe
  rw [show (D.ρ x)⁻¹ = r from rfl, hframe] at hmet
  have hmet' : ∀ v, C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖E v‖ ^ 2 ∧ ‖E v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2 := by
    intro v; have := hmet v; rwa [norm_frame_apply_eq] at this
  have hC : 0 < C₀ := by
    have hv : E7.e 0 ≠ 0 := fun h => by
      have := congrArg (E7.coord 0) h
      simp at this
    set v := E7.e 0
    have h1 := (hmet' v).2
    have h2 : 0 < ‖E v‖ ^ 2 := by
      have : E v ≠ 0 := fun h => hv (E.injective (by simpa using h))
      positivity
    have h3 : 0 < ‖v‖ ^ 2 := by positivity
    by_contra hneg
    replace hneg := not_lt.1 hneg
    nlinarith
  have hfn : formNorm (D.φ x) (atPoint u x) = ‖pullAlt ((A'.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (u x)‖ := by
    rw [hA'', formNorm_eq]; rfl
  rw [hfn, hcomp u]
  exact norm_pullAlt_symm_le_aux A' B0 hrpos (u x) hC (fun v => by
    have := (hmet' v).1; rwa [hE] at this)

/-- **Lemma (`C^0_δ` is dominated by the chart norm).**
`‖u‖_{C^0_δ} ≤ C₀^{k/2} ‖u‖_{C^{0,α}_δ}`. Proof: `formNorm_le_chartReading` and
`‖f(0)‖ ≤ sup_B ‖f‖ ≤ holderENormOn 0 α B f` (`le_iSup₂` with `0 ∈ ball 0 c₀`;
`norm_iteratedFDeriv_zero`), then `iSup_le`. -/
theorem weightedSupNorm_le_weightedNorm (hc₀ : 0 < c₀) {k : ℕ} (δ : ℝ)
    (u : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ k) :
    weightedSupNorm D δ u ≤ ENNReal.ofReal (C₀ ^ ((k : ℝ) / 2)) * A.weightedNorm 0 δ 0 u := by
  unfold weightedSupNorm
  refine iSup_le fun x => ?_
  have hC := A.C₀_pos hc₀ x
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  have hw : 0 ≤ (D.w δ x)⁻¹ := by
    unfold G2Datum.w
    exact inv_nonneg.2 (Real.rpow_nonneg (div_nonneg (D.ρ_pos x).le hLb.le) _)
  have hCk : 0 ≤ C₀ ^ ((k : ℝ) / 2) := Real.rpow_nonneg hC.le _
  have h1 := A.formNorm_le_chartReading hc₀ u x
  set f : E7 → Alt k := fun p => (D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u p with hf
  have h2 : ENNReal.ofReal ‖f 0‖ ≤ holderENormOn 0 α (ball 0 c₀) f := by
    unfold holderENormOn
    refine le_trans ?_ le_self_add
    rw [Finset.sum_range_one]
    refine le_trans ?_ (le_iSup₂ (f := fun p (_ : p ∈ ball (0 : E7) c₀) => ‖iteratedFDeriv ℝ 0 f p‖ₑ)
      0 (mem_ball_self hc₀))
    rw [← ofReal_norm, norm_iteratedFDeriv_zero]
  have h3 : formNorm (D.φ x) (u x) ≤ C₀ ^ ((k : ℝ) / 2) * ‖f 0‖ := h1
  have hρ0 : D.ρ x ^ (0 : ℝ) = 1 := Real.rpow_zero _
  refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h3 hw)) ?_
  calc ENNReal.ofReal ((D.w δ x)⁻¹ * (C₀ ^ ((k : ℝ) / 2) * ‖f 0‖))
      = ENNReal.ofReal (C₀ ^ ((k : ℝ) / 2)) *
        (ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ (0 : ℝ)) * ENNReal.ofReal ‖f 0‖) := by
        rw [hρ0, mul_one, ← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul hCk]
        congr 1; ring
    _ ≤ ENNReal.ofReal (C₀ ^ ((k : ℝ) / 2)) *
        (ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ (0 : ℝ)) * holderENormOn 0 α (ball 0 c₀) f) := by
        gcongr
    _ ≤ _ := by
        gcongr
        exact le_iSup (fun x => ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ (0 : ℝ)) *
          holderENormOn 0 α (ball 0 c₀)
            (fun p => (D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u p)) x

end ScaleAtlas

end Existence
end EinsteinSmallDiameter
