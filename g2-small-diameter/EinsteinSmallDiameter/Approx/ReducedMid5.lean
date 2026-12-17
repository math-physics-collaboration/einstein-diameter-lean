import EinsteinSmallDiameter.Approx.ReducedMid4

/-!
# `kd_mid`, part 5: scale bookkeeping and assembly

`rmid_scale`: `(1_{r ≤ 4R} R⁻¹ + g_s/r² + m̃) ≤ rb' + |τ₀|` on `2R ≤ r ≤ L_T/4`.
`rmid_kd_mid`: the statement of `ReducedSplit.kd_mid`.  Inputs: `bt_beta_near`, `bt_beta_bound` (order 0), `hF_grad_sharp` (through
`rmid_F_frame`), `rfc_dk_frame`, `rml_*` (cut-off), and the lower half of `app_coframe_band` (through its lemma `prod_coframe_band'`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion RminLip

variable {Is : ℕ → ConstructionInput}

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Scale bookkeeping in terms of `redBound'`. -/
theorem rmid_scale (D : G2Datum) (R R₁ mt : ℝ) (x : D.M) (hτ : |D.τ₀| = 2 * mt) (hmt : 0 ≤ mt)
    (hR : R = R₁ * D.gs) (hR₁ : 1 ≤ R₁) (hr : 2 * R ≤ D.r x) (hr4 : D.r x ≤ D.LT / 4) (hLb : D.LT ≤ D.Lb) :
    (if D.r x ≤ 4 * R then R⁻¹ else 0) + D.gs / D.r x ^ 2 + mt ≤ redBound' D R x + |D.τ₀| := by
  have hgs := D.gs_pos
  have hR0 : 0 < R := by rw [hR]; positivity
  have hrg : D.gs ≤ D.r x := by nlinarith
  have hr0 : 0 < D.r x := by linarith
  have hsc := kdm_scale_mid D.gs R R₁ (D.r x) mt hgs hR hR₁ hr hmt
  rw [max_eq_left hrg] at hsc
  have hρ : D.ρ x = D.r x := by
    unfold G2Datum.ρ
    rw [max_eq_left hrg]
    exact min_eq_left (by linarith)
  have hlog : 0 ≤ Real.log (D.LT / D.gs) := Real.log_nonneg (by rw [le_div_iff₀ hgs]; linarith [D.gs_lt])
  have hLT : 0 < D.LT := hgs.trans D.gs_lt
  unfold redBound' redBound
  rw [hρ, hτ]
  have h1 : 0 ≤ 2 * mt * (D.gs / D.LT * Real.log (D.LT / D.gs) + D.gs / D.r x) := by positivity
  have h2 : 0 ≤ D.gs / D.LT / D.r x := by positivity
  linarith

/-- **Pointwise norm of `dκ_a` at a bulk point** (generic in the construction input): with `d cutoff = s ∘ cofr`,
`d k_a = cofr^* s₄` and the coframe comparison `coframeSq ≤ C_m g_app`,
`|dκ_a|_{φ_app} ≤ ‖s‖ C_m² + ‖s₄‖ C_m²`. -/
theorem rmid_pt (I : ConstructionInput) {K : ℝ → ℝ} (S : ApproxSolution I (l4Inputs I) K)
    (κf : TauCeti.RoughForm 𝓘₇ I.sevenManifold.M ℝ 3) (hsm : TauCeti.IsSmoothForm 𝓘₇ ∞ κf) (a : Fin 7)
    (hκ : ∀ q : BulkCover I.D, atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) κf) q =
      (1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) / (2 * I.P.R))) • kForm I a q)
    (p : BulkCover I.D) (A' L : E7 ≃L[ℝ] E7)
    (hA' : atPoint S.φ (bulkMap I p) = pullAlt (A' : E7 →L[ℝ] E7) stdPhi)
    (hLv : ∀ v : E7, mfderiv 𝓘₇ 𝓘₇ (bulkMap I) p v = L v)
    (Cm : ℝ) (hC : 0 ≤ Cm) (hcof : ∀ v, coframeSq p v ≤ Cm * ‖A' (L v)‖ ^ 2)
    (hmd : MDifferentiableAt 𝓘₇ 𝓘(ℝ, ℝ) (fun q : BulkCover I.D => cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) /
      (2 * I.P.R))) p)
    (s : E7 →L[ℝ] ℝ)
    (hs : (mfderiv 𝓘₇ 𝓘(ℝ, ℝ) (fun q : BulkCover I.D => cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) /
        (2 * I.P.R))) p : E7 →L[ℝ] ℝ) = s.comp (cofr I p))
    (s4 : Alt 4)
    (hs4 : atPoint (TauCeti.mextDeriv (fun q : BulkCover I.D => kForm I a q :
        TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3)) p = pullAlt (cofr I p) s4) :
    formNorm (atPoint S.φ (bulkMap I p)) (atPoint (k := 4) (TauCeti.mextDeriv κf) (bulkMap I p)) ≤
      ‖s‖ * Real.sqrt Cm * Real.sqrt Cm ^ 3 + ‖s4‖ * Real.sqrt Cm ^ 4 := by
  set c := Real.sqrt Cm with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  -- the matrix `M = L⁻¹ A'⁻¹`
  set M : E7 →L[ℝ] E7 := ((L.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp ((A'.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) with hM
  have hMc : ∀ w : E7, ‖cofr I p (M w)‖ ≤ c * ‖w‖ := by
    intro w
    have h1 := hcof (M w)
    have hAL : A' (L (M w)) = w := by simp [hM]
    rw [hAL] at h1
    rw [← rmid_cofr_norm_sq] at h1
    have h3 : ‖cofr I p (M w)‖ ^ 2 ≤ (c * ‖w‖) ^ 2 := by
      rw [mul_pow, hc, Real.sq_sqrt hC]; exact h1
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h3 (by positivity))
  have hMop : ‖(cofr I p).comp M‖ ≤ c :=
    ContinuousLinearMap.opNorm_le_bound _ hc0 (fun w => by simpa using hMc w)
  -- naturality of `d`
  have hnat := TauCeti.mpullback_mextDeriv_at (I := 𝓘₇) (I' := 𝓘₇)
    ((bulkMap_smooth I).contMDiffAt.of_le (by simp) : ContMDiffAt 𝓘₇ 𝓘₇ 2 (bulkMap I) p)
    (((TauCeti.isSmoothForm_def ∞ κf).mp hsm (bulkMap I p)).of_le (by simp))
  have hΘ : pullAlt (L : E7 →L[ℝ] E7) (atPoint (k := 4) (TauCeti.mextDeriv κf) (bulkMap I p)) =
      atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) κf)) p := by
    ext v
    have := congrArg (fun A => A v) hnat
    refine Eq.trans ?_ this
    show (TauCeti.mextDeriv κf (bulkMap I p)) (fun i => L (v i)) =
      (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) (TauCeti.mextDeriv κf) p) v
    refine Eq.trans ?_ (TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘₇) (bulkMap I) (TauCeti.mextDeriv κf) p v).symm
    congr 1
    funext i
    exact (hLv (v i)).symm
  have hfin : pullAlt (((A'.symm : E7 ≃L[ℝ] E7)) : E7 →L[ℝ] E7)
      (atPoint (k := 4) (TauCeti.mextDeriv κf) (bulkMap I p)) =
      (atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) κf)) p).compContinuousLinearMap M := by
    rw [← hΘ]
    ext v
    simp only [pullAlt_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    simp [hM]
  rw [hA', formNorm_eq]
  show ‖pullAlt (((A'.symm : E7 ≃L[ℝ] E7)) : E7 →L[ℝ] E7) (atPoint (k := 4) (TauCeti.mextDeriv κf) (bulkMap I p))‖ ≤ _
  rw [hfin]
  -- Leibniz
  have hfun : TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) κf =
      (fun y : BulkCover I.D => (1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D y) / (2 * I.P.R))) • kForm I a y :
        TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3) := funext fun y => hκ y
  have hmdt : MDifferentiableAt 𝓘₇ 𝓘(ℝ, ℝ) (fun q : BulkCover I.D =>
      1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) / (2 * I.P.R))) p :=
    (mdifferentiableAt_const (c := (1 : ℝ))).sub hmd
  have hLeib := bt_leibF (fun q : BulkCover I.D => 1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) /
      (2 * I.P.R))) (fun q : BulkCover I.D => kForm I a q : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3) p hmdt
      (rmid_kForm_smooth I a)
  have hΘ' : atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap I) κf)) p =
      (((ContinuousAlternatingMap.wedge (k := 1) (l := 3)
        (atPoint (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ (fun q : BulkCover I.D =>
          1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) / (2 * I.P.R))))) p : Alt 1)
        (kForm I a p) : Alt (1 + 3)) : Alt 4) +
      (1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) / (2 * I.P.R))) •
        pullAlt (cofr I p) s4) := by
    rw [hfun, ← hs4]
    exact hLeib
  rw [hΘ']
  -- the bounds
  have hts : |1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) / (2 * I.P.R))| ≤ 1 := by
    have e : 1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) / (2 * I.P.R)) =
        Real.smoothTransition (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) / (2 * I.P.R) - 1) := by
      unfold cutoff; ring
    rw [e, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hk3 : ‖(kForm I a p).compContinuousLinearMap M‖ ≤ c ^ 3 := by
    have := rfk_kform_bound I a p A' L Cm hC hcof 1 (by simp)
    simpa [hM] using this
  have ha : ∀ w : E7, |(atPoint (k := 1) (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ (fun q : BulkCover I.D =>
          1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) / (2 * I.P.R))))) p : Alt 1) ![M w]| ≤
        ‖s‖ * c * ‖w‖ := by
    intro w
    have h1 := rmid_dt_apply I p hmd s hs (M w)
    have h2 : (atPoint (k := 1) (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₇ (fun q : BulkCover I.D =>
          1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D q) / (2 * I.P.R))))) p : Alt 1) ![M w] =
        -(s (cofr I p (M w))) := h1
    rw [h2, abs_neg]
    have h3 : |s (cofr I p (M w))| ≤ ‖s‖ * ‖cofr I p (M w)‖ := by
      have := s.le_opNorm (cofr I p (M w))
      rwa [Real.norm_eq_abs] at this
    calc _ ≤ ‖s‖ * ‖cofr I p (M w)‖ := h3
      _ ≤ ‖s‖ * (c * ‖w‖) := mul_le_mul_of_nonneg_left (hMc w) (norm_nonneg _)
      _ = _ := by ring
  exact rmid_theta_norm _ (kForm I a p) s4 (cofr I p) M _ ‖s‖ c hc0 (norm_nonneg _) hMop ha hk3 hts

end Approx
end EinsteinSmallDiameter
