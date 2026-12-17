import TauCeti.Analysis.InnerProductSpace.Orthonormal.Wedge
import EinsteinSmallDiameter.Approx.ShellBoundsDiam
import EinsteinSmallDiameter.Approx.AtlasParts


/-!
# `kb_core_bound`: `|κ_b|_φ ≤ C` on `{r ≤ L_T/4}`

`κ_b = 0` on `{r ≤ 2R}` (`kappa_vanish`); on `{2R < r ≤ L_T/4}`, `x = bulkMap p`, `bulkMap^*κ_b = (1 − cutoff)·k_b` (`KernelSpec`),
`k_b` is a wedge of three coframe elements, and the lower half of `app_coframe_band` (`coframeSq ≤ C_m g_app`) gives
`|κ_b|_φ ≤ C_m^{3/2}` (operator norm of `η ∘ A⁻¹`, `φ = A^*φ₀`, pulled through `L = d bulkMap_p`).
`kb_core_aux` depends on `ShellBoundsDiam.prod_coframe_band` (through `app_coframe_band`) only.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `‖(t·(a₀∧(a₁∧a₂))) ∘ D‖ ≤ |t| s³` if each `‖aᵢ ∘ D‖ ≤ s` (wedge comass bound). -/
theorem rfk_w12_norm (D : E7 →L[ℝ] E7) (a0 a1 a2 : Alt 1) (t s : ℝ) (hs : 0 ≤ s)
    (h0 : ‖a0.compContinuousLinearMap D‖ ≤ s) (h1 : ‖a1.compContinuousLinearMap D‖ ≤ s)
    (h2 : ‖a2.compContinuousLinearMap D‖ ≤ s) :
    ‖(t • w12 a0 (w11 a1 a2)).compContinuousLinearMap D‖ ≤ |t| * s ^ 3 := by
  have hs' : ∀ (t : ℝ) (w : Alt 3) (B : E7 →L[ℝ] E7),
      (t • w).compContinuousLinearMap B = t • w.compContinuousLinearMap B := fun t w B => by
    ext v; rfl
  unfold w12 w11
  rw [hs', ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    ← ContinuousAlternatingMap.wedge_compContinuousLinearMap, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (ContinuousAlternatingMap.norm_wedge_le_norm_mul_norm _ _).trans ?_
  have := ContinuousAlternatingMap.norm_wedge_le_norm_mul_norm (a1.compContinuousLinearMap D)
    (a2.compContinuousLinearMap D)
  calc _ ≤ s * (s * s) := by
        gcongr
        exact this.trans (by gcongr)
    _ = s ^ 3 := by ring

/-- Operator norm of a pulled-back 1-form from a pointwise bound. -/
theorem rfk_one_norm (D : E7 →L[ℝ] E7) (a : Alt 1) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ w : E7, |a ![D w]| ≤ s * ‖w‖) : ‖a.compContinuousLinearMap D‖ ≤ s := by
  refine (ContinuousAlternatingMap.opNorm_le_iff hs).2 fun m => ?_
  have e : a.compContinuousLinearMap D m = a ![D (m 0)] := by
    show a (fun j => D (m j)) = _
    congr 1
    funext j; fin_cases j; rfl
  rw [e, Real.norm_eq_abs, Fin.prod_univ_one]
  exact h (m 0)


/-- Each coframe element `θ̃, eⁱ` pulled back by `L⁻¹A'⁻¹` has norm `≤ √C_m`, from `coframeSq ≤ C_m g`. -/
theorem rfk_coframe_one (I : ConstructionInput) (p : BulkCover I.D) (A' L : E7 ≃L[ℝ] E7) (Cm : ℝ)
    (hC : 0 ≤ Cm) (h : ∀ v, coframeSq p v ≤ Cm * ‖A' (L v)‖ ^ 2)
    (u : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 1)
    (hu : u = (thetaCover I.D).val ∨ ∃ i : Fin 6, u = coframeCover I.D i) :
    ‖(atPoint u p).compContinuousLinearMap
      (((L.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp ((A'.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7))‖ ≤
      Real.sqrt Cm := by
  refine rfk_one_norm _ _ _ (Real.sqrt_nonneg _) fun w => ?_
  set v : E7 := L.symm (A'.symm w) with hv
  have hLv : A' (L v) = w := by simp [hv]
  have h1 := h v
  rw [hLv] at h1
  have h2 : (atPoint u p ![v]) ^ 2 ≤ coframeSq p v := by
    unfold coframeSq
    rcases hu with rfl | ⟨i, rfl⟩
    · have : 0 ≤ ∑ i : Fin 6, (eC i p ![v]) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    · have := Finset.single_le_sum (f := fun i : Fin 6 => (eC i p ![v]) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have h0 : 0 ≤ (atPoint (thetaCover I.D).val p ![v]) ^ 2 := sq_nonneg _
      exact le_trans this (by linarith)
  have h3 : (atPoint u p ![v]) ^ 2 ≤ (Real.sqrt Cm * ‖w‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC]; exact h2.trans h1
  exact abs_le_of_sq_le_sq h3 (by positivity)

/-- `|(t k_a) ∘ (L⁻¹A'⁻¹)| ≤ C_m^{3/2}` for `|t| ≤ 1`. -/
theorem rfk_kform_bound (I : ConstructionInput) (a : Fin 7) (p : BulkCover I.D) (A' L : E7 ≃L[ℝ] E7)
    (Cm : ℝ) (hC : 0 ≤ Cm) (h : ∀ v, coframeSq p v ≤ Cm * ‖A' (L v)‖ ^ 2) (t : ℝ) (ht : |t| ≤ 1) :
    ‖(t • kForm I a p).compContinuousLinearMap
      (((L.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp ((A'.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7))‖ ≤
      Real.sqrt Cm ^ 3 := by
  obtain ⟨u0, u1, u2, hu, hshape⟩ := apa_kform_shape I a
  have hk : kForm I a p = w12 (atPoint u0 p) (w11 (atPoint u1 p) (atPoint u2 p)) := hshape p
  rw [hk]
  refine (rfk_w12_norm _ _ _ _ t _ (Real.sqrt_nonneg _) (rfk_coframe_one I p A' L Cm hC h _ (hu u0 (by simp)))
    (rfk_coframe_one I p A' L Cm hC h _ (hu u1 (by simp)))
    (rfk_coframe_one I p A' L Cm hC h _ (hu u2 (by simp)))).trans ?_
  calc _ ≤ 1 * Real.sqrt Cm ^ 3 := by gcongr
    _ = _ := one_mul _


/-- `g_{A'^*φ₀}(u,u) = ‖A'u‖²`. -/
theorem rfk_fi (A' : E7 ≃L[ℝ] E7) (u : E7) :
    Assembly.formInner (pullAlt (A' : E7 →L[ℝ] E7) stdPhi) u u = ‖A' u‖ ^ 2 := by
  rw [Assembly.formInner_apply, real_inner_self_eq_norm_sq, norm_frame_apply_eq]

/-- **`kb_core_bound`** (via `prod_coframe_band` and `app_coframe_band`). -/
theorem kb_core_aux (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ) :
    ∃ (Cb : ℝ) (k₂ : ℕ), ∀ k, k₂ ≤ k → ∀ b (x : (Sf.datum hI k).M), (Sf.datum hI k).r x ≤ (Sf.datum hI k).LT / 4 →
      formNorm ((Sf.datum hI k).φ x) (atPoint (k := 3) (κ k b) x) ≤ Cb := by
  obtain ⟨Cm, k₀, hCm1, hband⟩ := app_coframe_band hI hF Sf Yc hY
  have hC0 : 0 ≤ Cm := by linarith
  refine ⟨Real.sqrt Cm ^ 3, k₀, fun k hk b x hx => ?_⟩
  have hnn : 0 ≤ Real.sqrt Cm ^ 3 := by positivity
  have hRpos := (Is (k + Sf.N₀)).P.R_pos
  by_cases h2R : (Sf.datum hI k).r x ≤ 2 * (Is (k + Sf.N₀)).P.R
  · have h0 := kappa_vanish hI Sf κ hκ k b x h2R
    have : atPoint (k := 3) (κ k b) x = 0 := h0
    rw [this]
    have : formNorm ((Sf.datum hI k).φ x) (0 : Alt 3) = 0 := by
      unfold formNorm
      have h : ∀ B : E7 →L[ℝ] E7, pullAlt B (0 : Alt 3) = 0 := fun B =>
        ContinuousAlternatingMap.ext fun v => rfl
      rw [h, norm_zero]
    rw [this]; exact hnn
  · rw [not_le] at h2R
    have hRr : (Is (k + Sf.N₀)).P.R < (Sf.datum hI k).r x := by linarith
    obtain ⟨p, rfl⟩ := bulkMap_onto (Is (k + Sf.N₀)) x hRr
    have hpb := bulkMap_radius (Is (k + Sf.N₀)) p
    obtain ⟨A', hA'⟩ := (Sf.datum hI k).positive (bulkMap (Is (k + Sf.N₀)) p)
    have hinv := (bulkMap_localDiffeo (Is (k + Sf.N₀))).isInvertible_mfderiv (by simp) p
    obtain ⟨L0, hL⟩ := hinv
    let L : E7 ≃L[ℝ] E7 := L0
    have hLv : ∀ v : E7, mfderiv 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) p v = L v := fun v => by
      rw [← hL]; rfl
    have hrx : (Sf.datum hI k).r (Sf.bulkMapD hI k p) = rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3
        (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p) := hpb
    have h2R' : 2 * (Is (k + Sf.N₀)).P.R < (Sf.datum hI k).r (Sf.bulkMapD hI k p) := h2R
    have hx' : (Sf.datum hI k).r (Sf.bulkMapD hI k p) ≤ (Sf.datum hI k).LT / 4 := hx
    have hLT4 : (Sf.datum hI k).LT = (Is (k + Sf.N₀)).P.LT := rfl
    have hb := hband k hk p (by rw [← hrx]; exact (min_le_left _ _).trans h2R'.le)
      (by
        have : (Is (k + Sf.N₀)).P.LT / 4 = 2 * Scales.rc (Is (k + Sf.N₀)).P := by unfold Scales.rc; ring
        rw [← this, ← hrx]; rw [hLT4] at hx'; exact hx')
    have hcof : ∀ v, coframeSq p v ≤ Cm * ‖A' (L v)‖ ^ 2 := by
      intro v
      have h1 := (hb v).1
      have e1 : atPoint (Sf.S k).φ (bulkMap (Is (k + Sf.N₀)) p) = pullAlt (A' : E7 →L[ℝ] E7) stdPhi := hA'
      have hfi := rfk_fi A' (L v)
      rw [hLv v, e1] at h1
      rw [hfi] at h1
      have := mul_le_mul_of_nonneg_left h1 hC0
      rw [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul] at this
      exact this
    -- the cutoff factor
    set t : ℝ := 1 - cutoff (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
          (bulkProj (Is (k + Sf.N₀)).D p) / (2 * (Is (k + Sf.N₀)).P.R)) with ht
    have htb : |t| ≤ 1 := by
      have e : t = Real.smoothTransition (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
          (bulkProj (Is (k + Sf.N₀)).D p) / (2 * (Is (k + Sf.N₀)).P.R) - 1) := by
        rw [ht]; unfold cutoff; ring
      rw [e, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have hk3 := rfk_kform_bound (Is (k + Sf.N₀)) b p A' L Cm hC0 hcof t htb
    have hmp := (hκ k b).2.1 p
    have hpull : pullAlt (L : E7 →L[ℝ] E7) (atPoint (k := 3) (κ k b) (Sf.bulkMapD hI k p)) =
        t • kForm (Is (k + Sf.N₀)) b p := by
      rw [← hmp]
      ext v
      show (κ k b (Sf.bulkMapD hI k p)) (fun i => L (v i)) =
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.bulkMapD hI k) (κ k b) p) v
      refine Eq.trans ?_ (TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘₇) (Sf.bulkMapD hI k) (κ k b) p v).symm
      congr 1
      funext i
      exact (hLv (v i)).symm
    have hfin : pullAlt (((A'.symm : E7 ≃L[ℝ] E7)) : E7 →L[ℝ] E7)
        (atPoint (k := 3) (κ k b) (Sf.bulkMapD hI k p)) =
        (t • kForm (Is (k + Sf.N₀)) b p).compContinuousLinearMap
          (((L.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp ((A'.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) := by
      rw [← hpull]
      ext v
      simp only [pullAlt_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
      congr 1
      funext i
      simp
    rw [hA', formNorm_eq]
    show ‖pullAlt (((A'.symm : E7 ≃L[ℝ] E7)) : E7 →L[ℝ] E7) (atPoint (k := 3) (κ k b) (Sf.bulkMapD hI k p))‖ ≤ _
    rw [hfin]
    exact hk3

end Approx
end EinsteinSmallDiameter
