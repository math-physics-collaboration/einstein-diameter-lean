import EinsteinSmallDiameter.Approx.ShellReduceAux6
import EinsteinSmallDiameter.Existence.HolderBall

/-!
# `ccs_of_pointRef` (helper for `ShellReduce.lean`): flat lemmas
-/

open scoped ContDiff ENNReal NNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ShellReduceAux7

open Existence Assembly ShellReduceAux

/-- `(T, ω) ↦ T^*ω` is smooth, jointly. -/
theorem contDiff_pull_joint (k : ℕ) :
    ContDiff ℝ ∞ (fun p : (E7 →L[ℝ] E7) × Alt k => pullAlt p.1 p.2) := by
  let jI : Alt k →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E7) ℝ :=
    (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E7) (F := ℝ) (ι := Fin k)
      ).toContinuousLinearMap
  have hj : Function.Injective jI := fun a b h => by
    ext v; exact congrArg (fun f => f v) h
  have hker : LinearMap.ker (jI : Alt k →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E7) ℝ) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hj
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
    (jI : Alt k →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E7) ℝ) hker
  let L' := LinearMap.toContinuousLinearMap L
  have hΦ : ContDiff ℝ ∞ (fun A : E7 →L[ℝ] E7 =>
      (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear (𝕜 := ℝ)
        (fun _ : Fin k => E7) (fun _ : Fin k => E7) ℝ) (fun _ => A)) :=
    (ContinuousMultilinearMap.contDiff _).comp (contDiff_pi.mpr fun _ => contDiff_id)
  have h2 : ContDiff ℝ ∞ (fun p : (E7 →L[ℝ] E7) × Alt k => L' (
      ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear (𝕜 := ℝ)
        (fun _ : Fin k => E7) (fun _ : Fin k => E7) ℝ) (fun _ => p.1)) (jI p.2))) :=
    L'.contDiff.comp ((hΦ.comp contDiff_fst).clm_apply (jI.contDiff.comp contDiff_snd))
  have hinv : ∀ x, L (jI x) = x := fun x => by simpa using LinearMap.congr_fun hL x
  convert h2 using 1
  funext p
  show _ = L' _
  have : ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear (𝕜 := ℝ)
        (fun _ : Fin k => E7) (fun _ : Fin k => E7) ℝ) (fun _ => p.1)) (jI p.2) = jI (pullAlt p.1 p.2) := by
    ext v; rfl
  rw [this]
  show _ = L (jI _)
  rw [hinv]

/-- A function with all derivatives of order `≤ j` bounded by `B` on `s` has Hölder-`0` norm `≤ (j+3)B`. -/
theorem holder_of_jets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E7} {f : E7 → F}
    {j : ℕ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ≤ j, ∀ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ ≤ B) :
    holderENormOn j 0 s f ≤ ENNReal.ofReal ((j + 3) * B) := by
  have e : ∀ i, i ≤ j → ∀ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ₑ ≤ ENNReal.ofReal B := by
    intro i hi x hx
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (h i hi x hx)
  have hS : ∀ i, i ≤ j → (⨆ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ₑ) ≤ ENNReal.ofReal B :=
    fun i hi => iSup₂_le fun x hx => e i hi x hx
  unfold holderENormOn
  have hH : eHolderNorm 0 (s.domRestrict (iteratedFDeriv ℝ j f)) ≤ 2 * ENNReal.ofReal B := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    simp only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one]
    calc edist (iteratedFDeriv ℝ j f x) (iteratedFDeriv ℝ j f y)
        ≤ ‖iteratedFDeriv ℝ j f x‖ₑ + ‖iteratedFDeriv ℝ j f y‖ₑ := by
          rw [edist_eq_enorm_sub]; exact enorm_sub_le
      _ ≤ ENNReal.ofReal B + ENNReal.ofReal B := add_le_add (e j le_rfl x hx) (e j le_rfl y hy)
      _ = 2 * ENNReal.ofReal B := by rw [two_mul]
  have hsum : (∑ i ∈ Finset.range (j + 1), ⨆ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ₑ) ≤
      (j + 1 : ℕ) * ENNReal.ofReal B := by
    calc _ ≤ ∑ _i ∈ Finset.range (j + 1), ENNReal.ofReal B :=
          Finset.sum_le_sum fun i hi => hS i (by simpa [Nat.lt_succ_iff] using hi)
      _ = (j + 1 : ℕ) * ENNReal.ofReal B := by simp
  calc _ ≤ (j + 1 : ℕ) * ENNReal.ofReal B + 2 * ENNReal.ofReal B := add_le_add hsum hH
    _ = ENNReal.ofReal ((j + 3) * B) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        have h1 : ENNReal.ofReal ((j : ℝ) + 3) = ((j + 3 : ℕ) : ℝ≥0∞) := by
          rw [show ((j : ℝ) + 3) = ((j + 3 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
        rw [h1]
        push_cast
        ring


theorem jb_of_holder_gen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E7 → F} {j : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hcd : ContDiffOn ℝ j f (ball (0 : E7) 1))
    (h : holderENormOn j 0 (ball (0 : E7) 1) f ≤ ENNReal.ofReal B) : JB j (ball (0 : E7) 1) f B := by
  refine ⟨hcd, fun i hi x hx ↦ ?_⟩
  have h1 := (AtlasPartsAux4.apa4_it_le j 0 (s := ball (0 : E7) 1) f hi hx).trans h
  rwa [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff hB] at h1

/-- Jets of the pull-back `y ↦ (Dτ y)^* ωo(τ y)`: linear in the size `e` of `ωo`. -/
theorem jet_pullback (k j : ℕ) (hj : j ≤ 3) (C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (U : Set E7) (τ : E7 → E7) (ωo : E7 → Alt k) (e : ℝ), 0 ≤ e → IsOpen U →
      ContDiffOn ℝ ∞ τ U → Set.MapsTo τ U (ball (0 : E7) 1) →
      (∀ i, 1 ≤ i → i ≤ 4 → ∀ x ∈ U, ‖iteratedFDeriv ℝ i τ x‖ ≤ C) →
      ContDiffOn ℝ j ωo (ball (0 : E7) 1) → holderENormOn j 0 (ball (0 : E7) 1) ωo ≤ ENNReal.ofReal e →
      ∀ x ∈ U, ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun y ↦ pullAlt (fderiv ℝ τ y) (ωo (τ y))) x‖ ≤ K * e := by
  classical
  set R := max C 1 with hR
  have hPull : ContDiffOn ℝ j (fun p : (E7 →L[ℝ] E7) × Alt k => pullAlt p.1 p.2) Set.univ :=
    ((contDiff_pull_joint k).contDiffOn).of_le (by exact_mod_cast le_top)
  obtain ⟨CP, hCP0, hCP⟩ := exists_jet_bound (isOpen_univ) hPull (isCompact_closedBall (0 : (E7 →L[ℝ] E7) × Alt k) R)
    (Set.subset_univ _)
  set cτ := max C 1 with hcτ
  set cwτ := (j.factorial : ℝ) * 1 * (max cτ 1) ^ j with hcwτ
  set nl := ‖ContinuousLinearMap.inl ℝ (E7 →L[ℝ] E7) (Alt k)‖ with hnl
  set nr := ‖ContinuousLinearMap.inr ℝ (E7 →L[ℝ] E7) (Alt k)‖ with hnr
  set cZ := nl * C + nr * cwτ with hcZ
  set K := (j.factorial : ℝ) * CP * (max cZ 1) ^ j with hK
  refine ⟨|(1 : ℝ)| * K, by positivity, ?_⟩
  intro U τ ωo e he hU hτ hmaps hτb hωcd hωh x hx i hi
  have hpe : ∀ (T : E7 →L[ℝ] E7) (w : Alt k), pullAlt T (e • w) = e • pullAlt T w := by
    intro T w; ext v; simp [pullAlt]
  rcases eq_or_lt_of_le he with he0 | hepos
  · subst he0
    have hω0 : ∀ y ∈ ball (0 : E7) 1, ωo y = 0 := by
      intro y hy
      have h0 : ‖iteratedFDeriv ℝ 0 ωo y‖ₑ ≤ 0 := by
        have := (AtlasPartsAux4.apa4_it_le j 0 (s := ball (0 : E7) 1) ωo (j := 0) (Nat.zero_le _) hy).trans hωh
        rwa [ENNReal.ofReal_zero] at this
      have h1 : ‖iteratedFDeriv ℝ 0 ωo y‖ = 0 := by
        rw [← ofReal_norm_eq_enorm] at h0
        exact le_antisymm (ENNReal.ofReal_eq_zero.1 (le_antisymm h0 zero_le)) (norm_nonneg _)
      rw [norm_iteratedFDeriv_zero] at h1
      exact norm_eq_zero.1 h1
    have hz : JB j U (fun _ : E7 ↦ (0 : Alt k)) 0 := by simpa using JB.const (n := j) U (0 : Alt k)
    have := hz.congr hU (f := fun _ ↦ (0 : Alt k))
      (g := fun y ↦ pullAlt (fderiv ℝ τ y) (ωo (τ y))) (fun y hy ↦ by
        rw [hω0 _ (hmaps hy)]
        ext v; simp [pullAlt])
    simpa using this.2 i hi x hx
  · have hωjb : JB j (ball (0 : E7) 1) ωo e := jb_of_holder_gen he hωcd hωh
    set ω' : E7 → Alt k := fun y ↦ e⁻¹ • ωo y with hω'
    have hω'jb : JB j (ball (0 : E7) 1) ω' 1 := by
      have := hωjb.smul_const isOpen_ball e⁻¹
      exact this.mono le_rfl (le_of_eq (by rw [abs_of_pos (inv_pos.2 hepos), inv_mul_cancel₀ hepos.ne']))
    have hτjb : JB j U τ cτ := by
      refine ⟨hτ.of_le (by exact_mod_cast le_top), fun i' hi' y hy ↦ ?_⟩
      rcases Nat.eq_zero_or_pos i' with h0 | h0
      · subst h0
        rw [norm_iteratedFDeriv_zero]
        have : ‖τ y‖ < 1 := by simpa using hmaps hy
        exact this.le.trans (le_max_right _ _)
      · exact (hτb i' h0 (by omega) y hy).trans (le_max_left _ _)
    have hTjb : JB j U (fderiv ℝ τ) C := by
      refine ⟨hτ.fderiv_of_isOpen hU (by exact_mod_cast le_top), fun i' hi' y hy ↦ ?_⟩
      rw [norm_iteratedFDeriv_fderiv]
      exact hτb (i' + 1) (by omega) (by omega) y hy
    have hωτ : JB j U (fun y ↦ ω' (τ y)) cwτ :=
      JB.comp hU isOpen_ball hω'jb.1 hτjb hmaps zero_le_one
        (fun y hy i' hi' ↦ hω'jb.2 i' hi' _ (hmaps hy))
    have hZ : JB j U (fun y ↦ (fderiv ℝ τ y, ω' (τ y))) cZ := by
      have a := hTjb.clm hU (ContinuousLinearMap.inl ℝ (E7 →L[ℝ] E7) (Alt k))
      have b := hωτ.clm hU (ContinuousLinearMap.inr ℝ (E7 →L[ℝ] E7) (Alt k))
      have c := a.add hU b
      exact (c.congr hU (fun y _ ↦ by simp)).mono le_rfl le_rfl
    have hPJ : JB j U (fun y ↦ pullAlt (fderiv ℝ τ y) (ω' (τ y))) K := by
      have := JB.comp hU isOpen_univ hPull hZ (fun _ _ ↦ Set.mem_univ _) hCP0
        (fun y hy i' hi' ↦ hCP _ (by
          rw [mem_closedBall_zero_iff, Prod.norm_def]
          refine max_le ?_ ?_
          · have := hTjb.norm0 hy
            exact this.trans (le_max_left _ _)
          · have := hω'jb.norm0 (hmaps hy)
            exact this.trans (le_max_right _ _)) i' hi')
      exact this
    have hfin := (hPJ.smul_const hU e).congr hU (g := fun y ↦ pullAlt (fderiv ℝ τ y) (ωo (τ y)))
      (fun y _ ↦ by
        simp only [hω']
        rw [← hpe, smul_smul, mul_inv_cancel₀ hepos.ne', one_smul])
    have := hfin.2 i hi x hx
    rw [abs_of_pos hepos] at this
    simpa [mul_comm] using this

end ShellReduceAux7
end Approx
end EinsteinSmallDiameter
