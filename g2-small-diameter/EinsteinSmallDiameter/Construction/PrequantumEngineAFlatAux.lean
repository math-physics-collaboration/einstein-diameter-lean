import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.PolarCoord

open scoped ContDiff
open MeasureTheory Set AffineMap

/-!
# Flat helper for `PrequantumEngineAFlat`: triangle integral = line integral of the radial primitive

Pure Mathlib / Tau Ceti statement (no project imports): for a field of alternating `2`-forms `φ` on a normed space,
continuous on the triangle `T(c, q, r)`, the integral over the standard triangle of
`φ(c + s(q - c) + t(r - c))(q - c, r - c)` equals the degree-one Poincaré operator centred at `q` of the Poincaré
operator centred at `c` of `φ`, at `r`, on the empty tuple (`pure_tri_eq`). Change of variables
`(u, τ) ↦ (τ(1 - u), τ u)` with Jacobian `τ` (`cov_tri`), Fubini on `[0,1]²` (`fubini_sq`).
-/

namespace EinsteinSmallDiameter.Construction.EngineAFlatPure

/-- The coordinate change `Φ(u, τ) = (τ(1-u), τ u)`. -/
def Phi (p : ℝ × ℝ) : ℝ × ℝ := (p.2 * (1 - p.1), p.2 * p.1)

/-- its derivative -/
noncomputable def PhiD (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![-p.2, 1 - p.1; p.2, p.1]).toContinuousLinearMap

theorem hasFDerivAt_Phi (p : ℝ × ℝ) : HasFDerivAt Phi (PhiD p) p := by
  unfold PhiD
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => 1 - p.1) (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    (hasFDerivAt_fst (𝕜 := ℝ)).const_sub 1
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2 * (1 - p.1))
      (p.2 • (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) + (1 - p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_snd (𝕜 := ℝ)).fun_mul h1
  have h3 : HasFDerivAt (fun p : ℝ × ℝ => p.2 * p.1)
      (p.2 • (ContinuousLinearMap.fst ℝ ℝ ℝ) + p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_snd (𝕜 := ℝ)).fun_mul (hasFDerivAt_fst (𝕜 := ℝ))
  convert! h2.prodMk h3 using 2
  rw [smul_neg, ← neg_smul]

theorem det_PhiD (p : ℝ × ℝ) : (PhiD p).det = -p.2 := by
  unfold PhiD
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

/-- Open standard triangle. -/
def triOpen : Set (ℝ × ℝ) := {st | 0 < st.1 ∧ 0 < st.2 ∧ st.1 + st.2 < 1}

/-- Closed standard triangle. -/
def triClosed : Set (ℝ × ℝ) := {st | 0 ≤ st.1 ∧ 0 ≤ st.2 ∧ st.1 + st.2 ≤ 1}

theorem Phi_injOn : InjOn Phi (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
  rintro ⟨u, τ⟩ ⟨⟨hu0, hu1⟩, hτ0, hτ1⟩ ⟨u', τ'⟩ ⟨⟨hu0', hu1'⟩, hτ0', hτ1'⟩ h
  simp only [Phi, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hτ : τ = τ' := by nlinarith
  subst hτ
  have : u = u' := by
    have := mul_left_cancel₀ hτ0.ne' h2
    exact this
  simp [this]

theorem Phi_image : Phi '' (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) = triOpen := by
  ext ⟨s, t⟩
  constructor
  · rintro ⟨⟨u, τ⟩, ⟨⟨hu0, hu1⟩, hτ0, hτ1⟩, h⟩
    simp only [Phi, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, ?_, ?_⟩ <;> simp only <;> nlinarith
  · rintro ⟨hs, ht, hst⟩
    simp only at hs ht hst
    have hpos : 0 < s + t := by linarith
    refine ⟨(t / (s + t), s + t), ⟨⟨div_pos ht hpos, ?_⟩, hpos, hst⟩, ?_⟩
    · rw [div_lt_one hpos]; linarith
    · simp only [Phi, Prod.mk.injEq]
      constructor <;> field_simp <;> ring

theorem triClosed_ae : triClosed =ᵐ[volume] triOpen := by
  have hsub : triOpen ⊆ triClosed := fun st h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩
  have hN : volume {st : ℝ × ℝ | st.1 = 0 ∨ st.2 = 0 ∨ st.1 + st.2 = 1} = 0 := by
    have hm : MeasurableSet {st : ℝ × ℝ | st.1 = 0 ∨ st.2 = 0 ∨ st.1 + st.2 = 1} := by
      refine (measurableSet_eq_fun measurable_fst measurable_const).union
        ((measurableSet_eq_fun measurable_snd measurable_const).union
          (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const))
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
    have : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
      simp only [ae_iff, not_not]; exact Real.volume_singleton
    filter_upwards [this] with x hx
    refine measure_mono_null ?_ (measure_union_null (Real.volume_singleton (a := 0))
      (Real.volume_singleton (a := 1 - x)) : volume ({0} ∪ {1 - x} : Set ℝ) = 0)
    intro y hy
    simp only [mem_preimage, mem_setOf_eq] at hy
    rcases hy with h | h | h
    · exact absurd h hx
    · exact Or.inl h
    · exact Or.inr (by simp; linarith)
  have hd : triClosed \ triOpen ⊆ {st : ℝ × ℝ | st.1 = 0 ∨ st.2 = 0 ∨ st.1 + st.2 = 1} := by
    rintro ⟨s, t⟩ ⟨⟨h1, h2, h3⟩, h4⟩
    simp only [triOpen, mem_setOf_eq, not_and_or, not_lt] at h4 ⊢
    rcases h4 with h | h | h
    · exact Or.inl (le_antisymm h h1)
    · exact Or.inr (Or.inl (le_antisymm h h2))
    · exact Or.inr (Or.inr (le_antisymm h3 h))
  exact ae_eq_set.2 ⟨measure_mono_null hd hN, by rw [Set.sdiff_eq_empty.2 hsub]; simp⟩

theorem cov_tri (g : ℝ × ℝ → ℝ) :
    ∫ st in triClosed, g st = ∫ p in Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, p.2 * g (Phi p) := by
  rw [setIntegral_congr_set triClosed_ae, ← Phi_image,
    integral_image_eq_integral_abs_det_fderiv_smul volume
      (measurableSet_Ioo.prod measurableSet_Ioo)
      (fun p _ => (hasFDerivAt_Phi p).hasFDerivWithinAt) Phi_injOn]
  refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
  simp only [det_PhiD, abs_neg, smul_eq_mul]
  rw [abs_of_pos hp.2.1]

theorem fubini_sq (H : ℝ × ℝ → ℝ) (hH : ContinuousOn H (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)) :
    ∫ p in Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, H p = ∫ u in (0:ℝ)..1, ∫ τ in (0:ℝ)..1, H (u, τ) := by
  have hint : IntegrableOn H (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) (volume.prod volume) :=
    (hH.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have := setIntegral_prod H hint
  rw [← Measure.volume_eq_prod] at this
  rw [this]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- evaluation at a tuple as a CLM -/
noncomputable def evalCLM {n : ℕ} (m : Fin n → E) : (E [⋀^Fin n]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ m).comp
    (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)

theorem evalCLM_apply {n : ℕ} (m : Fin n → E) (f : E [⋀^Fin n]→L[ℝ] ℝ) : evalCLM m f = f m := rfl

theorem integral_apply_alt {n : ℕ} (g : ℝ → E [⋀^Fin n]→L[ℝ] ℝ) (hg : IntervalIntegrable g volume 0 1)
    (m : Fin n → E) : (∫ t in (0:ℝ)..1, g t) m = ∫ t in (0:ℝ)..1, g t m := by
  have := (evalCLM m).intervalIntegral_comp_comm hg
  simpa [evalCLM_apply] using this.symm

/-- bilinear identity -/
theorem alt2_shift (φ : E [⋀^Fin 2]→L[ℝ] ℝ) (a b : E) (u : ℝ) :
    φ ![a + u • (b - a), b - a] = φ ![a, b] := by
  have h1 : ∀ v w : E, φ ![v, w] = φ.curryLeft v ![w] := fun v w => by
    rw [ContinuousAlternatingMap.curryLeft_apply_apply]
  have h2 : ∀ v w : E, φ ![v, w] = - φ ![w, v] := fun v w => by
    have := φ.map_swap (v := ![v, w]) (i := 0) (j := 1) (by decide)
    have e : (![v, w] ∘ Equiv.swap (0 : Fin 2) 1) = ![w, v] := by
      ext i; fin_cases i <;> simp
    rw [e] at this
    have h : φ ![w, v] = -φ ![v, w] := this
    linarith
  have h3 : ∀ x : E, φ ![x, x] = 0 := fun x =>
    φ.map_eq_zero_of_not_injective ![x, x] (by
      intro h; exact absurd (@h 0 1 rfl) (by decide))
  have h4 : ∀ v v' w : E, φ ![v + v', w] = φ ![v, w] + φ ![v', w] := fun v v' w => by
    simp only [h1, map_add, ContinuousAlternatingMap.add_apply]
  have h5 : ∀ (t : ℝ) (v w : E), φ ![t • v, w] = t * φ ![v, w] := fun t v w => by
    simp only [h1, map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have h6 : ∀ v v' w : E, φ ![v - v', w] = φ ![v, w] - φ ![v', w] := fun v v' w => by
    rw [sub_eq_add_neg, h4, ← neg_one_smul ℝ v', h5]; ring
  rw [h4, h5, h3, h2 a (b - a), h6, h3]; simp [h2 a b]


/-- The triangle with apex `c`. -/
def triE (c q r : E) : Set E :=
  {x | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ x = c + s • (q - c) + t • (r - c)}

theorem lineMap_mem_triE {c q r : E} {u τ : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hτ : τ ∈ Icc (0:ℝ) 1) :
    lineMap c (lineMap q r u) τ ∈ triE c q r := by
  refine ⟨τ * (1 - u), τ * u, mul_nonneg hτ.1 (by linarith [hu.2]), mul_nonneg hτ.1 hu.1, ?_, ?_⟩
  · nlinarith [hτ.2, hτ.1]
  · simp only [lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, mul_smul, one_smul, smul_add]
    module

/-- clamp -/
def clampI (x : ℝ) : ℝ := max 0 (min 1 x)

theorem continuous_clampI : Continuous clampI := by unfold clampI; fun_prop

theorem clampI_mem (x : ℝ) : clampI x ∈ Icc (0:ℝ) 1 := by
  unfold clampI; constructor
  · exact le_max_left _ _
  · exact max_le zero_le_one (min_le_left _ _)

theorem clampI_of_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : clampI x = x := by
  unfold clampI; rw [min_eq_right hx.2, max_eq_right hx.1]

/-- the radial integrand for a point `x` and tangent vector `v`. -/
theorem poinc_apply_vec (φ : E → E [⋀^Fin 2]→L[ℝ] ℝ) (c x v : E)
    (hint : IntervalIntegrable (fun τ : ℝ => τ ^ 1 • (φ (lineMap c x τ)).curryLeft (x - c))
      volume 0 1) :
    TauCeti.poincareHomotopy c φ x ![v] = ∫ τ in (0:ℝ)..1, τ * φ (lineMap c x τ) ![x - c, v] := by
  rw [TauCeti.poincareHomotopy_apply, integral_apply_alt _ hint]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
    smul_eq_mul, pow_one]

theorem integrand_intervalIntegrable (φ : E → E [⋀^Fin 2]→L[ℝ] ℝ) {c q r : E}
    (hφ : ContinuousOn φ (triE c q r)) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun τ : ℝ => τ ^ 1 • (φ (lineMap c (lineMap q r u) τ)).curryLeft
      (lineMap q r u - c)) volume 0 1 := by
  have hc : ContinuousOn (fun τ : ℝ => φ (lineMap c (lineMap q r u) τ)) (Icc (0:ℝ) 1) :=
    hφ.comp (by fun_prop : Continuous fun τ : ℝ => lineMap c (lineMap q r u) τ).continuousOn
      (fun τ hτ => lineMap_mem_triE hu hτ)
  have h2 := ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1)).continuous.comp_continuousOn
    hc).clm_apply (continuousOn_const (c := lineMap q r u - c))
  refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
  exact (continuousOn_id.pow 1).smul h2

/-- clamped integrand, jointly continuous -/
noncomputable def Fcl (φ : E → E [⋀^Fin 2]→L[ℝ] ℝ) (c q r : E) (p : ℝ × ℝ) :
    E [⋀^Fin 1]→L[ℝ] ℝ :=
  (clampI p.2) ^ 1 • (φ (lineMap c (lineMap q r (clampI p.1)) (clampI p.2))).curryLeft
    (lineMap q r (clampI p.1) - c)

theorem continuous_Fcl (φ : E → E [⋀^Fin 2]→L[ℝ] ℝ) {c q r : E}
    (hφ : ContinuousOn φ (triE c q r)) : Continuous (Fcl φ c q r) := by
  have hpt : Continuous fun p : ℝ × ℝ => lineMap c (lineMap q r (clampI p.1)) (clampI p.2) := by
    have := continuous_clampI
    fun_prop
  have hφc : Continuous fun p : ℝ × ℝ => φ (lineMap c (lineMap q r (clampI p.1)) (clampI p.2)) :=
    hφ.comp_continuous hpt (fun p => lineMap_mem_triE (clampI_mem _) (clampI_mem _))
  have h2 := ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1)).continuous.comp
    hφc).clm_apply (by have := continuous_clampI; fun_prop :
      Continuous fun p : ℝ × ℝ => lineMap q r (clampI p.1) - c)
  exact ((continuous_clampI.comp continuous_snd).pow 1).smul h2

theorem poinc_eq_param (φ : E → E [⋀^Fin 2]→L[ℝ] ℝ) (c q r : E) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    TauCeti.poincareHomotopy c φ (lineMap q r u) = ∫ τ in (0:ℝ)..1, Fcl φ c q r (u, τ) := by
  rw [TauCeti.poincareHomotopy_apply]
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le zero_le_one] at hτ
  simp only [Fcl, clampI_of_mem hu, clampI_of_mem hτ]

theorem rhs_eq (φ : E → E [⋀^Fin 2]→L[ℝ] ℝ) (c q r : E) (hφ : ContinuousOn φ (triE c q r)) :
    TauCeti.poincareHomotopy q (TauCeti.poincareHomotopy c φ) r ![] =
      ∫ u in (0:ℝ)..1, ∫ τ in (0:ℝ)..1,
        τ * φ (lineMap c (lineMap q r u) τ) ![lineMap q r u - c, r - q] := by
  set A := TauCeti.poincareHomotopy c φ with hA
  have hAc : Continuous fun u : ℝ => ∫ τ in (0:ℝ)..1, Fcl φ c q r (u, τ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u τ => Fcl φ c q r (u, τ)) (continuous_Fcl φ hφ) 0 1
  have hcont : ContinuousOn (fun u : ℝ => (A (lineMap q r u)).curryLeft (r - q)) (Icc (0:ℝ) 1) := by
    have h2 := ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 0)).continuous.comp
      hAc).clm_apply (continuous_const (y := r - q))
    refine h2.continuousOn.congr fun u hu => ?_
    simp only [Function.comp_apply]
    rw [hA, poinc_eq_param φ c q r hu]
    rfl
  have hint : IntervalIntegrable (fun u : ℝ => (A (lineMap q r u)).curryLeft (r - q)) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  rw [TauCeti.poincareHomotopy_apply]
  simp only [pow_zero, one_smul]
  rw [integral_apply_alt _ hint]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le zero_le_one] at hu
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply]
  have := poinc_apply_vec φ c (lineMap q r u) (r - q) (integrand_intervalIntegrable φ hφ hu)
  rw [← this]

theorem pure_tri_eq (φ : E → E [⋀^Fin 2]→L[ℝ] ℝ) (c q r : E) (hφ : ContinuousOn φ (triE c q r)) :
    ∫ st in triClosed, φ (c + st.1 • (q - c) + st.2 • (r - c)) ![q - c, r - c] =
      TauCeti.poincareHomotopy q (TauCeti.poincareHomotopy c φ) r ![] := by
  rw [cov_tri (fun st => φ (c + st.1 • (q - c) + st.2 • (r - c)) ![q - c, r - c]),
    rhs_eq φ c q r hφ]
  have hmem : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1,
      c + (Phi p).1 • (q - c) + (Phi p).2 • (r - c) ∈ triE c q r := by
    rintro ⟨u, τ⟩ ⟨hu, hτ⟩
    refine ⟨(Phi (u, τ)).1, (Phi (u, τ)).2, ?_, ?_, ?_, rfl⟩
    · exact mul_nonneg hτ.1 (by simp only; linarith [hu.2])
    · exact mul_nonneg hτ.1 hu.1
    · simp only [Phi]; nlinarith [hτ.2, hτ.1]
  have hpt : Continuous fun p : ℝ × ℝ => c + (Phi p).1 • (q - c) + (Phi p).2 • (r - c) := by
    unfold Phi; fun_prop
  have hH : ContinuousOn (fun p : ℝ × ℝ => p.2 * φ (c + (Phi p).1 • (q - c) + (Phi p).2 • (r - c))
      ![q - c, r - c]) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => φ (c + (Phi p).1 • (q - c) + (Phi p).2 • (r - c)))
        (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := hφ.comp hpt.continuousOn hmem
    have h2 := (evalCLM (E := E) ![q - c, r - c]).continuous.comp_continuousOn h1
    exact continuous_snd.continuousOn.mul h2
  rw [fubini_sq _ hH]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le zero_le_one] at hu
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le zero_le_one] at hτ
  simp only
  have hp : c + (Phi (u, τ)).1 • (q - c) + (Phi (u, τ)).2 • (r - c) = lineMap c (lineMap q r u) τ := by
    simp only [Phi, lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  have hv : lineMap q r u - c = (q - c) + u • ((r - c) - (q - c)) := by
    simp only [lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  have hw : r - q = (r - c) - (q - c) := by abel
  rw [hp, hv, hw, alt2_shift]

end EinsteinSmallDiameter.Construction.EngineAFlatPure
