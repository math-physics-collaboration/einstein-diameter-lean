import EinsteinSmallDiameter.AHL2.CutoffLeaves
import TauCeti.Geometry.Manifold.Riemannian.FormMetric

/-!
# Proof of lemma AN8 (`AnalysisLeaves.energy_bound`): the cut-off energy estimate

For `β` closed, coclosed and `L²`, `γ = L_{ξ_j} β`, `η = ι_{ξ_j} β`, `f = χ_R²` (`R ≥ 4`):
`F := ∫ χ_R² |γ|² = ∫ ⟨dη, f γ⟩ = −∫ ⟨η, ι_{grad f} γ⟩` (AN5, AN4, AN6, taken as hypotheses).
Pointwise (AL2, GE7, CU4): `|⟨η, ι_{grad f} γ⟩| ≤ K₀ (χ_R |γ|) (1_{r ≥ R} |β|)
≤ ½ χ_R² |γ|² + ½ K₀² 1_{r ≥ R} |β|²` (`2ab ≤ a² + b²` in place of Cauchy–Schwarz). Integrating
(both terms integrable: the first is continuous with compact support, the second is dominated by
`|β|² ∈ L¹`): `F ≤ ½ F + ½ K₀² T`, so `F ≤ K₀² T`.
Every integral below is of an integrable function (`integrable_energy`, `integrable_bound`,
`integrable_cross`).
-/

open scoped ContDiff Manifold Topology
open Bundle MeasureTheory

namespace EinsteinSmallDiameter.AHL2.AnalysisAN8Aux1

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (G : AtiyahHitchinGeometry)

/-- Copy of `AnalysisLeaves.interiorForm_val` (that file cannot be imported here). -/
theorem interiorForm_val (j : Fin 3) {k : ℕ} (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ (k + 1)) :
    (interiorForm G j β).val = TauCeti.RoughForm.interior (gen G j) β.val := by
  unfold interiorForm
  rw [dif_pos ((β.isSmoothForm.interior (GeomLeaves.gen_smooth G j)).mem_smoothBundleForms)]

/-- `f = χ_R²` as a smooth function. -/
noncomputable def fR {R : ℝ} (hR : 4 ≤ R) : C^∞⟮𝓘₄, G.Y; ℝ⟯ :=
  ⟨fun y ↦ cutoff G R y ^ 2, (CutoffLeaves.cutoff_smooth G hR).pow 2⟩

theorem coe_fR {R : ℝ} (hR : 4 ≤ R) : ⇑(fR G hR) = fun y ↦ cutoff G R y ^ 2 := rfl

theorem fR_hasCompactSupport {R : ℝ} (hR : 4 ≤ R) : HasCompactSupport (fR G hR) := by
  rw [coe_fR]
  exact (CutoffLeaves.cutoff_props G hR).2.2.2.comp_left (g := fun x : ℝ ↦ x ^ 2) (by norm_num)

/-- The pairing of two smooth forms is continuous. -/
theorem continuous_inner_smooth {k : ℕ} (α α' : TauCeti.SmoothForm 𝓘₄ G.Y ℝ k) :
    Continuous (fun y ↦ TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) k (α.val y) (α'.val y)) := by
  have : IsManifold 𝓘₄ (∞ + 1) G.Y := by simpa using (inferInstance : IsManifold 𝓘₄ ∞ G.Y)
  exact (TauCeti.IsSmoothForm.contMDiff_alternatingFormInner α.isSmoothForm α'.isSmoothForm).continuous

theorem nsq_nonneg {k : ℕ} (α : TauCeti.RoughForm 𝓘₄ G.Y ℝ k) (y : G.Y) : 0 ≤ nsq α y :=
  TauCeti.alternatingFormInner_self_nonneg _

/-- The energy density `χ_R² |γ|²` is integrable (continuous, compact support). -/
theorem integrable_energy {R : ℝ} (hR : 4 ≤ R) (γ : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) :
    Integrable (fun y ↦ cutoff G R y ^ 2 * nsq γ.val y) (TauCeti.riemannianVolume 𝓘₄ G.Y) := by
  have hc : Continuous (fun y ↦ cutoff G R y ^ 2 * nsq γ.val y) :=
    ((CutoffLeaves.cutoff_smooth G hR).continuous.pow 2).mul (continuous_inner_smooth G γ γ)
  have hs : HasCompactSupport (fun y ↦ cutoff G R y ^ 2 * nsq γ.val y) :=
    (fR_hasCompactSupport G hR).mul_right
  exact hc.integrable_of_hasCompactSupport hs

theorem measurableSet_tail (R : ℝ) : MeasurableSet {y : G.Y | R ≤ G.r y} :=
  measurableSet_le measurable_const G.r_continuous.measurable

/-- The tail density `1_{r ≥ R} |β|²` is integrable. -/
theorem integrable_tail (R : ℝ) (β : TauCeti.RoughForm 𝓘₄ G.Y ℝ 2)
    (hL2 : Integrable (nsq β) (TauCeti.riemannianVolume 𝓘₄ G.Y)) :
    Integrable (Set.indicator {y | R ≤ G.r y} (nsq β)) (TauCeti.riemannianVolume 𝓘₄ G.Y) :=
  hL2.indicator (measurableSet_tail G R)

/-- The dominating function `½ χ_R² |γ|² + ½ K₀² 1_{r ≥ R} |β|²` is integrable. -/
theorem integrable_bound {R : ℝ} (hR : 4 ≤ R) (K₀ : ℝ) (β : TauCeti.RoughForm 𝓘₄ G.Y ℝ 2)
    (γ : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2)
    (hL2 : Integrable (nsq β) (TauCeti.riemannianVolume 𝓘₄ G.Y)) :
    Integrable (fun y ↦ 1 / 2 * (cutoff G R y ^ 2 * nsq γ.val y) +
      K₀ ^ 2 / 2 * Set.indicator {y | R ≤ G.r y} (nsq β) y) (TauCeti.riemannianVolume 𝓘₄ G.Y) :=
  ((integrable_energy G hR γ).const_mul _).add ((integrable_tail G R β hL2).const_mul _)

/-- `x y ≤ ½ x² + ½ y²` in the form used below. -/
theorem amgm (K a b : ℝ) : K * a * b ≤ 1 / 2 * a ^ 2 + K ^ 2 / 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - K * b)]

/-- **The pointwise bound.** With `C ≥ 0` from GE7 and `C' ≥ 0` from CU4 and `K₀ = 4 C C'`:
`|⟨ι_ξ β, ι_{grad χ_R²} γ⟩| ≤ ½ χ_R² |γ|² + ½ K₀² 1_{r ≥ R} |β|²`. -/
theorem pointwise_bound {C C' : ℝ} (hC0 : 0 ≤ C) (_hC'0 : 0 ≤ C')
    (hC : ∀ (j : Fin 3) (y : G.Y), 4 ≤ G.r y → ‖gen G j y‖ ≤ C * G.r y)
    (hC' : ∀ R : ℝ, 4 ≤ R → ∀ y : G.Y,
      ‖TauCeti.Manifold.mgradient 𝓘₄ (fun x ↦ cutoff G R x ^ 2) y‖ ≤ C' / R * cutoff G R y ∧
      (TauCeti.Manifold.mgradient 𝓘₄ (fun x ↦ cutoff G R x ^ 2) y ≠ 0 → R ≤ G.r y ∧ G.r y ≤ 2 * R))
    {R : ℝ} (hR : 4 ≤ R) (j : Fin 3) (β γ : TauCeti.RoughForm 𝓘₄ G.Y ℝ 2) (y : G.Y) :
    |TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1 (TauCeti.RoughForm.interior (gen G j) β y)
        (TauCeti.RoughForm.interior (TauCeti.Manifold.mgradient 𝓘₄ (fun x ↦ cutoff G R x ^ 2)) γ y)| ≤
      1 / 2 * (cutoff G R y ^ 2 * nsq γ y) +
        (4 * C * C') ^ 2 / 2 * Set.indicator {y | R ≤ G.r y} (nsq β) y := by
  set W := TauCeti.Manifold.mgradient 𝓘₄ (fun x ↦ cutoff G R x ^ 2) with hW
  have hAL2 := AlgebraLeaves.abs_inner_interior_le (gen G j) W β γ y
  have hβ0 := nsq_nonneg G β y
  have hγ0 := nsq_nonneg G γ y
  have hχ := ((CutoffLeaves.cutoff_props G hR).1 y)
  have hind0 : 0 ≤ Set.indicator {y | R ≤ G.r y} (nsq β) y :=
    Set.indicator_nonneg (fun x _ ↦ nsq_nonneg G β x) y
  have hrhs0 : 0 ≤ 1 / 2 * (cutoff G R y ^ 2 * nsq γ y) +
      (4 * C * C') ^ 2 / 2 * Set.indicator {y | R ≤ G.r y} (nsq β) y := by positivity
  by_cases hW0 : W y = 0
  · have : 2 * ‖gen G j y‖ * ‖W y‖ * Real.sqrt (nsq β y) * Real.sqrt (nsq γ y) = 0 := by
      rw [hW0, norm_zero]; ring
    linarith
  · obtain ⟨hRr, hr2R⟩ := (hC' R hR y).2 hW0
    have hWle := (hC' R hR y).1
    have hRpos : 0 < R := by linarith
    have hX : ‖gen G j y‖ ≤ C * (2 * R) :=
      (hC j y (le_trans hR hRr)).trans (mul_le_mul_of_nonneg_left hr2R hC0)
    have hind : Set.indicator {y | R ≤ G.r y} (nsq β) y = nsq β y :=
      Set.indicator_of_mem (show y ∈ {y | R ≤ G.r y} from hRr) _
    -- `2 |X| |W| ≤ 4 C C' χ_R`
    have hXW : 2 * ‖gen G j y‖ * ‖W y‖ ≤ 4 * C * C' * cutoff G R y := by
      have h1 : ‖gen G j y‖ * ‖W y‖ ≤ (C * (2 * R)) * (C' / R * cutoff G R y) :=
        mul_le_mul hX hWle (norm_nonneg _) (by positivity)
      have h2 : (C * (2 * R)) * (C' / R * cutoff G R y) = 2 * C * C' * cutoff G R y := by
        field_simp
      nlinarith
    have hsb := Real.sqrt_nonneg (nsq β y)
    have hsg := Real.sqrt_nonneg (nsq γ y)
    have hstep : 2 * ‖gen G j y‖ * ‖W y‖ * Real.sqrt (nsq β y) * Real.sqrt (nsq γ y) ≤
        4 * C * C' * cutoff G R y * Real.sqrt (nsq β y) * Real.sqrt (nsq γ y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXW hsb) hsg
    have hag := amgm (4 * C * C') (cutoff G R y * Real.sqrt (nsq γ y)) (Real.sqrt (nsq β y))
    have e1 : (cutoff G R y * Real.sqrt (nsq γ y)) ^ 2 = cutoff G R y ^ 2 * nsq γ y := by
      rw [mul_pow, Real.sq_sqrt hγ0]
    have e2 : Real.sqrt (nsq β y) ^ 2 = nsq β y := Real.sq_sqrt hβ0
    rw [e1, e2] at hag
    rw [hind]
    calc _ ≤ _ := hAL2
      _ ≤ _ := hstep
      _ = 4 * C * C' * (cutoff G R y * Real.sqrt (nsq γ y)) * Real.sqrt (nsq β y) := by ring
      _ ≤ _ := hag

set_option maxRecDepth 20000 in
/-- **AN8**, with AN4, AN5, AN6 as hypotheses (`hcod`, `hcartan`, `hgreen`). -/
theorem energy_bound
    (hcod : ∀ (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2),
      TauCeti.SmoothForm.codifferential G.orientation (show 1 + 1 + 2 = 4 by norm_num) β = 0 →
      TauCeti.SmoothForm.codifferential G.orientation (show 1 + 1 + 2 = 4 by norm_num) (lieForm G j β) = 0)
    (hcartan : ∀ (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2), TauCeti.mextDerivₗ 𝓘₄ 2 β = 0 →
      lieForm G j β = TauCeti.mextDerivₗ 𝓘₄ 1 (interiorForm G j β))
    (hgreen : ∀ (f : C^∞⟮𝓘₄, G.Y; ℝ⟯), HasCompactSupport f →
      ∀ (η : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 1) (γ : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2),
      TauCeti.SmoothForm.codifferential G.orientation (show 1 + 1 + 2 = 4 by norm_num) γ = 0 →
      ∫ y, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 ((TauCeti.mextDerivₗ 𝓘₄ 1 η).val y)
          (f y • γ.val y) ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) =
        -∫ y, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1 (η.val y)
          (TauCeti.RoughForm.interior (TauCeti.Manifold.mgradient 𝓘₄ f) γ.val y)
            ∂(TauCeti.riemannianVolume 𝓘₄ G.Y))
    (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) (hd : TauCeti.mextDerivₗ 𝓘₄ 2 β = 0)
    (hδ : TauCeti.SmoothForm.codifferential G.orientation (show 1 + 1 + 2 = 4 by norm_num) β = 0)
    (hL2 : Integrable (nsq β.val) (TauCeti.riemannianVolume 𝓘₄ G.Y)) :
    ∃ K : ℝ, ∀ R : ℝ, 4 ≤ R →
      ∫ y, cutoff G R y ^ 2 * nsq (lieForm G j β).val y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) ≤
        K * ∫ y, Set.indicator {y | R ≤ G.r y} (nsq β.val) y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) := by
  obtain ⟨C, hC⟩ := GeomLeaves.norm_gen_le G
  obtain ⟨C', hC'⟩ := CutoffLeaves.cutoff_grad G
  -- make the constants nonnegative
  have hCm : ∀ (j : Fin 3) (y : G.Y), 4 ≤ G.r y → ‖gen G j y‖ ≤ max C 0 * G.r y := fun j y hy ↦
    (hC j y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hC'm : ∀ R : ℝ, 4 ≤ R → ∀ y : G.Y,
      ‖TauCeti.Manifold.mgradient 𝓘₄ (fun x ↦ cutoff G R x ^ 2) y‖ ≤ max C' 0 / R * cutoff G R y ∧
      (TauCeti.Manifold.mgradient 𝓘₄ (fun x ↦ cutoff G R x ^ 2) y ≠ 0 →
        R ≤ G.r y ∧ G.r y ≤ 2 * R) := by
    intro R hR y
    refine ⟨(hC' R hR y).1.trans ?_, (hC' R hR y).2⟩
    have hχ := ((CutoffLeaves.cutoff_props G hR).1 y).1
    have hRpos : 0 < R := by linarith
    gcongr
    exact le_max_left _ _
  set K₀ := 4 * max C 0 * max C' 0 with hK₀
  refine ⟨K₀ ^ 2, fun R hR ↦ ?_⟩
  have h1 := hcod j β hδ
  have h2 := hgreen (fR G hR) (fR_hasCompactSupport G hR) (interiorForm G j β) (lieForm G j β)
  have hG := h2 h1
  rw [← hcartan j β hd] at hG
  -- the left side of Green's formula is the cut-off energy
  have hlhs : (fun y ↦ TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 ((lieForm G j β).val y)
      (fR G hR y • (lieForm G j β).val y)) =
      fun y ↦ cutoff G R y ^ 2 * nsq (lieForm G j β).val y := by
    funext y
    rw [map_smul, smul_eq_mul]
    rfl
  rw [hlhs] at hG
  -- the cross term
  set h : G.Y → ℝ := fun y ↦ TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1
    ((interiorForm G j β).val y)
    (TauCeti.RoughForm.interior (TauCeti.Manifold.mgradient 𝓘₄ (fR G hR)) (lieForm G j β).val y) with hh
  set g : G.Y → ℝ := fun y ↦ 1 / 2 * (cutoff G R y ^ 2 * nsq (lieForm G j β).val y) +
      K₀ ^ 2 / 2 * Set.indicator {y | R ≤ G.r y} (nsq β.val) y with hg
  have hpt : ∀ y, |h y| ≤ g y := by
    intro y
    simp only [hh, hg, interiorForm_val, coe_fR]
    exact pointwise_bound G (le_max_right _ _) (le_max_right _ _) hCm hC'm hR j β.val (lieForm G j β).val y
  have hgi : Integrable g (TauCeti.riemannianVolume 𝓘₄ G.Y) := integrable_bound G hR K₀ β.val (lieForm G j β) hL2
  -- `h` is continuous (pairing of two smooth forms), hence measurable, and dominated by `g`
  have hhc : Continuous h := by
    have := continuous_inner_smooth G (interiorForm G j β) (TauCeti.SmoothForm.gradInteriorₗ (fR G hR) 1 (lieForm G j β))
    simpa only [TauCeti.SmoothForm.coe_gradInteriorₗ] using this
  have hhi : Integrable h (TauCeti.riemannianVolume 𝓘₄ G.Y) :=
    hgi.mono' hhc.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact hpt y)
  have hEi := integrable_energy G hR (lieForm G j β)
  have hTi := integrable_tail G R β.val hL2
  -- integrate
  have hle : -∫ y, h y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) ≤ ∫ y, g y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) := by
    calc -∫ y, h y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) ≤ ∫ y, -h y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) := by rw [integral_neg]
      _ ≤ ∫ y, g y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) := integral_mono hhi.neg hgi fun y ↦ (neg_le_abs _).trans (hpt y)
  have hgint : ∫ y, g y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) = 1 / 2 * ∫ y, cutoff G R y ^ 2 * nsq (lieForm G j β).val y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) +
      K₀ ^ 2 / 2 * ∫ y, Set.indicator {y | R ≤ G.r y} (nsq β.val) y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) := by
    rw [hg, integral_add (hEi.const_mul _) (hTi.const_mul _), integral_const_mul, integral_const_mul]
  rw [← hG, hgint] at hle
  linarith

end EinsteinSmallDiameter.AHL2.AnalysisAN8Aux1
