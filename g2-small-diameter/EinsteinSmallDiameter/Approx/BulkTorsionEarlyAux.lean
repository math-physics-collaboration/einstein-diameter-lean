import EinsteinSmallDiameter.Approx.AtlasParts
import EinsteinSmallDiameter.Approx.ShellBoundsAux

/-!
# Helpers for the crude bound `bt_early`

Generic Hölder-norm estimates on a ball of `ℝ⁷`: the exterior derivative of a `C^{2,α}` form is `C^{1,α}`
(`bte_holder_d`), and `C^{2,0} ≤ 3 C^{2,α}` (`bte_h20_le`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace BulkTorsionEarly

open Construction Existence Nil

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `‖iteratedFDeriv 2‖`-distance equals that of `fderiv (fderiv ·)`. -/
theorem bte_edist_it2 (f : E → W) (x y : E) :
    edist (iteratedFDeriv ℝ 2 f x) (iteratedFDeriv ℝ 2 f y) =
      edist (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ f) y) := by
  have h : ∀ z, iteratedFDeriv ℝ 2 f z =
      (continuousMultilinearCurryRightEquiv' ℝ 1 E W).symm (iteratedFDeriv ℝ 1 (fderiv ℝ f) z) := fun z => by
    rw [iteratedFDeriv_succ_eq_comp_right]; rfl
  have h1 : ∀ z, iteratedFDeriv ℝ 1 (fderiv ℝ f) z =
      (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] W)).symm (fderiv ℝ (fderiv ℝ f) z) := fun z => by
    ext m; simp
  rw [h x, h y, (continuousMultilinearCurryRightEquiv' ℝ 1 E W).symm.isometry.edist_eq,
    h1 x, h1 y]
  exact (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] W)).symm.isometry.edist_eq _ _

/-- `‖L ∘ A‖ ≤ c ‖A‖` for a bounded linear map `L` of operator norm `≤ c`. -/
theorem bte_L_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : (E →L[ℝ] W) →L[ℝ] V)
    {c : ℝ} (hc : 0 ≤ c) (hL : ∀ u, ‖L u‖ ≤ c * ‖u‖) (A : E →L[ℝ] (E →L[ℝ] W)) :
    ‖L.comp A‖ ≤ c * ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.comp_apply]
  refine (hL _).trans ?_
  have h1 : ‖A v‖ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
  nlinarith [norm_nonneg (A v), norm_nonneg A, norm_nonneg v]

theorem bte_L_edist {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : (E →L[ℝ] W) →L[ℝ] V)
    {c : ℝ} (hc : 0 ≤ c) (hL : ∀ u, ‖L u‖ ≤ c * ‖u‖) (a b : E →L[ℝ] (E →L[ℝ] W)) :
    edist (L.comp a) (L.comp b) ≤ ENNReal.ofReal c * edist a b := by
  rw [edist_eq_enorm_sub, edist_eq_enorm_sub, ← ContinuousLinearMap.comp_sub]
  have h2 := bte_L_comp L hc hL (a - b)
  calc _ = ENNReal.ofReal ‖L.comp (a - b)‖ := (ofReal_norm (L.comp (a - b))).symm
    _ ≤ ENNReal.ofReal (c * ‖a - b‖) := ENNReal.ofReal_le_ofReal h2
    _ = ENNReal.ofReal c * ‖a - b‖ₑ := by
        rw [ENNReal.ofReal_mul hc, ofReal_norm (a - b)]

/-- Chain rule for `x ↦ L (G x)` with `L` a bounded linear map. -/
theorem bte_fderiv_L {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : (E →L[ℝ] W) →L[ℝ] V)
    (G : E → (E →L[ℝ] W)) (x : E) (hG : DifferentiableAt ℝ G x) :
    fderiv ℝ (fun z => L (G z)) x = L.comp (fderiv ℝ G x) :=
  (L.hasFDerivAt.comp x hG.hasFDerivAt).fderiv

end Generic

/-- **`d` costs one derivative, with the Hölder exponent kept**: for smooth `w : ℝ⁷ → Λ³`,
`‖dw‖_{C^{1,α}(s)} ≤ 4‖w‖_{C^{2,α}(s)}`. -/
theorem bte_holder_d (α : ℝ≥0) (s : Set E7) (w : E7 → Alt 3) (hw : ContDiff ℝ ∞ w) :
    holderENormOn 1 α s (fun x => extDeriv w x) ≤ 4 * holderENormOn 2 α s w := by
  have hd2 : ∀ x, DifferentiableAt ℝ (fderiv ℝ w) x := fun x =>
    ((hw.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have hLb : ∀ u : E7 →L[ℝ] Alt 3, ‖ShellBoundsAux.Lalt 3 u‖ ≤ 4 * ‖u‖ := fun u => by
    have := ShellBoundsAux.Lalt_bound 3 u
    norm_num at this
    exact this
  have hg : (fun x => extDeriv w x) = fun x => ShellBoundsAux.Lalt 3 (fderiv ℝ w x) := rfl
  have hfd : ∀ x, fderiv ℝ (fun x => extDeriv w x) x =
      (ShellBoundsAux.Lalt 3).comp (fderiv ℝ (fderiv ℝ w) x) := by
    intro x
    rw [hg]
    exact bte_fderiv_L (ShellBoundsAux.Lalt 3) (fderiv ℝ w) x (hd2 x)
  rw [holderENormOn_one_eq]
  unfold holderENormOn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have e0 : (⨆ x ∈ s, ‖extDeriv w x‖ₑ) ≤ 4 * ⨆ x ∈ s, ‖iteratedFDeriv ℝ 1 w x‖ₑ := by
    refine iSup₂_le fun x hx => ?_
    have h1 : ‖extDeriv w x‖ ≤ 4 * ‖iteratedFDeriv ℝ 1 w x‖ := by
      rw [Existence.AtlasPartsAux4.apa4_it1]
      exact hLb _
    calc ‖extDeriv w x‖ₑ = ENNReal.ofReal ‖extDeriv w x‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (4 * ‖iteratedFDeriv ℝ 1 w x‖) := ENNReal.ofReal_le_ofReal h1
      _ = 4 * ‖iteratedFDeriv ℝ 1 w x‖ₑ := by
          rw [ENNReal.ofReal_mul (by norm_num), ofReal_norm]; simp
      _ ≤ 4 * ⨆ x ∈ s, ‖iteratedFDeriv ℝ 1 w x‖ₑ := by
          gcongr
          exact le_iSup₂ (f := fun x _ => ‖iteratedFDeriv ℝ 1 w x‖ₑ) x hx
  have e1 : (⨆ x ∈ s, ‖fderiv ℝ (fun x => extDeriv w x) x‖ₑ) ≤ 4 * ⨆ x ∈ s, ‖iteratedFDeriv ℝ 2 w x‖ₑ := by
    refine iSup₂_le fun x hx => ?_
    rw [hfd x]
    have h1 := bte_L_comp (E := E7) (ShellBoundsAux.Lalt 3) (c := 4) (by norm_num) hLb (fderiv ℝ (fderiv ℝ w) x)
    rw [← Existence.AtlasPartsAux4.apa4_it2] at h1
    calc ‖(ShellBoundsAux.Lalt 3).comp (fderiv ℝ (fderiv ℝ w) x)‖ₑ
        = ENNReal.ofReal ‖(ShellBoundsAux.Lalt 3).comp (fderiv ℝ (fderiv ℝ w) x)‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (4 * ‖iteratedFDeriv ℝ 2 w x‖) := ENNReal.ofReal_le_ofReal h1
      _ = 4 * ‖iteratedFDeriv ℝ 2 w x‖ₑ := by
          rw [ENNReal.ofReal_mul (by norm_num), ofReal_norm]; simp
      _ ≤ 4 * ⨆ x ∈ s, ‖iteratedFDeriv ℝ 2 w x‖ₑ := by
          gcongr
          exact le_iSup₂ (f := fun x _ => ‖iteratedFDeriv ℝ 2 w x‖ₑ) x hx
  have e2 : eHolderNorm α (s.domRestrict (fderiv ℝ (fun x => extDeriv w x))) ≤
      4 * eHolderNorm α (s.domRestrict (iteratedFDeriv ℝ 2 w)) := by
    refine Existence.holder_domRestrict_le fun x hx y hy => ?_
    have hxy := Existence.edist_le_holder_domRestrict (α := α) (s := s) (iteratedFDeriv ℝ 2 w) hx hy
    rw [hfd x, hfd y]
    have h1 := bte_L_edist (E := E7) (ShellBoundsAux.Lalt 3) (c := 4) (by norm_num) hLb
      (fderiv ℝ (fderiv ℝ w) x) (fderiv ℝ (fderiv ℝ w) y)
    have h4 : ENNReal.ofReal 4 = 4 := by simp
    rw [h4] at h1
    calc _ ≤ 4 * edist (iteratedFDeriv ℝ 2 w x) (iteratedFDeriv ℝ 2 w y) := by
          rw [bte_edist_it2 (E := E7) (W := Alt 3)]; exact h1
      _ ≤ 4 * (eHolderNorm α (s.domRestrict (iteratedFDeriv ℝ 2 w)) * edist x y ^ (α : ℝ)) := by gcongr
      _ = _ := by ring
  set S0 := ⨆ x ∈ s, ‖iteratedFDeriv ℝ 0 w x‖ₑ
  set S1 := ⨆ x ∈ s, ‖iteratedFDeriv ℝ 1 w x‖ₑ
  set S2 := ⨆ x ∈ s, ‖iteratedFDeriv ℝ 2 w x‖ₑ
  set Hh := eHolderNorm α (s.domRestrict (iteratedFDeriv ℝ 2 w))
  calc _ ≤ 4 * S1 + 4 * S2 + 4 * Hh := add_le_add (add_le_add e0 e1) e2
    _ ≤ 4 * S1 + 4 * S2 + 4 * Hh + 4 * S0 := le_self_add
    _ = _ := by ring

section Gen2

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `C^{2,0} ≤ 3 C^{2,α}`. -/
theorem bte_h20_le (α : ℝ≥0) (s : Set E7) (f : E7 → W) :
    holderENormOn 2 0 s f ≤ 3 * holderENormOn 2 α s f := by
  have hH : eHolderNorm 0 (s.domRestrict (iteratedFDeriv ℝ 2 f)) ≤ 2 * ⨆ x ∈ s, ‖iteratedFDeriv ℝ 2 f x‖ₑ := by
    refine Existence.holder_domRestrict_le fun x hx y hy => ?_
    simp only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one]
    have hx' : ‖iteratedFDeriv ℝ 2 f x‖ₑ ≤ ⨆ x ∈ s, ‖iteratedFDeriv ℝ 2 f x‖ₑ :=
      le_iSup₂ (f := fun x _ => ‖iteratedFDeriv ℝ 2 f x‖ₑ) x hx
    have hy' : ‖iteratedFDeriv ℝ 2 f y‖ₑ ≤ ⨆ x ∈ s, ‖iteratedFDeriv ℝ 2 f x‖ₑ :=
      le_iSup₂ (f := fun x _ => ‖iteratedFDeriv ℝ 2 f x‖ₑ) y hy
    calc edist (iteratedFDeriv ℝ 2 f x) (iteratedFDeriv ℝ 2 f y)
        ≤ ‖iteratedFDeriv ℝ 2 f x‖ₑ + ‖iteratedFDeriv ℝ 2 f y‖ₑ := by
          rw [edist_eq_enorm_sub]; exact enorm_sub_le
      _ ≤ _ + _ := add_le_add hx' hy'
      _ = _ := by rw [two_mul]
  unfold holderENormOn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  set S0 := ⨆ x ∈ s, ‖iteratedFDeriv ℝ 0 f x‖ₑ
  set S1 := ⨆ x ∈ s, ‖iteratedFDeriv ℝ 1 f x‖ₑ
  set S2 := ⨆ x ∈ s, ‖iteratedFDeriv ℝ 2 f x‖ₑ
  set Hh := eHolderNorm α (s.domRestrict (iteratedFDeriv ℝ 2 f))
  calc S0 + S1 + S2 + eHolderNorm 0 (s.domRestrict (iteratedFDeriv ℝ 2 f))
      ≤ S0 + S1 + S2 + 2 * S2 := by gcongr
    _ ≤ 3 * (S0 + S1 + S2 + Hh) := by
        have : S0 + S1 + S2 + 2 * S2 ≤ 3 * (S0 + S1 + S2) := by
          calc S0 + S1 + S2 + 2 * S2 ≤ S0 + S1 + S2 + 2 * (S0 + S1 + S2) := by gcongr; exact le_add_self.trans le_rfl
            _ = _ := by ring
        exact this.trans (mul_le_mul_right (le_self_add) 3)

/-- `C^{2,0}` norm of a constant. -/
theorem bte_holder_const (s : Set E7) (c : W) : holderENormOn 2 0 s (fun _ => c) ≤ ‖c‖ₑ := by
  unfold holderENormOn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h1 : ∀ j, j ≠ 0 → iteratedFDeriv ℝ j (fun _ : E7 => c) = 0 := fun j hj =>
    iteratedFDeriv_const_of_ne hj c
  have e1 : (⨆ x ∈ s, ‖iteratedFDeriv ℝ 1 (fun _ : E7 => c) x‖ₑ) = 0 := by
    refine le_antisymm (iSup₂_le fun x _ => ?_) zero_le
    rw [h1 1 one_ne_zero]; exact le_of_eq (by rw [← ofReal_norm, Pi.zero_apply, norm_zero]; simp)
  have e2 : (⨆ x ∈ s, ‖iteratedFDeriv ℝ 2 (fun _ : E7 => c) x‖ₑ) = 0 := by
    refine le_antisymm (iSup₂_le fun x _ => ?_) zero_le
    rw [h1 2 two_ne_zero]; exact le_of_eq (by rw [← ofReal_norm, Pi.zero_apply, norm_zero]; simp)
  have e3 : eHolderNorm 0 (s.domRestrict (iteratedFDeriv ℝ 2 (fun _ : E7 => c))) = 0 := by
    rw [h1 2 two_ne_zero]
    exact eHolderNorm_zero _ _
  have e0 : (⨆ x ∈ s, ‖iteratedFDeriv ℝ 0 (fun _ : E7 => c) x‖ₑ) ≤ ‖c‖ₑ := by
    refine iSup₂_le fun x _ => le_of_eq ?_
    rw [Existence.enorm_iteratedFDeriv_zero']
  rw [e1, e2, e3]
  simpa using e0

end Gen2

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **Crude chart bound for one datum.** For every datum `D` with a scale atlas `A` (balls of radius
`c₀ ≤ 1`), `ρ ≥ g_s` and the atlas bounds (`C^{2,α}` bound and metric equivalence of the rescaled
reading) give a bound `torsionChart D A x ≤ C` uniform in `x`: `ρ⁻⁴Φ^*T₁ = ρ⁻¹ d(w) − τ₀Θ(w)`, `w = ρ⁻³Φ^*φ`. -/
theorem bte_gen (D : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hα : α ≤ 1) :
    ∃ C : ℝ, ∀ x : D.M, torsionChart D A x ≤ ENNReal.ofReal C := by
  set C₀' : ℝ := max C₀ 1 with hC₀'
  have hC₀'pos : 0 < C₀' := lt_max_of_lt_right one_pos
  set Cadm : ℝ := max C₀' (C₀' ^ 4) with hCadm
  obtain ⟨Cθ, hCθ, hθ⟩ := Existence.AtlasPartsAux5.apa5_theta_comp Cadm (B := C₀') hC₀'pos.le
  have hKP : Existence.AtlasPartsAux5.apa5Adm Cadm ⊆ {w : Alt 3 | IsPositive w} := fun w hw => hw.1
  obtain ⟨M, hM⟩ := (isCompact_admissible Cadm).exists_bound_of_continuousOn
    (contDiffOn_Theta.continuousOn.mono hKP)
  have hs1 : IsOpen (Metric.ball (0 : E7) c₀) := Metric.isOpen_ball
  refine ⟨D.gs⁻¹ * (4 * C₀') + |D.τ₀| * (2 * (Cθ * (3 * C₀' + C₀') + max M 0)), fun x => ?_⟩
  have hρgs : D.gs ≤ D.ρ x := by
    unfold G2Datum.ρ
    exact le_min (le_max_right _ _) (by linarith [D.gs_lt, D.LT_lt])
  have hρpos : 0 < D.ρ x := csAux_rho_pos D x
  set ρ := D.ρ x with hρdef
  set Φ := A.chart x with hΦdef
  have hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ := A.smooth x
  set s := Metric.ball (0 : E7) c₀ with hsdef
  have hinv : ∀ p ∈ s, (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible := fun p hp => A.isInvertible x p hp
  set w : E7 → Alt 3 := fun p => ρ⁻¹ ^ 3 • chartReading Φ D.φ p with hw
  have hwcd : ContDiff ℝ ∞ w := (ShellBoundsAux.sba_reading_cd Φ hΦ D.φ D.smooth).const_smul _
  have hform : holderENormOn 2 α s w ≤ ENNReal.ofReal C₀ := A.form_bound x
  have hform' : holderENormOn 2 α s w ≤ ENNReal.ofReal C₀' :=
    hform.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hC₀ : 0 < C₀ := by
    have h := (A.metric_equiv x 0 (Metric.mem_ball_self hc₀) (E7.e 0)).2
    have hwp : IsPositive (w 0) := csAux_isPositive_smul
      (apa_reading_pos Φ D.φ 0 (hinv 0 (Metric.mem_ball_self hc₀)) (D.positive _)) (inv_ne_zero hρpos.ne')
    have hv : E7.e 0 ≠ 0 := fun h0 => by
      have := congrArg (E7.coord 0) h0; simp at this
    have hfv : frame (w 0) (E7.e 0) ≠ 0 := fun h0 => hv ((frame (w 0)).injective (by simpa using h0))
    have hn1 : 0 < ‖frame (w 0) (E7.e 0)‖ ^ 2 := by positivity
    have hn2 : 0 < ‖E7.e 0‖ ^ 2 := by
      have : 0 < ‖E7.e 0‖ := norm_pos_iff.2 hv
      positivity
    by_contra hneg
    rw [not_lt] at hneg
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hneg (neg_nonpos.2 hn2.le)]
  have hpos : ∀ p ∈ s, IsPositive (w p) := fun p hp => csAux_isPositive_smul
    (apa_reading_pos Φ D.φ p (hinv p hp) (D.positive _)) (inv_ne_zero hρpos.ne')
  have hadm : ∀ p ∈ s, w p ∈ Existence.AtlasPartsAux5.apa5Adm Cadm := by
    intro p hp
    have hn : ‖w p‖ ≤ C₀' := by
      have h1 := (apa_enorm_le_holder 2 α w hp).trans hform'
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hC₀'pos.le] at h1
      exact h1
    have hlow : ∀ v : E7, C₀'⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (w p) v‖ ^ 2 := fun v =>
      le_trans (by gcongr; exact le_max_left _ _) ((A.metric_equiv x p hp v).1)
    exact Existence.AtlasPartsAux5.apa5_adm_of_lower (hpos p hp) hC₀'pos hn hlow
  set b : E7 → Alt 3 := fun _ => w 0 with hb
  have h0s : (0 : E7) ∈ s := Metric.mem_ball_self hc₀
  have hbadm : ∀ p ∈ s, b p ∈ Existence.AtlasPartsAux5.apa5Adm Cadm := fun p _ => hadm 0 h0s
  have hwcd2 : ContDiffOn ℝ 2 w s := (hwcd.of_le (by simp)).contDiffOn
  have hbcd2 : ContDiffOn ℝ 2 b s := contDiffOn_const
  have hder : ∀ y ∈ s, ‖iteratedFDeriv ℝ 1 w y‖ₑ ≤ ENNReal.ofReal C₀' ∧
      ‖iteratedFDeriv ℝ 2 w y‖ₑ ≤ ENNReal.ofReal C₀' := fun y hy =>
    ⟨(Existence.AtlasPartsAux4.apa4_it_le 2 α w (j := 1) (by norm_num) hy).trans hform',
     (Existence.AtlasPartsAux4.apa4_it_le 2 α w (j := 2) (by norm_num) hy).trans hform'⟩
  have hderb : ∀ y ∈ s, ‖iteratedFDeriv ℝ 1 b y‖ₑ ≤ ENNReal.ofReal C₀' ∧
      ‖iteratedFDeriv ℝ 2 b y‖ₑ ≤ ENNReal.ofReal C₀' := by
    intro y hy
    have h1 : iteratedFDeriv ℝ 1 b y = 0 := by
      rw [hb]; rw [iteratedFDeriv_const_of_ne one_ne_zero]; rfl
    have h2 : iteratedFDeriv ℝ 2 b y = 0 := by
      rw [hb]; rw [iteratedFDeriv_const_of_ne two_ne_zero]; rfl
    rw [h1, h2]
    exact ⟨by rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]; exact zero_le,
      by rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]; exact zero_le⟩
  have hθ' := hθ hs1 hwcd2 hbcd2 hadm hbadm hder hderb
  -- the three sup bounds
  have hw0 : ‖w 0‖ₑ ≤ ENNReal.ofReal C₀' := (apa_enorm_le_holder 2 α w h0s).trans hform'
  have hwb0 : holderENormOn 2 0 s b ≤ ENNReal.ofReal C₀' := (bte_holder_const s (w 0)).trans hw0
  have hw20 : holderENormOn 2 0 s w ≤ 3 * ENNReal.ofReal C₀' :=
    (bte_h20_le α s w).trans (by gcongr)
  have hbneg : holderENormOn 2 0 s (fun p => -(b p)) = holderENormOn 2 0 s b :=
    Existence.AtlasPartsAux7.apa7_holder_neg 2 0 s b
  have hsubeq : (fun p => w p - b p) = fun p => w p + (-(b p)) := by
    funext p; exact sub_eq_add_neg _ _
  have hb2 : holderENormOn 2 0 s (fun p => w p - b p) ≤ ENNReal.ofReal (3 * C₀' + C₀') := by
    rw [hsubeq]
    refine (ShellBoundsAux.sba_holder_add 0 hs1 hwcd2 hbcd2.neg).trans ?_
    rw [hbneg, ENNReal.ofReal_add (by positivity) hC₀'pos.le, ENNReal.ofReal_mul (by norm_num)]
    have h3 : ENNReal.ofReal 3 = 3 := by simp
    rw [h3]
    exact add_le_add hw20 hwb0
  have hΘ0 : holderENormOn 2 0 s (fun p => Theta (w p) - Theta (b p)) ≤
      ENNReal.ofReal (Cθ * (3 * C₀' + C₀')) := by
    refine hθ'.trans ?_
    rw [ENNReal.ofReal_mul hCθ.le]
    gcongr
  have hΘcd : ContDiffOn ℝ 2 (fun p => Theta (w p)) s :=
    (contDiffOn_Theta.of_le (by simp)).comp hwcd2 (fun p hp => hpos p hp)
  have hΘb : holderENormOn 2 0 s (fun _ : E7 => Theta (w 0)) ≤ ENNReal.ofReal (max M 0) := by
    refine (bte_holder_const s _).trans ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hM _ (hadm 0 h0s)).trans (le_max_left _ _))
  have hΘ2 : holderENormOn 2 0 s (fun p => Theta (w p)) ≤
      ENNReal.ofReal (Cθ * (3 * C₀' + C₀') + max M 0) := by
    have h := ShellBoundsAux.sba_holder_triangle (k := 2) 0 hs1 hΘcd (contDiffOn_const (c := Theta (w 0)))
      (f₂ := fun p => Theta (w p) - Theta (b p)) (fun p _ => rfl)
    refine h.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (le_max_right _ _)]
    exact add_le_add hΘ0 hΘb
  have hΘ1 : holderENormOn 1 α s (fun p => Theta (w p)) ≤
      ENNReal.ofReal (2 * (Cθ * (3 * C₀' + C₀') + max M 0)) := by
    refine (Existence.AtlasPartsAux.apa_c2_c1 hα hc₁ hΘcd).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num)]
    have h2 : ENNReal.ofReal 2 = 2 := by simp
    rw [h2]
    gcongr
  have hd1 : holderENormOn 1 α s (fun p => extDeriv w p) ≤ ENNReal.ofReal (4 * C₀') := by
    refine (bte_holder_d α s w hwcd).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num)]
    have h4 : ENNReal.ofReal 4 = 4 := by simp
    rw [h4]
    gcongr
  -- the reading identity
  have hread : ∀ p ∈ s, ρ⁻¹ ^ 4 • chartReading Φ D.T₁ p =
      ρ⁻¹ • extDeriv w p + (-D.τ₀) • Theta (w p) := by
    intro p hp
    have hT : D.T₁ = torsionOf D.τ₀ D.φ := rfl
    rw [hT, ShellBoundsAux.sba_torsion_reading Φ hΦ D.τ₀ D.φ D.smooth p]
    obtain ⟨B1, hB1⟩ := hinv p hp
    let B0 : E7 ≃L[ℝ] E7 := B1
    have hB0 : (B0 : E7 →L[ℝ] E7) = mfderiv 𝓘₇ 𝓘₇ Φ p := hB1
    have hre : chartReading Φ D.φ p = pullAlt (B0 : E7 →L[ℝ] E7) (D.φ (Φ p)) := by
      unfold chartReading pullAlt
      rw [← hB0]; rfl
    have hwp : w p = ρ⁻¹ ^ 3 • pullAlt (B0 : E7 →L[ℝ] E7) (D.φ (Φ p)) := by
      show ρ⁻¹ ^ 3 • chartReading Φ D.φ p = _
      rw [hre]
    have hΘw : Theta (w p) = ρ⁻¹ ^ 4 • pullAlt (B0 : E7 →L[ℝ] E7) (Theta (D.φ (Φ p))) := by
      rw [hwp, Existence.AtlasPartsAux7.apa7_Theta_smul_cube
        (csAux_isPositive_pullAlt (D.positive _) B0) (inv_pos.2 hρpos),
        Theta_pullAlt (D.positive _) B0]
    have hext : extDeriv w p = ρ⁻¹ ^ 3 • extDeriv (chartReading Φ D.φ) p := by
      show extDeriv ((ρ⁻¹ ^ 3) • chartReading Φ D.φ) p = _
      exact extDeriv_smul _ _
    have hX : pullAlt (mfderiv 𝓘₇ 𝓘₇ Φ p) (Theta (atPoint D.φ (Φ p))) =
        pullAlt (B0 : E7 →L[ℝ] E7) (Theta (D.φ (Φ p))) := by rw [hB0]; rfl
    rw [hext, hΘw, hX]
    module
  have hcd1a : ContDiffOn ℝ 1 (fun p => ρ⁻¹ • extDeriv w p) s :=
    ((ShellBoundsAux.sba_extDeriv_cd hwcd).const_smul ρ⁻¹).contDiffOn.of_le (by simp)
  have hcd1b : ContDiffOn ℝ 1 (fun p => (-D.τ₀) • Theta (w p)) s :=
    (hΘcd.of_le (by simp)).const_smul (-D.τ₀)
  have hρinv : ρ⁻¹ ≤ D.gs⁻¹ := inv_anti₀ D.gs_pos hρgs
  have hT1 : torsionChart D A x = holderENormOn 1 α s (fun p => ρ⁻¹ • extDeriv w p + (-D.τ₀) • Theta (w p)) := by
    unfold torsionChart
    exact apa_holder_congr 1 α hs1 hread
  rw [hT1]
  refine (ShellBoundsAux.sba_holder_add α hs1 hcd1a hcd1b).trans ?_
  have t1 : holderENormOn 1 α s (fun p => ρ⁻¹ • extDeriv w p) ≤ ENNReal.ofReal (D.gs⁻¹ * (4 * C₀')) := by
    refine (apa_holder_smul 1 α s (fun p => extDeriv w p) (c := ρ⁻¹) (inv_pos.2 hρpos)).trans ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.2 D.gs_pos.le)]
    gcongr
  have t2 : holderENormOn 1 α s (fun p => (-D.τ₀) • Theta (w p)) ≤
      ENNReal.ofReal (|D.τ₀| * (2 * (Cθ * (3 * C₀' + C₀') + max M 0))) := by
    refine (Existence.AtlasPartsAux7.apa7_holder_smul_abs 1 α s (fun p => Theta (w p)) (-D.τ₀)).trans ?_
    rw [abs_neg, ENNReal.ofReal_mul (abs_nonneg _)]
    gcongr
  have hnn1 : 0 ≤ D.gs⁻¹ * (4 * C₀') := mul_nonneg (inv_nonneg.2 D.gs_pos.le) (by linarith)
  have hnn2 : 0 ≤ |D.τ₀| * (2 * (Cθ * (3 * C₀' + C₀') + max M 0)) :=
    mul_nonneg (abs_nonneg _) (by
      have h1 := le_max_right M 0
      have h2 : 0 ≤ Cθ * (3 * C₀' + C₀') := mul_nonneg hCθ.le (by linarith)
      linarith)
  rw [ENNReal.ofReal_add hnn1 hnn2]
  exact add_le_add t1 t2

variable {Is : ℕ → ConstructionInput}

/-- **`bt_early`** (crude bound for one member): statement of `BulkTorsion.bt_early`, proved from `bte_gen`. -/
theorem bt_early_proof (hI : FamilyScales Is) (Sf : SolFamily Is) (G : HGeometry (Sf.datum hI) α₀) (k : ℕ) :
    ∃ C : ℝ, ∀ x : (Sf.datum hI k).M, torsionChart (Sf.datum hI k) (G.atlas k) x ≤ ENNReal.ofReal C :=
  bte_gen (Sf.datum hI k) (G.atlas k) G.c₀_pos G.c₀_lt_one.le (by unfold α₀; norm_num)

end BulkTorsionEarly
end Approx
end EinsteinSmallDiameter
