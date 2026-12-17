import EinsteinSmallDiameter.Existence.SpacesWeighted
import EinsteinSmallDiameter.Existence.AtlasSmoothFinite

/-!
# Compactness argument for `fam_smoothFinite` (`Approx/Verify.lean`)

If every chart of a scale atlas is `v ↦ Ψ_l (q, v)` for finitely many jointly smooth maps `Ψ_l : Q × ℝ⁷ → M`
and parameters `q` in a compact set `K`, then every smooth form has finite weighted norms
(`famSF_of_param`), provided the Hölder exponent satisfies `α ≤ 1` (for `α > 1` the Hölder seminorm of a
non-constant `C¹` function on a ball is infinite).

Stages: `famSF_holder_le` (mean value ⇒ Hölder on a ball), `famSF_holderENormOn_le` (bound of
`holderENormOn j α` by derivatives of order `≤ 2`), `famSF_contDiff_joint` + `famSF_reading_eq` (the chart
readings are the `p`-slices of one smooth function of `(q, p)`), `famSF_iteratedFDeriv_le` (slices have
smaller derivatives), `famSF_weight_bounds` (`ρ ∈ [g_s, L_b]`), `famSF_of_param` (assembly).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Set Filter

namespace EinsteinSmallDiameter
namespace Approx
open Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)


variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `d ≤ M d^α` for `0 ≤ d ≤ 2r`, `α ≤ 1`, `M = max 1 (2r)`. -/
theorem famSF_le_mul_rpow {α : ℝ≥0} (hα : α ≤ 1) {d r : ℝ} (h0 : 0 ≤ d) (h2 : d ≤ 2 * r) :
    d ≤ max 1 (2 * r) * d ^ (α : ℝ) := by
  have hα' : (α : ℝ) ≤ 1 := by exact_mod_cast hα
  rcases h0.eq_or_lt with rfl | hd
  · simpa using Real.rpow_nonneg le_rfl (α : ℝ)
  by_cases h1 : d ≤ 1
  · have : d ^ (1 : ℝ) ≤ d ^ (α : ℝ) := Real.rpow_le_rpow_of_exponent_ge hd h1 hα'
    rw [Real.rpow_one] at this
    calc d ≤ d ^ (α : ℝ) := this
      _ = 1 * d ^ (α : ℝ) := (one_mul _).symm
      _ ≤ max 1 (2 * r) * d ^ (α : ℝ) := by gcongr; exact le_max_left _ _
  · rw [not_le] at h1
    have h3 : 1 ≤ d ^ (α : ℝ) := Real.one_le_rpow h1.le (by positivity)
    calc d ≤ max 1 (2 * r) := h2.trans (le_max_right _ _)
      _ = max 1 (2 * r) * 1 := (mul_one _).symm
      _ ≤ max 1 (2 * r) * d ^ (α : ℝ) := by gcongr

/-- **Mean value ⇒ Hölder on a ball** (any radius). -/
theorem famSF_holder_le {α : ℝ≥0} (hα : α ≤ 1) {r m : ℝ} {f : E7 → F}
    (hf : DifferentiableOn ℝ f (ball 0 r)) (hm : ∀ x ∈ ball (0 : E7) r, ‖fderiv ℝ f x‖ ≤ m) :
    eHolderNorm α ((ball (0 : E7) r).domRestrict f) ≤ ENNReal.ofReal (max 1 (2 * r) * m) := by
  have hdiff : ∀ x ∈ ball (0 : E7) r, DifferentiableAt ℝ f x := fun x hx =>
    (hf x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  refine holder_domRestrict_le fun x hx y hy => ?_
  have hmv := (convex_ball (0 : E7) r).norm_image_sub_le_of_norm_fderiv_le hdiff hm hy hx
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm x hx)
  have hd0 : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hd2 : ‖x - y‖ ≤ 2 * r := by
    have := dist_triangle_right x y 0
    rw [dist_eq_norm] at this
    have h1 := mem_ball_zero_iff.1 hx; have h2 := mem_ball_zero_iff.1 hy
    simp only [dist_zero_right] at this
    linarith
  have key : ‖f x - f y‖ ≤ max 1 (2 * r) * m * ‖x - y‖ ^ (α : ℝ) := by
    calc ‖f x - f y‖ ≤ m * ‖x - y‖ := hmv
      _ ≤ m * (max 1 (2 * r) * ‖x - y‖ ^ (α : ℝ)) := by gcongr; exact famSF_le_mul_rpow hα hd0 hd2
      _ = _ := by ring
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  rw [ENNReal.ofReal_rpow_of_nonneg hd0 (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal key

/-- Bound of `holderENormOn j α` (`j ≤ 1`) from bounds on the derivatives of order `≤ 2`. -/
theorem famSF_holderENormOn_le {α : ℝ≥0} (hα : α ≤ 1) {r B : ℝ} (hB0' : 0 ≤ B) {j : ℕ} (hj : j ≤ 1) {f : E7 → F}
    (hf : ContDiff ℝ 2 f)
    (hB : ∀ i ≤ 2, ∀ x ∈ ball (0 : E7) r, ‖iteratedFDeriv ℝ i f x‖ ≤ B) :
    holderENormOn j α (ball 0 r) f ≤ ENNReal.ofReal (2 * B + max 1 (2 * r) * B) := by
  unfold holderENormOn
  have h1 : (∑ i ∈ Finset.range (j + 1), ⨆ x ∈ ball (0 : E7) r, ‖iteratedFDeriv ℝ i f x‖ₑ) ≤
      ENNReal.ofReal (2 * B) := by
    calc _ ≤ ∑ i ∈ Finset.range (j + 1), ENNReal.ofReal B := by
          refine Finset.sum_le_sum fun i hi => iSup₂_le fun x hx => ?_
          have hi' : i ≤ 2 := by have := Finset.mem_range.1 hi; omega
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB i hi' x hx)
      _ = ((j + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal B := by simp
      _ ≤ ((2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal B := by gcongr; omega
      _ = ENNReal.ofReal (2 * B) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; simp
  have hB0 : ∀ x ∈ ball (0 : E7) r, ‖fderiv ℝ (iteratedFDeriv ℝ j f) x‖ ≤ B := by
    intro x hx
    rw [norm_fderiv_iteratedFDeriv]
    exact hB (j + 1) (by omega) x hx
  have hdiff : DifferentiableOn ℝ (iteratedFDeriv ℝ j f) (ball 0 r) := by
    intro x hx
    exact ((hf.differentiable_iteratedFDeriv (m := j) (by exact_mod_cast (by omega : j < 2))) x).differentiableWithinAt
  have h2 := famSF_holder_le hα hdiff hB0
  calc _ ≤ ENNReal.ofReal (2 * B) + ENNReal.ofReal (max 1 (2 * r) * B) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * B + max 1 (2 * r) * B) := by
        rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (zero_le_one.trans (le_max_left _ _)) hB0')]



section Joint

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M] {k : ℕ}

/-- On a model space the coordinate expression of a form is the form. -/
theorem famSF_inChartAt_model {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (v : TauCeti.RoughForm 𝓘(ℝ, P) P ℝ k) (x z : P) :
    TauCeti.RoughForm.inChartAt v x z = v z := by
  ext w
  rw [TauCeti.RoughForm.inChartAt_apply]
  simp
  rfl

/-- The reading of `u` along `Ψ : Q × ℝ⁷ → M` as a function of `(q, p)`:
`(Ψ^*u)_{(q,p)}` restricted to the `ℝ⁷` directions. -/
noncomputable def famSF_H (Ψ : Q × E7 → M) (u : TauCeti.RoughForm 𝓘₇ M ℝ k) (z : Q × E7) :
    E7 [⋀^Fin k]→L[ℝ] ℝ :=
  (show (Q × E7) [⋀^Fin k]→L[ℝ] ℝ from TauCeti.mpullback 𝓘(ℝ, Q × E7) 𝓘₇ Ψ u z).compContinuousLinearMap
    (ContinuousLinearMap.inr ℝ Q E7)

/-- `famSF_H` is smooth in `(q, p)`. -/
theorem famSF_contDiff_joint (Ψ : Q × E7 → M) (hΨ : ContMDiff 𝓘(ℝ, Q × E7) 𝓘₇ ∞ Ψ)
    (u : TauCeti.RoughForm 𝓘₇ M ℝ k) (hu : TauCeti.IsSmoothForm 𝓘₇ ∞ u) :
    ContDiff ℝ 2 (famSF_H Ψ u) := by
  have hu2 : TauCeti.IsSmoothForm 𝓘₇ 2 u := hu.of_le (by simp)
  have hΨ3 : ContMDiff 𝓘(ℝ, Q × E7) 𝓘₇ (2 + 1) Ψ := hΨ.of_le (by simp)
  have hpull : TauCeti.IsSmoothForm 𝓘(ℝ, Q × E7) 2 (TauCeti.mpullback 𝓘(ℝ, Q × E7) 𝓘₇ Ψ u) :=
    hu2.mpullback hΨ3
  have hG : ContDiff ℝ 2 (fun z : Q × E7 =>
      (show (Q × E7) [⋀^Fin k]→L[ℝ] ℝ from TauCeti.mpullback 𝓘(ℝ, Q × E7) 𝓘₇ Ψ u z)) := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    have h := hpull.contDiffWithinAt_inChartAt_self z
    have : TauCeti.RoughForm.inChartAt (I := 𝓘(ℝ, Q × E7)) (M := Q × E7) (F := ℝ) (k := k)
        (TauCeti.mpullback 𝓘(ℝ, Q × E7) 𝓘₇ Ψ u) z = TauCeti.mpullback 𝓘(ℝ, Q × E7) 𝓘₇ Ψ u := by
      funext w; exact famSF_inChartAt_model _ z w
    rw [this] at h
    simp at h
    exact contDiffWithinAt_univ.1 h
  exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM
    (ContinuousLinearMap.inr ℝ Q E7) : (Q × E7) [⋀^Fin k]→L[ℝ] ℝ →L[ℝ] E7 [⋀^Fin k]→L[ℝ] ℝ).contDiff).comp hG

/-- The chart reading of `u` by `v ↦ Ψ (q, v)` is `famSF_H Ψ u (q, ·)`. -/
theorem famSF_reading_eq (Ψ : Q × E7 → M) (hΨ : ContMDiff 𝓘(ℝ, Q × E7) 𝓘₇ ∞ Ψ)
    (u : TauCeti.RoughForm 𝓘₇ M ℝ k) (q : Q) :
    chartReading (fun v => Ψ (q, v)) u = fun p => famSF_H Ψ u (q, p) := by
  funext p
  ext w
  have hι : HasFDerivAt (fun v : E7 => ((q, v) : Q × E7)) (ContinuousLinearMap.inr ℝ Q E7) p := by
    have := (hasFDerivAt_const (𝕜 := ℝ) q p).prodMk (hasFDerivAt_id p)
    refine HasFDerivAt.congr_fderiv this ?_
    ext v <;> simp
  have hΨd : MDifferentiableAt 𝓘(ℝ, Q × E7) 𝓘₇ Ψ (q, p) :=
    (hΨ (q, p)).mdifferentiableAt (by simp)
  have hιd : MDifferentiableAt 𝓘₇ 𝓘(ℝ, Q × E7) (fun v : E7 => ((q, v) : Q × E7)) p :=
    hι.differentiableAt.mdifferentiableAt
  have hchain : mfderiv 𝓘₇ 𝓘₇ (fun v => Ψ (q, v)) p =
      (mfderiv 𝓘(ℝ, Q × E7) 𝓘₇ Ψ (q, p)).comp (ContinuousLinearMap.inr ℝ Q E7) := by
    have := mfderiv_comp (I := 𝓘₇) (I' := 𝓘(ℝ, Q × E7)) (I'' := 𝓘₇) p hΨd hιd
    rw [show (fun v => Ψ (q, v)) = Ψ ∘ (fun v : E7 => ((q, v) : Q × E7)) from rfl, this]
    congr 1
    rw [mfderiv_eq_fderiv, hι.fderiv]
    ext v; rfl
  show u (Ψ (q, p)) (fun i => mfderiv 𝓘₇ 𝓘₇ (fun v => Ψ (q, v)) p (w i)) =
    (TauCeti.mpullback 𝓘(ℝ, Q × E7) 𝓘₇ Ψ u (q, p)) (fun i => ContinuousLinearMap.inr ℝ Q E7 (w i))
  erw [TauCeti.mpullback_apply]
  rw [hchain]
  rfl

/-- Derivatives in `p` at fixed `q` are bounded by the joint derivatives. -/
theorem famSF_iteratedFDeriv_le {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H : Q × E7 → G} (hH : ContDiff ℝ 2 H) (q : Q) {i : ℕ} (hi : i ≤ 2) (p : E7) :
    ‖iteratedFDeriv ℝ i (fun p => H (q, p)) p‖ ≤ ‖iteratedFDeriv ℝ i H (q, p)‖ := by
  have e : (fun p => H (q, p)) = (fun w => H (((q, 0) : Q × E7) + w)) ∘ (ContinuousLinearMap.inr ℝ Q E7) := by
    funext p; simp
  have hf : ContDiff ℝ 2 (fun w => H (((q, 0) : Q × E7) + w)) :=
    hH.comp (contDiff_const.add contDiff_id)
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hf p (by exact_mod_cast hi),
    iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hn : ∏ _j : Fin i, ‖ContinuousLinearMap.inr ℝ Q E7‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) (fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ Q E7)
  calc _ ≤ ‖iteratedFDeriv ℝ i H (((q, 0) : Q × E7) + ContinuousLinearMap.inr ℝ Q E7 p)‖ * 1 := by gcongr
    _ = _ := by simp

end Joint

section Assembly

variable {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0}

/-- `g_s ≤ ρ ≤ L_b`. -/
theorem famSF_rho_mem (D : G2Datum) (x : D.M) : D.gs ≤ D.ρ x ∧ D.ρ x ≤ D.Lb := by
  unfold G2Datum.ρ
  exact ⟨le_min (le_max_right _ _) (D.gs_lt.le.trans D.LT_lt.le), min_le_right _ _⟩

/-- The weights `w_δ⁻¹ ρ^m` and `ρ^{-k}` are bounded (continuous positive functions of `ρ ∈ [g_s, L_b]`). -/
theorem famSF_weight_bounds (D : G2Datum) (k : ℕ) (δ m : ℝ) :
    ∃ C₁ C₂ : ℝ, ∀ x : D.M, (D.w δ x)⁻¹ * D.ρ x ^ m ≤ C₁ ∧ (D.ρ x)⁻¹ ^ k ≤ C₂ := by
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  have hpos : ∀ t ∈ Set.Icc D.gs D.Lb, 0 < t := fun t ht => D.gs_pos.trans_le ht.1
  have h1 : ContinuousOn (fun t : ℝ => ((t / D.Lb) ^ δ)⁻¹ * t ^ m) (Set.Icc D.gs D.Lb) := by
    refine ContinuousOn.mul (ContinuousOn.inv₀ ?_ ?_) ?_
    · exact ContinuousOn.rpow_const (continuousOn_id.div_const _)
        (fun t ht => Or.inl (div_pos (hpos t ht) hLb).ne')
    · exact fun t ht => (Real.rpow_pos_of_pos (div_pos (hpos t ht) hLb) _).ne'
    · exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (hpos t ht).ne')
  have h2 : ContinuousOn (fun t : ℝ => t⁻¹ ^ k) (Set.Icc D.gs D.Lb) :=
    (ContinuousOn.inv₀ continuousOn_id (fun t ht => (hpos t ht).ne')).pow k
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn h1
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn h2
  refine ⟨C₁, C₂, fun x => ⟨?_, ?_⟩⟩
  · exact (le_abs_self _).trans (hC₁ _ (famSF_rho_mem D x))
  · exact (le_abs_self _).trans (hC₂ _ (famSF_rho_mem D x))

variable [IsManifold 𝓘₇ ∞ D.M]

/-- **Compactness argument.** If every chart of the atlas is `v ↦ Ψ_l (q, v)` for finitely many jointly smooth
`Ψ_l` and parameters `q` in a compact set, and `α ≤ 1`, smooth forms have finite weighted norms. -/
theorem famSF_of_param {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (A : ScaleAtlas D c₀ C₀ α)
    (hα : α ≤ 1) {n : ℕ} (Ψ : Fin n → Q × E7 → D.M) (K : Set Q) (hK : IsCompact K)
    (hΨ : ∀ l, ContMDiff 𝓘(ℝ, Q × E7) 𝓘₇ ∞ (Ψ l))
    (hA : ∀ x, ∃ l, ∃ q ∈ K, A.chart x = fun v => Ψ l (q, v)) : A.SmoothFinite := by
  intro k j hj δ m u hu
  obtain ⟨C₁, C₂, hC⟩ := famSF_weight_bounds D k δ m
  have hH : ∀ l, ContDiff ℝ 2 (famSF_H (Ψ l) u) := fun l => famSF_contDiff_joint (Ψ l) (hΨ l) u hu
  have hS : IsCompact (K ×ˢ closedBall (0 : E7) c₀) := hK.prod (isCompact_closedBall 0 c₀)
  have hBl : ∀ l, ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ 2, ∀ z ∈ K ×ˢ closedBall (0 : E7) c₀,
      ‖iteratedFDeriv ℝ i (famSF_H (Ψ l) u) z‖ ≤ B := by
    intro l
    have hb : ∀ i : ℕ, i ≤ 2 → ∃ b : ℝ, ∀ z ∈ K ×ˢ closedBall (0 : E7) c₀,
        ‖iteratedFDeriv ℝ i (famSF_H (Ψ l) u) z‖ ≤ b := by
      intro i hi
      have hc : Continuous (fun z => ‖iteratedFDeriv ℝ i (famSF_H (Ψ l) u) z‖) :=
        ((hH l).continuous_iteratedFDeriv (by exact_mod_cast hi)).norm
      obtain ⟨b, hb⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
      exact ⟨b, fun z hz => (le_abs_self _).trans (by simpa using hb z hz)⟩
    obtain ⟨b0, h0⟩ := hb 0 (by norm_num)
    obtain ⟨b1, h1⟩ := hb 1 (by norm_num)
    obtain ⟨b2, h2⟩ := hb 2 le_rfl
    refine ⟨|b0| + |b1| + |b2|, by positivity, fun i hi z hz => ?_⟩
    interval_cases i
    · exact (h0 z hz).trans (by linarith [le_abs_self b0, abs_nonneg b1, abs_nonneg b2])
    · exact (h1 z hz).trans (by linarith [le_abs_self b1, abs_nonneg b0, abs_nonneg b2])
    · exact (h2 z hz).trans (by linarith [le_abs_self b2, abs_nonneg b1, abs_nonneg b0])
  choose B hB0 hB using hBl
  set Bt : ℝ := ∑ l, B l with hBt
  have hBt0 : 0 ≤ Bt := Finset.sum_nonneg fun l _ => hB0 l
  have hBle : ∀ l, B l ≤ Bt := fun l => Finset.single_le_sum (fun l _ => hB0 l) (Finset.mem_univ l)
  have hbound : ∀ x, ScaleAtlas.weight D δ m x * holderENormOn j α (ball 0 c₀) (A.scaledReading u x) ≤
      ENNReal.ofReal C₁ * (ENNReal.ofReal C₂ * ENNReal.ofReal (2 * Bt + max 1 (2 * c₀) * Bt)) := by
    intro x
    obtain ⟨l, q, hq, hx⟩ := hA x
    have hf : chartReading (A.chart x) u = fun p => famSF_H (Ψ l) u (q, p) := by
      rw [hx]; exact famSF_reading_eq (Ψ l) (hΨ l) u q
    have hfd : ContDiff ℝ 2 (chartReading (A.chart x) u) := by
      rw [hf]; exact (hH l).comp (contDiff_const.prodMk contDiff_id)
    have hρ := (famSF_rho_mem D x).1
    have hρpos : 0 < D.ρ x := D.gs_pos.trans_le hρ
    have hsc : A.scaledReading u x = (D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u := rfl
    rw [hsc, holderENormOn_smul_of j α _ _ _ (fun i hi p _ =>
      iteratedFDeriv_const_smul_apply ((hfd.of_le (by exact_mod_cast (hi.trans (by omega : j ≤ 2)))).contDiffAt))]
    have hh : holderENormOn j α (ball 0 c₀) (chartReading (A.chart x) u) ≤
        ENNReal.ofReal (2 * Bt + max 1 (2 * c₀) * Bt) := by
      refine famSF_holderENormOn_le hα hBt0 hj hfd (fun i hi p hp => ?_)
      rw [hf]
      refine (famSF_iteratedFDeriv_le (hH l) q hi p).trans ((hB l i hi (q, p) ?_).trans (hBle l))
      exact ⟨hq, ball_subset_closedBall hp⟩
    have hw : ScaleAtlas.weight D δ m x ≤ ENNReal.ofReal C₁ := ENNReal.ofReal_le_ofReal (hC x).1
    have hc : ‖(D.ρ x)⁻¹ ^ k‖ₑ ≤ ENNReal.ofReal C₂ := by
      rw [Real.eNorm_eq_ofReal (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hC x).2
    gcongr
  refine ne_top_of_le_ne_top ?_ (iSup_le hbound)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

end Assembly

end Approx
end EinsteinSmallDiameter
