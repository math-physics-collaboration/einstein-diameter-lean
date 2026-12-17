import EinsteinSmallDiameter.AHL2.GeomLeaves

/-!
# Lemmas CU1 (`CutoffLeaves.cutoff_smooth`) and CU4 (`CutoffLeaves.cutoff_grad`)

`χ_R = ψ(r/R)` with `ψ(s) = smoothTransition (2 − s)`, i.e. `χ_R = h_R ∘ r` with `h_R(s) = smoothTransition (2 − s/R)`.

* CU1: near a point with `r < R` the cut-off is `1`; near a point with `r > π` it is `h_R ∘ r` with `r` smooth
  there (lemma GE4, `GeomLeaves.r_smooth`). For `R ≥ 4 > π` the two open sets cover `Y`.
* CU4: off the annulus `{R ≤ r ≤ 2R}` the function `χ_R²` is locally constant (`1` or `0`), so its gradient
  vanishes; on the annulus `r ≥ 4 > π`, the chain rule gives `d(χ_R²) = 2 χ_R ψ'(…) (−1/R) dr`, and
  `|smoothTransition'| ≤ M` (`deriv_smoothTransition_bound`), `|dr| ≤ C_r` (lemma GE8,
  `GeomLeaves.norm_mfderiv_r_le`), so `|grad χ_R²| = |d(χ_R²)| ≤ (2 M C_r / R) χ_R`.
-/

open scoped ContDiff Manifold Topology
open Bundle

namespace EinsteinSmallDiameter.AHL2.CutoffCU14Aux1

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The profile `h_R(s) = smoothTransition (2 − s/R)`, so that `cutoff G R = h_R ∘ r`. -/
noncomputable def prof (R : ℝ) (s : ℝ) : ℝ := Real.smoothTransition (2 - s / R)

theorem prof_contDiff (R : ℝ) : ContDiff ℝ ∞ (prof R) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_id.div_const R))

/-- **`smoothTransition` has a bounded derivative**: `|smoothTransition'(s)| ≤ M` for all `s`. The derivative
is continuous, bounded on `[0, 1]` by compactness, and `0` outside `[0, 1]` (the function is constant on
`(−∞, 0)` and on `(1, ∞)`). -/
theorem deriv_smoothTransition_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s ↦ ?_⟩
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hC s hs).trans (le_max_left _ _)
  · rcases not_and_or.1 hs with h | h
    · push_neg at h
      have he : Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ 0 := by
        filter_upwards [gt_mem_nhds h] with x hx
        exact Real.smoothTransition.zero_of_nonpos hx.le
      rw [he.deriv_eq, deriv_const]; simp
    · push_neg at h
      have he : Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ 1 := by
        filter_upwards [lt_mem_nhds h] with x hx
        exact Real.smoothTransition.one_of_one_le hx.le
      rw [he.deriv_eq, deriv_const]; simp

/-- **CU1.** For `R ≥ 4` the cut-off `χ_R` is smooth, given lemma GE4 (`r` smooth at principal points). -/
theorem cutoff_smooth' (G : AtiyahHitchinGeometry)
    (hr : ∀ y : G.Y, Real.pi < G.r y → ContMDiffAt 𝓘₄ 𝓘(ℝ, ℝ) ∞ G.r y)
    {R : ℝ} (hR : 4 ≤ R) : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ (cutoff G R) := by
  have hRpos : 0 < R := by linarith
  intro y
  by_cases hy : G.r y < R
  · -- `χ_R = 1` near `y`
    refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(G.r_continuous.continuousAt (x := y)).eventually (gt_mem_nhds hy)] with x hx
    apply Real.smoothTransition.one_of_one_le
    have : G.r x / R < 1 := (div_lt_one hRpos).2 hx
    linarith
  · push_neg at hy
    have hpi : Real.pi < G.r y := by linarith [Real.pi_lt_four]
    exact (prof_contDiff R).contMDiff.contMDiffAt.comp y (hr y hpi)

/-- Off the annulus `{R ≤ r ≤ 2R}` the gradient of `χ_R²` vanishes (`χ_R²` is locally `1` or `0`). -/
theorem mgradient_eq_zero_off (G : AtiyahHitchinGeometry) {R : ℝ} (hR : 4 ≤ R) (y : G.Y)
    (hy : ¬ (R ≤ G.r y ∧ G.r y ≤ 2 * R)) :
    TauCeti.Manifold.mgradient 𝓘₄ (fun x ↦ cutoff G R x ^ 2) y = 0 := by
  have hRpos : 0 < R := by linarith
  have key : ∃ c : ℝ, (fun x ↦ cutoff G R x ^ 2) =ᶠ[𝓝 y] fun _ ↦ c := by
    rcases not_and_or.1 hy with h | h
    · push_neg at h
      refine ⟨1, ?_⟩
      filter_upwards [(G.r_continuous.continuousAt (x := y)).eventually (gt_mem_nhds h)] with x hx
      have : G.r x / R < 1 := (div_lt_one hRpos).2 hx
      simp only [cutoff]
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_pow]
    · push_neg at h
      refine ⟨0, ?_⟩
      filter_upwards [(G.r_continuous.continuousAt (x := y)).eventually (lt_mem_nhds h)] with x hx
      have : 2 < G.r x / R := (lt_div_iff₀ hRpos).2 (by linarith)
      simp only [cutoff]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      norm_num
  obtain ⟨c, hc⟩ := key
  rw [TauCeti.Manifold.mgradient_eq_zero_iff]
  ext v
  show mfderiv 𝓘₄ 𝓘(ℝ, ℝ) (fun x ↦ cutoff G R x ^ 2) y v = 0
  rw [hc.mfderiv_eq, mfderiv_const]
  rfl

/-- **CU4**, given GE4 (`r` differentiable at principal points) and GE8 (`|dr| ≤ C_r` on `{r ≥ 4}`). -/
theorem cutoff_grad' (G : AtiyahHitchinGeometry)
    (hr : ∀ y : G.Y, Real.pi < G.r y → ContMDiffAt 𝓘₄ 𝓘(ℝ, ℝ) ∞ G.r y)
    (hdr : ∃ C : ℝ, ∀ y : G.Y, 4 ≤ G.r y → ∀ v : TangentSpace 𝓘₄ y,
      |(show ℝ from mfderiv 𝓘₄ 𝓘(ℝ, ℝ) G.r y v)| ≤ C * ‖v‖) :
    ∃ C : ℝ, ∀ R : ℝ, 4 ≤ R → ∀ y : G.Y,
      ‖TauCeti.Manifold.mgradient 𝓘₄ (fun x ↦ cutoff G R x ^ 2) y‖ ≤ C / R * cutoff G R y ∧
      (TauCeti.Manifold.mgradient 𝓘₄ (fun x ↦ cutoff G R x ^ 2) y ≠ 0 →
        R ≤ G.r y ∧ G.r y ≤ 2 * R) := by
  obtain ⟨Cr, hCr⟩ := hdr
  obtain ⟨M, hM0, hM⟩ := deriv_smoothTransition_bound
  set C' := max Cr 0
  refine ⟨2 * M * C', fun R hR y ↦ ?_⟩
  have hRpos : 0 < R := by linarith
  have hχ0 : 0 ≤ cutoff G R y := Real.smoothTransition.nonneg _
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hrhs0 : 0 ≤ 2 * M * C' / R * cutoff G R y := by positivity
  refine ⟨?_, fun hne ↦ by_contra fun h ↦ hne (mgradient_eq_zero_off G hR y h)⟩
  by_cases hann : R ≤ G.r y ∧ G.r y ≤ 2 * R
  swap
  · rw [mgradient_eq_zero_off G hR y hann, norm_zero]; exact hrhs0
  have hr4 : 4 ≤ G.r y := hR.trans hann.1
  have hpi : Real.pi < G.r y := by linarith [Real.pi_lt_four]
  -- the chain rule for `χ_R² = h ∘ r`, `h(s) = smoothTransition (2 − s/R) ^ 2`
  set u : ℝ := 2 - G.r y / R with hu
  set D : ℝ := deriv Real.smoothTransition u
  have hST : HasDerivAt Real.smoothTransition D u :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) u).hasDerivAt
  have hin : HasDerivAt (fun s : ℝ ↦ 2 - s / R) (-(1 / R)) (G.r y) := by
    simpa using ((hasDerivAt_id (G.r y)).div_const R).const_sub 2
  have hh : HasDerivAt (fun s : ℝ ↦ Real.smoothTransition (2 - s / R) ^ 2)
      (2 * Real.smoothTransition u * (D * (-(1 / R)))) (G.r y) := by
    have h2 := (hST.comp (G.r y) hin).fun_pow 2
    convert h2 using 1
    simp only [Function.comp_apply]
    norm_num
    exact Or.inl rfl
  have hdh : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ Real.smoothTransition (2 - s / R) ^ 2) (G.r y) :=
    hh.differentiableAt.mdifferentiableAt
  have hdrr : MDifferentiableAt 𝓘₄ 𝓘(ℝ, ℝ) G.r y := (hr y hpi).mdifferentiableAt (by simp)
  set h' : ℝ := 2 * Real.smoothTransition u * (D * (-(1 / R))) with hh'
  have hval : ∀ v : TangentSpace 𝓘₄ y,
      mfderiv 𝓘₄ 𝓘(ℝ, ℝ) (fun x ↦ cutoff G R x ^ 2) y v =
        (show ℝ from mfderiv 𝓘₄ 𝓘(ℝ, ℝ) G.r y v) * h' := by
    intro v
    refine (mfderiv_comp_apply y hdh hdrr v).trans ?_
    rw [hh.hasFDerivAt.hasMFDerivAt.mfderiv]
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul]
    rfl
  -- `|h'| ≤ 2 M χ_R / R`
  have hχu : cutoff G R y = Real.smoothTransition u := rfl
  have hh'b : |h'| ≤ 2 * M / R * cutoff G R y := by
    rw [hh', hχu, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (Real.smoothTransition.nonneg u), abs_of_pos (by positivity : 0 < 1 / R)]
    have := hM u
    have hst := Real.smoothTransition.nonneg u
    calc 2 * Real.smoothTransition u * (|D| * (1 / R))
        ≤ 2 * Real.smoothTransition u * (M * (1 / R)) := by gcongr
      _ = 2 * M / R * Real.smoothTransition u := by ring
  -- the gradient
  set g := TauCeti.Manifold.mgradient 𝓘₄ (fun x ↦ cutoff G R x ^ 2) y with hg
  have hsq : ‖g‖ ^ 2 = (show ℝ from mfderiv 𝓘₄ 𝓘(ℝ, ℝ) G.r y g) * h' := by
    rw [← real_inner_self_eq_norm_sq, hg, TauCeti.Manifold.inner_mgradient, ← hval]
    rfl
  have hdg : |(show ℝ from mfderiv 𝓘₄ 𝓘(ℝ, ℝ) G.r y g)| ≤ C' * ‖g‖ :=
    (hCr y hr4 g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hle : ‖g‖ * ‖g‖ ≤ (C' * (2 * M / R * cutoff G R y)) * ‖g‖ := by
    have h1 : ‖g‖ * ‖g‖ ≤ |(show ℝ from mfderiv 𝓘₄ 𝓘(ℝ, ℝ) G.r y g)| * |h'| := by
      rw [← abs_mul, ← hsq, ← pow_two]; exact le_abs_self _
    calc ‖g‖ * ‖g‖ ≤ |(show ℝ from mfderiv 𝓘₄ 𝓘(ℝ, ℝ) G.r y g)| * |h'| := h1
      _ ≤ (C' * ‖g‖) * (2 * M / R * cutoff G R y) := by gcongr
      _ = (C' * (2 * M / R * cutoff G R y)) * ‖g‖ := by ring
  have hfin : ‖g‖ ≤ C' * (2 * M / R * cutoff G R y) := by
    rcases (norm_nonneg g).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right hle hpos
  calc ‖g‖ ≤ C' * (2 * M / R * cutoff G R y) := hfin
    _ = 2 * M * C' / R * cutoff G R y := by ring

end EinsteinSmallDiameter.AHL2.CutoffCU14Aux1
