import EinsteinSmallDiameter.Existence.SolvInstBackOpPModel
import EinsteinSmallDiameter.Existence.PairChartNatural
import EinsteinSmallDiameter.Existence.SolvInstSymbDirac

/-!
# Backward operators, Dirac pair: the perturbed symbol `𝔻⁽ˢ⁾` (model level)

`symT w T s ξ x`: the symbol at covector `ξ` of `(𝔻⁽ˢ⁾, d*)` applied to `x = (V♭, u)`, where
`𝔻⁽ˢ⁾ = (1-s) R_Θ ∘ μ + s (R_Θ + τ₀⁻¹ B(T₁)) ∘ μ`, i.e. first component `R_w μ + s·B_w(T, μ)` with `T = τ₀⁻¹T₁`.
`symT_pullAlt`: naturality under `GL(7)` (so that smallness measured in the frame of `g_φ`, `formNorm`, reduces
the uniform statement to `φ₀`).
-/

open Metric Set
open scoped RealInnerProductSpace
namespace EinsteinSmallDiameter
namespace Existence

local notation "V8" => EuclideanSpace ℝ (Fin 8)

/-- The `T`-term: `μ ↦ (Z ↦ topRatio_w(ι_Z T ∧ μ))` as a `1`-form. -/
noncomputable def pcnT (w : Alt 3) (T μ : Alt 4) : Alt 1 := basisForm (pcnF w T μ)

theorem pcnT_pullAlt {w : Alt 3} (hw : IsPositive w) (S : E7 ≃L[ℝ] E7) (T μ : Alt 4) :
    pcnT (pullAlt (S : E7 →L[ℝ] E7) w) (pullAlt (S : E7 →L[ℝ] E7) T) (pullAlt (S : E7 →L[ℝ] E7) μ) =
      pullAlt (S : E7 →L[ℝ] E7) (pcnT w T μ) := by
  ext t
  have h1 := pcn_basisForm_apply (pcnF (pullAlt (S : E7 →L[ℝ] E7) w) (pullAlt (S : E7 →L[ℝ] E7) T)
    (pullAlt (S : E7 →L[ℝ] E7) μ)) (pcnF_add _ _ _) (pcnF_smul _ _ _) t
  have h2 := pcn_basisForm_apply (pcnF w T μ) (pcnF_add _ _ _) (pcnF_smul _ _ _)
    (fun i => S (t i))
  show basisForm _ t = basisForm (pcnF w T μ) (fun i => S (t i))
  rw [h1, h2, pcnF_pullAlt hw]

theorem pert_pullAlt_add {k : ℕ} (B : E7 →L[ℝ] E7) (a b : Alt k) :
    pullAlt B (a + b) = pullAlt B a + pullAlt B b := by
  ext v; rfl

theorem pert_pullAlt_smul {k : ℕ} (B : E7 →L[ℝ] E7) (c : ℝ) (a : Alt k) :
    pullAlt B (c • a) = c • pullAlt B a := by
  ext v; rfl

theorem pert_pullAlt_neg {k : ℕ} (B : E7 →L[ℝ] E7) (a : Alt k) :
    pullAlt B (-a) = -pullAlt B a := by
  ext v; rfl

/-- `pcE1` is natural under `GL(7)`. -/
theorem pert_E1_pull {w : Alt 3} (hw : IsPositive w) (B : E7 ≃L[ℝ] E7) (x : Alt 1 × Alt 0) :
    pcE1 (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) x.1, pullAlt (B : E7 →L[ℝ] E7) x.2) =
      pullAlt (B : E7 →L[ℝ] E7) (pcE1 w x) := by
  rw [pcE1_apply, pcE1_apply]
  have h1 : (Theta (pullAlt (B : E7 →L[ℝ] E7) w)).curryLeft
      (pcSharp (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) x.1)) =
      pullAlt (B : E7 →L[ℝ] E7) ((Theta w).curryLeft (pcSharp w x.1)) := pcn_E1_pullAlt hw B x.1
  have h2 : (pullAlt (B : E7 →L[ℝ] E7) x.2) ![] = x.2 ![] := by rw [pcn_pullAlt_zero]
  show (Theta (pullAlt (B : E7 →L[ℝ] E7) w)).curryLeft
      (pcSharp (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) x.1)) +
      ((pullAlt (B : E7 →L[ℝ] E7) x.2) ![]) • pullAlt (B : E7 →L[ℝ] E7) w = _
  rw [h1, h2, pert_pullAlt_add, pert_pullAlt_smul]

/-- Alternatization of `ξ ⊗ (·)` is natural. -/
theorem pert_alt_pull {k : ℕ} (B : E7 ≃L[ℝ] E7) (ξ : E7 →L[ℝ] ℝ) (E : Alt k) :
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ (ξ.smulRight (pullAlt (B : E7 →L[ℝ] E7) E)) =
      pullAlt (B : E7 →L[ℝ] E7)
        (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ
          ((ξ.comp (B.symm : E7 →L[ℝ] E7)).smulRight E)) := by
  show _ = (ContinuousAlternatingMap.alternatizeUncurryFin ((ξ.comp (B.symm : E7 →L[ℝ] E7)).smulRight E)).compContinuousLinearMap (B : E7 →L[ℝ] E7)
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_compContinuousLinearMap]
  show ContinuousAlternatingMap.alternatizeUncurryFin _ = _
  congr 1
  ext v w
  simp [pullAlt]

theorem pcL1_eq_pcnT (w : Alt 3) (μ : Alt 4) : pcL1 w μ = pcnT w (Theta w) μ := pcL1_apply w μ

/-- The perturbed model symbol. -/
noncomputable def symT (w : Alt 3) (T : Alt 4) (s : ℝ) (ξ : E7 →L[ℝ] ℝ) (x : Alt 1 × Alt 0) :
    Alt 1 × Alt 0 :=
  (pcL1 w (csymAlt3 (ξ.smulRight (pcE1 w x))) + s • pcnT w T (csymAlt3 (ξ.smulRight (pcE1 w x))),
    -(pcS7 w (pcAlt6 (ξ.smulRight (pcS1 w x.1)))))

/-- Naturality of the perturbed symbol under `GL(7)`. -/
theorem symT_pullAlt {w : Alt 3} (hw : IsPositive w) (B : E7 ≃L[ℝ] E7) (T : Alt 4) (s : ℝ)
    (ξ : E7 →L[ℝ] ℝ) (x : Alt 1 × Alt 0) :
    symT (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) T) s ξ
        (pullAlt (B : E7 →L[ℝ] E7) x.1, pullAlt (B : E7 →L[ℝ] E7) x.2) =
      (pullAlt (B : E7 →L[ℝ] E7) (symT w T s (ξ.comp (B.symm : E7 →L[ℝ] E7)) x).1,
        pullAlt (B : E7 →L[ℝ] E7) (symT w T s (ξ.comp (B.symm : E7 →L[ℝ] E7)) x).2) := by
  have hμ : csymAlt3 (ξ.smulRight (pcE1 (pullAlt (B : E7 →L[ℝ] E7) w)
      (pullAlt (B : E7 →L[ℝ] E7) x.1, pullAlt (B : E7 →L[ℝ] E7) x.2))) =
      pullAlt (B : E7 →L[ℝ] E7) (csymAlt3 ((ξ.comp (B.symm : E7 →L[ℝ] E7)).smulRight (pcE1 w x))) := by
    rw [pert_E1_pull hw B x]
    exact pert_alt_pull B ξ (pcE1 w x)
  unfold symT
  refine Prod.ext ?_ ?_
  · show pcL1 (pullAlt (B : E7 →L[ℝ] E7) w) (csymAlt3 (ξ.smulRight (pcE1 (pullAlt (B : E7 →L[ℝ] E7) w)
      (pullAlt (B : E7 →L[ℝ] E7) x.1, pullAlt (B : E7 →L[ℝ] E7) x.2)))) +
      s • pcnT (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) T)
        (csymAlt3 (ξ.smulRight (pcE1 (pullAlt (B : E7 →L[ℝ] E7) w)
          (pullAlt (B : E7 →L[ℝ] E7) x.1, pullAlt (B : E7 →L[ℝ] E7) x.2)))) = _
    rw [hμ, pcL1_eq_pcnT, pcL1_eq_pcnT, Theta_pullAlt hw B, pcnT_pullAlt hw B, pcnT_pullAlt hw B,
      pert_pullAlt_add, pert_pullAlt_smul]
  · have h1 : pcS1 (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) x.1) =
        pullAlt (B : E7 →L[ℝ] E7) (pcS1 w x.1) := by
      rw [pcS1_apply, pcS1_apply]
      exact csn_starφ_pullAlt hw B one_add_six x.1
    have h2 : pcAlt6 (ξ.smulRight (pullAlt (B : E7 →L[ℝ] E7) (pcS1 w x.1))) =
        pullAlt (B : E7 →L[ℝ] E7) (pcAlt6 ((ξ.comp (B.symm : E7 →L[ℝ] E7)).smulRight (pcS1 w x.1))) :=
      pert_alt_pull B ξ (pcS1 w x.1)
    have h3 : ∀ Y : Alt 7, pcS7 (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) Y) =
        pullAlt (B : E7 →L[ℝ] E7) (pcS7 w Y) := by
      intro Y
      rw [pcS7_apply, pcS7_apply]
      exact csn_starφ_pullAlt hw B seven_add_zero Y
    have e : (-(pcS7 (pullAlt (B : E7 →L[ℝ] E7) w) (pcAlt6 (ξ.smulRight
        (pcS1 (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) x.1))))) : Alt 0) =
        pullAlt (B : E7 →L[ℝ] E7) (-(pcS7 w (pcAlt6 ((ξ.comp (B.symm : E7 →L[ℝ] E7)).smulRight
          (pcS1 w x.1))))) := by
      rw [h1, h2, h3, pert_pullAlt_neg]
    dsimp only
    exact e

theorem pcnT_zero (w : Alt 3) (μ : Alt 4) : pcnT w 0 μ = 0 := by
  have h : pcnF w 0 μ = fun _ => 0 := by
    funext Z
    unfold pcnF
    have e : (0 : Alt 4).curryLeft Z = (0 : Alt 3) := by ext v; simp
    rw [e]
    have e2 : pcnW (0 : Alt 3) μ = 0 := by
      have := pcnW_smul_left 0 (0 : Alt 3) μ
      simpa using this
    rw [e2]
    have := pcn_topRatio_smul w 0 (0 : Alt 7)
    simpa using this
  unfold pcnT
  rw [h]
  unfold basisForm
  simp

/-- `ξ ⊗ a = ∑ⱼ ξ(eⱼ) coordⱼ ⊗ a`. -/
theorem pert_cov_sum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (ξ : E7 →L[ℝ] ℝ) (a : X) :
    ξ.smulRight a = ∑ j, (ξ (E7.e j)) • (E7.coord j).smulRight a := by
  ext v
  have hv := E7.eq_sum_e v
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.smul_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, mul_smul]

/-- At `T = 0` the perturbed symbol is `∑ⱼ ξ(eⱼ) symDH w j`. -/
theorem symT_zero {w : Alt 3} (hw : IsPositive w) (s : ℝ) (ξ : E7 →L[ℝ] ℝ) (x : Alt 1 × Alt 0) :
    symT w 0 s ξ x = ∑ j, (ξ (E7.e j)) • symDH w j x := by
  have h : ∑ j, (ξ (E7.e j)) • symDH w j x =
      pcPhi w (ξ.smulRight (pcE1 w x)) (ξ.smulRight (pcS1 w x.1)) := by
    simp_rw [pc_symDH_eq hw, ← pcPhi_smul]
    rw [pcPhi_sum, ← pert_cov_sum ξ (pcE1 w x), ← pert_cov_sum ξ (pcS1 w x.1)]
  rw [h]
  unfold symT pcPhi
  rw [pcnT_zero, smul_zero, add_zero]

/-- The model symbol of `(𝔻, d*)` at `φ₀` at the covector `ξ`. -/
noncomputable def symA0 (ξ : E7 →L[ℝ] ℝ) (x : Alt 1 × Alt 0) : Alt 1 × Alt 0 :=
  ∑ j, (ξ (E7.e j)) • symDH stdPhi j x

theorem symA0_smul_right (ξ : E7 →L[ℝ] ℝ) (c : ℝ) (x : Alt 1 × Alt 0) :
    symA0 ξ (c • x) = c • symA0 ξ x := by
  unfold symA0
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pcn_symDH_smul stdPhi fac_stdPhi_pos j c x, smul_comm]

theorem symA0_smul_left (ξ : E7 →L[ℝ] ℝ) (c : ℝ) (x : Alt 1 × Alt 0) :
    symA0 (c • ξ) x = c • symA0 ξ x := by
  unfold symA0
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [smul_smul]

theorem symA0_inj (ξ : E7 →L[ℝ] ℝ) (hξ : ξ ≠ 0) (x : Alt 1 × Alt 0) (h : symA0 ξ x = 0) : x = 0 := by
  have hne : (fun j => ξ (E7.e j)) ≠ 0 := by
    intro h0
    apply hξ
    ext v
    have hv := E7.eq_sum_e v
    have : ∀ j, ξ (E7.e j) = 0 := fun j => congrFun h0 j
    conv_lhs => rw [hv]
    simp [map_sum, this]
  have hi := pair_symDH_injective stdPhi fac_stdPhi_pos (fun j => ξ (E7.e j)) hne
  have h0 : ∑ j, (ξ (E7.e j)) • symDH stdPhi j (0 : Alt 1 × Alt 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have := pcn_symDH_smul stdPhi fac_stdPhi_pos j 0 (0 : Alt 1 × Alt 0)
    simp at this
    rw [this, smul_zero]
  exact hi (h.trans h0.symm)

theorem symDH_stdPhi_cont (j : Fin 7) : Continuous (symDH stdPhi j) := by
  obtain ⟨symA, symB, hA, -, -, -⟩ := pcs_symbols
  have : symDH stdPhi j = fun x => pcCoord.symm (symA stdPhi j (pcCoord x)) := by
    funext x
    rw [hA stdPhi fac_stdPhi_pos j x]
    exact (pcCoord.symm_apply_apply _).symm
  rw [this]
  exact pcCoord.symm.continuous.comp ((symA stdPhi j).continuous.comp pcCoord.continuous)

theorem symA0_cont : Continuous (fun p : (E7 →L[ℝ] ℝ) × (Alt 1 × Alt 0) => symA0 p.1 p.2) := by
  unfold symA0
  refine continuous_finsetSum _ fun j _ => ?_
  have h1 : Continuous fun p : (E7 →L[ℝ] ℝ) × (Alt 1 × Alt 0) => p.1 (E7.e j) :=
    (ContinuousLinearMap.apply ℝ ℝ (E7.e j)).continuous.comp continuous_fst
  have h2 : Continuous fun p : (E7 →L[ℝ] ℝ) × (Alt 1 × Alt 0) => symDH stdPhi j p.2 :=
    (symDH_stdPhi_cont j).comp continuous_snd
  exact Continuous.smul (f := fun p : (E7 →L[ℝ] ℝ) × (Alt 1 × Alt 0) => p.1 (E7.e j))
    (g := fun p : (E7 →L[ℝ] ℝ) × (Alt 1 × Alt 0) => symDH stdPhi j p.2) h1 h2

/-- **Uniform lower bound for the model symbol of `(𝔻, d*)`.** -/
theorem symA0_lower : ∃ m : ℝ, 0 < m ∧ ∀ (ξ : E7 →L[ℝ] ℝ) (x : Alt 1 × Alt 0),
    m * ‖ξ‖ * ‖x‖ ≤ ‖symA0 ξ x‖ := by
  set S : Set ((E7 →L[ℝ] ℝ) × (Alt 1 × Alt 0)) :=
    Metric.sphere (0 : E7 →L[ℝ] ℝ) 1 ×ˢ Metric.sphere (0 : Alt 1 × Alt 0) 1 with hS
  have hSc : IsCompact S := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  by_cases hne : S.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := hSc.exists_isMinOn hne
      ((continuous_norm.comp symA0_cont).continuousOn)
    have hpos : 0 < ‖symA0 p₀.1 p₀.2‖ := by
      refine norm_pos_iff.2 fun h0 => ?_
      have h1 : p₀.1 ≠ 0 := by
        intro h; have := hp₀.1; simp [h] at this
      have h2 := symA0_inj p₀.1 h1 p₀.2 h0
      have := hp₀.2
      simp [h2] at this
    refine ⟨‖symA0 p₀.1 p₀.2‖, hpos, fun ξ x => ?_⟩
    by_cases hξ : ξ = 0
    · simp [hξ]
    by_cases hx : x = 0
    · simp [hx]
    have hξn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hmem : ((‖ξ‖⁻¹ • ξ), (‖x‖⁻¹ • x)) ∈ S := by
      refine ⟨?_, ?_⟩
      · simp [norm_smul, hξn.ne']
      · simp [norm_smul, hxn.ne']
    have h1 := hmin hmem
    have hξ' : ξ = ‖ξ‖ • (‖ξ‖⁻¹ • ξ) := by rw [smul_smul, mul_inv_cancel₀ hξn.ne', one_smul]
    have hx' : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
    have e : symA0 ξ x = ‖ξ‖ • ‖x‖ • symA0 (‖ξ‖⁻¹ • ξ) (‖x‖⁻¹ • x) := by
      conv_lhs => rw [hξ', hx']
      rw [symA0_smul_left, symA0_smul_right]
    have e2 : ‖symA0 ξ x‖ = ‖ξ‖ * (‖x‖ * ‖symA0 (‖ξ‖⁻¹ • ξ) (‖x‖⁻¹ • x)‖) := by
      rw [e, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hξn, abs_of_pos hxn]
    rw [e2]
    have h1' : ‖symA0 p₀.1 p₀.2‖ ≤ ‖symA0 (‖ξ‖⁻¹ • ξ) (‖x‖⁻¹ • x)‖ := h1
    nlinarith [mul_pos hξn hxn]
  · refine ⟨1, one_pos, fun ξ x => ?_⟩
    by_cases hξ : ξ = 0
    · simp [hξ]
    by_cases hx : x = 0
    · simp [hx]
    exfalso
    apply hne
    exact ⟨((‖ξ‖⁻¹ • ξ), (‖x‖⁻¹ • x)), by
      refine ⟨?_, ?_⟩
      · simp [norm_smul, (norm_pos_iff.2 hξ).ne']
      · simp [norm_smul, (norm_pos_iff.2 hx).ne']⟩

theorem pcnT_eq_sdo (w : Alt 3) (T μ : Alt 4) : pcnT w T μ = sdoRatB44 w T μ := by
  have := SolvOpsAux.dirac_alt_pt w T μ
  exact this

/-- Generic: a continuous bihomogeneous map between proper normed spaces is bounded by `C‖x‖‖y‖`. -/
theorem bilin_bound_aux {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : X → Y → Z) (hc : Continuous fun p : X × Y => f p.1 p.2)
    (h1 : ∀ (c : ℝ) x y, f (c • x) y = c • f x y) (h2 : ∀ (c : ℝ) x y, f x (c • y) = c • f x y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖f x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  set S : Set (X × Y) := Metric.sphere (0 : X) 1 ×ˢ Metric.sphere (0 : Y) 1 with hS
  have hSc : IsCompact S := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  obtain ⟨C, hC⟩ := hSc.exists_bound_of_continuousOn (f := fun p : X × Y => f p.1 p.2)
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x y => ?_⟩
  by_cases hx : x = 0
  · have := h1 0 (0 : X) y
    simp [hx] at this ⊢
    simp [this]
  by_cases hy : y = 0
  · have := h2 0 x (0 : Y)
    simp [hy] at this ⊢
    simp [this]
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hmem : ((‖x‖⁻¹ • x), (‖y‖⁻¹ • y)) ∈ S := by
    refine ⟨?_, ?_⟩
    · simp [norm_smul, hxn.ne']
    · simp [norm_smul, hyn.ne']
  have hb := hC _ hmem
  have hx' : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
  have hy' : y = ‖y‖ • (‖y‖⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hyn.ne', one_smul]
  have e : f x y = ‖x‖ • ‖y‖ • f (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) := by
    conv_lhs => rw [hx', hy']
    rw [h1, h2]
  have e2 : ‖f x y‖ = ‖x‖ * (‖y‖ * ‖f (‖x‖⁻¹ • x) (‖y‖⁻¹ • y)‖) := by
    rw [e, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hxn, abs_of_pos hyn]
  rw [e2]
  have hb' : ‖f (‖x‖⁻¹ • x) (‖y‖⁻¹ • y)‖ ≤ max C 0 := hb.trans (le_max_left _ _)
  nlinarith [mul_pos hxn hyn]

/-- **Bilinear bound of the `T`-term.** -/
theorem pcnT_bound (w : Alt 3) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T μ : Alt 4), ‖pcnT w T μ‖ ≤ C * ‖T‖ * ‖μ‖ := by
  let f : Alt 4 →ₗ[ℝ] Alt 4 →ₗ[ℝ] Alt 1 :=
    LinearMap.mk₂ ℝ (fun T μ => sdoRatB44 w T μ)
      (fun T T' μ => by
        show sdoRatA44 w μ (T + T') = sdoRatA44 w μ T + sdoRatA44 w μ T'
        exact map_add _ _ _)
      (fun c T μ => by
        show sdoRatA44 w μ (c • T) = c • sdoRatA44 w μ T
        exact map_smul _ _ _)
      (fun T μ μ' => by
        show sdoRatB44 w T (μ + μ') = sdoRatB44 w T μ + sdoRatB44 w T μ'
        exact map_add _ _ _)
      (fun c T μ => by
        show sdoRatB44 w T (c • μ) = c • sdoRatB44 w T μ
        exact map_smul _ _ _)
  let B : Alt 4 →L[ℝ] Alt 4 →L[ℝ] Alt 1 := f.toContinuousBilinearMap
  have hc : Continuous fun p : Alt 4 × Alt 4 => pcnT w p.1 p.2 := by
    have : (fun p : Alt 4 × Alt 4 => pcnT w p.1 p.2) = fun p => B p.1 p.2 := by
      funext p; rw [pcnT_eq_sdo]; rfl
    rw [this]
    exact (B.continuous.comp continuous_fst).clm_apply continuous_snd
  refine bilin_bound_aux (pcnT w) hc (fun c T μ => ?_) (fun c T μ => ?_)
  · rw [pcnT_eq_sdo, pcnT_eq_sdo]
    exact map_smul (sdoRatA44 w μ) c T
  · rw [pcnT_eq_sdo, pcnT_eq_sdo]
    exact map_smul (sdoRatB44 w T) c μ

/-- `a ↦ alt(eʲ ⊗ a)` as a continuous linear map `Λ³ → Λ⁴`. -/
noncomputable def pertL (j : Fin 7) : Alt 3 →L[ℝ] Alt 4 :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Alt 3) (F' := Alt 4))
    { toFun := fun a => csymAlt3 ((E7.coord j).smulRight a)
      map_add' := fun a b => by
        have : (E7.coord j).smulRight (a + b) =
            (E7.coord j).smulRight a + (E7.coord j).smulRight b := by ext v; simp
        rw [this, map_add]
      map_smul' := fun c a => by
        have : (E7.coord j).smulRight (c • a) = c • (E7.coord j).smulRight a := by
          ext v; simp [mul_left_comm]
        rw [this, map_smul]
        rfl }

theorem pertL_apply (j : Fin 7) (a : Alt 3) : pertL j a = csymAlt3 ((E7.coord j).smulRight a) := rfl

theorem mu_eq_sum (ξ : E7 →L[ℝ] ℝ) (a : Alt 3) :
    csymAlt3 (ξ.smulRight a) = ∑ j, (ξ (E7.e j)) • pertL j a := by
  rw [pert_cov_sum ξ a, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  rfl

/-- Bound of the first-stage 4-form `μ = ξ ∧ E(x)`. -/
theorem mu_bound (w : Alt 3) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : E7 →L[ℝ] ℝ) (x : Alt 1 × Alt 0),
    ‖csymAlt3 (ξ.smulRight (pcE1 w x))‖ ≤ C * ‖ξ‖ * ‖x‖ := by
  have hc : Continuous fun p : (E7 →L[ℝ] ℝ) × (Alt 1 × Alt 0) =>
      csymAlt3 (p.1.smulRight (pcE1 w p.2)) := by
    have : (fun p : (E7 →L[ℝ] ℝ) × (Alt 1 × Alt 0) => csymAlt3 (p.1.smulRight (pcE1 w p.2))) =
        fun p => ∑ j, (p.1 (E7.e j)) • pertL j (pcE1 w p.2) := by
      funext p; exact mu_eq_sum p.1 _
    rw [this]
    refine continuous_finsetSum _ fun j _ => ?_
    have h1 : Continuous fun p : (E7 →L[ℝ] ℝ) × (Alt 1 × Alt 0) => p.1 (E7.e j) :=
      (ContinuousLinearMap.apply ℝ ℝ (E7.e j)).continuous.comp continuous_fst
    have h2 : Continuous fun p : (E7 →L[ℝ] ℝ) × (Alt 1 × Alt 0) => pertL j (pcE1 w p.2) :=
      (pertL j).continuous.comp ((pcE1 w).continuous.comp continuous_snd)
    exact Continuous.smul (f := fun p : (E7 →L[ℝ] ℝ) × (Alt 1 × Alt 0) => p.1 (E7.e j))
      (g := fun p : (E7 →L[ℝ] ℝ) × (Alt 1 × Alt 0) => pertL j (pcE1 w p.2)) h1 h2
  refine bilin_bound_aux (fun (ξ : E7 →L[ℝ] ℝ) (x : Alt 1 × Alt 0) =>
      csymAlt3 (ξ.smulRight (pcE1 w x))) hc (fun c ξ x => ?_) (fun c ξ x => ?_)
  · have : (c • ξ).smulRight (pcE1 w x) = c • ξ.smulRight (pcE1 w x) := by
      ext v; simp [mul_assoc]
    show csymAlt3 ((c • ξ).smulRight (pcE1 w x)) = c • csymAlt3 (ξ.smulRight (pcE1 w x))
    rw [this, map_smul]
  · show csymAlt3 (ξ.smulRight (pcE1 w (c • x))) = c • csymAlt3 (ξ.smulRight (pcE1 w x))
    have : ξ.smulRight (pcE1 w (c • x)) = c • ξ.smulRight (pcE1 w x) := by
      rw [map_smul]; ext v; simp [mul_left_comm]
    rw [this, map_smul]

theorem symT_eq_symA0_add (T : Alt 4) (s : ℝ) (ξ : E7 →L[ℝ] ℝ) (x : Alt 1 × Alt 0) :
    symT stdPhi T s ξ x = symA0 ξ x +
      (s • pcnT stdPhi T (csymAlt3 (ξ.smulRight (pcE1 stdPhi x))), (0 : Alt 0)) := by
  have h0 := symT_zero fac_stdPhi_pos s ξ x
  have h1 : symT stdPhi 0 s ξ x = symA0 ξ x := h0
  have h2 := congrArg (fun y : Alt 1 × Alt 0 => y) h1
  refine Prod.ext ?_ ?_
  · have e1 := congrArg Prod.fst h1
    simp only [symT, pcnT_zero, smul_zero, add_zero] at e1
    simp only [symT, Prod.fst_add]
    rw [← e1]
  · have e2 := congrArg Prod.snd h1
    simp only [symT] at e2 ⊢
    simp only [Prod.snd_add, add_zero]
    exact e2

/-- **Uniform injectivity of the perturbed symbol at `φ₀`.** -/
theorem symT_inj_std : ∃ c : ℝ, 0 < c ∧ ∀ T : Alt 4, ‖T‖ ≤ c → ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 →
    ∀ ξ : E7 →L[ℝ] ℝ, ξ ≠ 0 → ∀ x : Alt 1 × Alt 0, symT stdPhi T s ξ x = 0 → x = 0 := by
  obtain ⟨m, hm, hlow⟩ := symA0_lower
  obtain ⟨C₁, hC₁, hμ⟩ := mu_bound stdPhi
  obtain ⟨C₂, hC₂, hT⟩ := pcnT_bound stdPhi
  have hK : 0 < C₂ * C₁ + 1 := by positivity
  refine ⟨m / (2 * (C₂ * C₁ + 1)), by positivity, fun T hTn s hs ξ hξ x hx => ?_⟩
  rw [symT_eq_symA0_add] at hx
  have hxe : symA0 ξ x = -((s • pcnT stdPhi T (csymAlt3 (ξ.smulRight (pcE1 stdPhi x))), (0 : Alt 0))) :=
    eq_neg_of_add_eq_zero_left hx
  have h1 : ‖symA0 ξ x‖ ≤ C₂ * (m / (2 * (C₂ * C₁ + 1))) * (C₁ * ‖ξ‖ * ‖x‖) := by
    rw [hxe, norm_neg, Prod.norm_def]
    simp only [norm_zero]
    rw [max_eq_left (norm_nonneg _), norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    have hμb := hμ ξ x
    have hTb := hT T (csymAlt3 (ξ.smulRight (pcE1 stdPhi x)))
    calc s * ‖pcnT stdPhi T (csymAlt3 (ξ.smulRight (pcE1 stdPhi x)))‖
        ≤ 1 * ‖pcnT stdPhi T (csymAlt3 (ξ.smulRight (pcE1 stdPhi x)))‖ :=
          mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ ≤ C₂ * ‖T‖ * ‖csymAlt3 (ξ.smulRight (pcE1 stdPhi x))‖ := by rw [one_mul]; exact hTb
      _ ≤ C₂ * (m / (2 * (C₂ * C₁ + 1))) * (C₁ * ‖ξ‖ * ‖x‖) := by
          gcongr
  have h2 := hlow ξ x
  have hξn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  by_contra hne
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hne
  have hpos : 0 < ‖ξ‖ * ‖x‖ := mul_pos hξn hxn
  have h3 : m * ‖ξ‖ * ‖x‖ ≤ C₂ * (m / (2 * (C₂ * C₁ + 1))) * (C₁ * ‖ξ‖ * ‖x‖) := h2.trans h1
  have h4 : C₂ * (m / (2 * (C₂ * C₁ + 1))) * (C₁ * ‖ξ‖ * ‖x‖) =
      (m / 2) * ((C₂ * C₁) / (C₂ * C₁ + 1)) * (‖ξ‖ * ‖x‖) := by
    field_simp
  have h5 : (C₂ * C₁) / (C₂ * C₁ + 1) ≤ 1 := by
    rw [div_le_one hK]; linarith
  have h6 : (m / 2) * ((C₂ * C₁) / (C₂ * C₁ + 1)) * (‖ξ‖ * ‖x‖) ≤ (m / 2) * 1 * (‖ξ‖ * ‖x‖) := by
    gcongr
  nlinarith

theorem pert_pull_symm {k : ℕ} (A : E7 ≃L[ℝ] E7) (x : Alt k) :
    pullAlt (A.symm : E7 →L[ℝ] E7) (pullAlt (A : E7 →L[ℝ] E7) x) = x := by
  ext v; simp [pullAlt]

theorem pert_pull_symm' {k : ℕ} (A : E7 ≃L[ℝ] E7) (x : Alt k) :
    pullAlt (A : E7 →L[ℝ] E7) (pullAlt (A.symm : E7 →L[ℝ] E7) x) = x := by
  have := pert_pull_symm A.symm x
  rwa [ContinuousLinearEquiv.symm_symm] at this

theorem pert_pull_zero {k : ℕ} (A : E7 ≃L[ℝ] E7) (x : Alt k)
    (h : pullAlt (A : E7 →L[ℝ] E7) x = 0) : x = 0 := by
  have := congrArg (pullAlt (A.symm : E7 →L[ℝ] E7)) h
  rw [pert_pull_symm] at this
  rw [this]; ext v; simp [pullAlt]

/-- **Uniform injectivity of the perturbed symbol at every positive `w`**, smallness measured by `formNorm`. -/
theorem symT_inj_general : ∃ c : ℝ, 0 < c ∧ ∀ w : Alt 3, IsPositive w → ∀ T : Alt 4,
    formNorm w T ≤ c → ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → ∀ ξ : E7 →L[ℝ] ℝ, ξ ≠ 0 →
    ∀ x : Alt 1 × Alt 0, symT w T s ξ x = 0 → x = 0 := by
  obtain ⟨c, hc, hstd⟩ := symT_inj_std
  refine ⟨c, hc, fun w hw T hT s hs ξ hξ x hx => ?_⟩
  set F : E7 ≃L[ℝ] E7 := (frame w : E7 ≃L[ℝ] E7) with hF
  have hw' : w = pullAlt (F : E7 →L[ℝ] E7) stdPhi := frame_spec hw
  have hT' : ‖pullAlt (F.symm : E7 →L[ℝ] E7) T‖ ≤ c := hT
  set x₀ : Alt 1 × Alt 0 := (pullAlt (F.symm : E7 →L[ℝ] E7) x.1, pullAlt (F.symm : E7 →L[ℝ] E7) x.2) with hx₀
  have key := symT_pullAlt fac_stdPhi_pos F (pullAlt (F.symm : E7 →L[ℝ] E7) T) s ξ x₀
  rw [pert_pull_symm', ← hw'] at key
  have hxx : (pullAlt (F : E7 →L[ℝ] E7) x₀.1, pullAlt (F : E7 →L[ℝ] E7) x₀.2) = x := by
    show (pullAlt (F : E7 →L[ℝ] E7) (pullAlt (F.symm : E7 →L[ℝ] E7) x.1),
      pullAlt (F : E7 →L[ℝ] E7) (pullAlt (F.symm : E7 →L[ℝ] E7) x.2)) = x
    rw [pert_pull_symm', pert_pull_symm']
  rw [hxx, hx] at key
  have hz1 := pert_pull_zero F _ (congrArg Prod.fst key).symm
  have hz2 := pert_pull_zero F _ (congrArg Prod.snd key).symm
  have hξ' : ξ.comp (F.symm : E7 →L[ℝ] E7) ≠ 0 := by
    intro h0
    apply hξ
    ext v
    have := congrArg (fun L : E7 →L[ℝ] ℝ => L (F v)) h0
    simpa using this
  have hz : symT stdPhi (pullAlt (F.symm : E7 →L[ℝ] E7) T) s (ξ.comp (F.symm : E7 →L[ℝ] E7)) x₀ = 0 :=
    Prod.ext hz1 hz2
  have hx0 := hstd _ hT' s hs _ hξ' x₀ hz
  rw [← hxx, hx0]
  show (pullAlt (F : E7 →L[ℝ] E7) (0 : Alt 1), pullAlt (F : E7 →L[ℝ] E7) (0 : Alt 0)) = 0
  refine Prod.ext ?_ ?_ <;> (ext v; simp [pullAlt])

end Existence
end EinsteinSmallDiameter
