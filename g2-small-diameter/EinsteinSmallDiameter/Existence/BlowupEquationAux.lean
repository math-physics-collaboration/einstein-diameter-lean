import EinsteinSmallDiameter.Existence.ChartSystemAuxNat2
import EinsteinSmallDiameter.Existence.ThetaSmooth
import EinsteinSmallDiameter.G2.StandardCross

/-!
# Helpers of `BlowupEquation.lean`: naturality of `𝒟_𝖳` under an arbitrary local diffeomorphism

Generalisation of `csn_dT_natural` (`ChartSystemAuxNat2.lean`) from the chart `A.chart x`, `ρ(x)` and the
ball `B_{c₀}` to a smooth map `Φ`, a constant `s > 0` and an open set `V` where `DΦ` is invertible.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology RealInnerProductSpace
open Bundle Filter Set Metric

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

section be_nat
variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]

theorem be_exists_B {Φ : E7 → M} {V : Set E7}
    (hinv : ∀ p ∈ V, (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible) {p : E7} (hp : p ∈ V) :
    ∃ B : E7 ≃L[ℝ] E7, (B : E7 →L[ℝ] E7) = mfderiv 𝓘₇ 𝓘₇ Φ p := by
  obtain ⟨B0, hB⟩ := hinv p hp
  exact ⟨B0, hB⟩

theorem be_reading (Φ : E7 → M) {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ M ℝ k)
    {p : E7} (B : E7 ≃L[ℝ] E7) (hB : (B : E7 →L[ℝ] E7) = mfderiv 𝓘₇ 𝓘₇ Φ p) :
    chartReading Φ u p = pullAlt (B : E7 →L[ℝ] E7) (atPoint u (Φ p)) := by
  unfold chartReading pullAlt
  rw [hB]; rfl

theorem be_scaled (Φ : E7 → M) {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ M ℝ k)
    {p : E7} (B : E7 ≃L[ℝ] E7) (hB : (B : E7 →L[ℝ] E7) = mfderiv 𝓘₇ 𝓘₇ Φ p)
    (c : ℝ) (hc : c ≠ 0) :
    c ^ k • chartReading Φ u p =
      pullAlt ((csnSc B hc : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (atPoint u (Φ p)) := by
  rw [csn_pullAlt_Sc, be_reading Φ u B hB]

theorem be_extDeriv_scaled {Φ : E7 → M} (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) {k : ℕ}
    (u : TauCeti.RoughForm 𝓘₇ M ℝ k) (hu : TauCeti.IsSmoothForm 𝓘₇ 1 u) (c : ℝ) (p : E7) :
    atPoint (k := k + 1) (TauCeti.mextDeriv (M := E7) (fun y => c • chartReading Φ u y)) p =
      c • chartReading Φ (TauCeti.mextDeriv u) p := by
  have h1 : atPoint (k := k + 1) (TauCeti.mextDeriv (M := E7) (fun y => c • chartReading Φ u y)) p =
      extDeriv (fun y => c • chartReading Φ u y) p := TauCeti.mextDeriv_eq_extDeriv _ p
  rw [h1]
  have h2 : (fun y => c • chartReading Φ u y) = c • chartReading Φ u := rfl
  rw [h2, extDeriv_smul, chartReading_mextDeriv Φ (hΦ.of_le (by simp)) u hu p]

end be_nat

theorem be_dT_natural_map (M : G2Datum) {Φ : E7 → M.M} (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) {V : Set E7}
    (hV : IsOpen V) (hinv : ∀ p ∈ V, (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible) {s : ℝ} (hs : 0 < s)
    (ζ : TauCeti.RoughForm 𝓘₇ M.M ℝ 3) (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) :
    ∀ p ∈ V,
      (s⁻¹ ^ 3 • chartReading Φ (M.P ζ) p, s⁻¹ ^ 4 • chartReading Φ (M.dThetaPrime ζ) p,
        chartReading Φ (M.gaugeT ζ) p) =
      dTComponents (M := E7) (fun q => s⁻¹ ^ 3 • chartReading Φ M.φ q)
        (fun q => s⁻¹ ^ 3 • chartReading Φ ζ q) p -
        ((M.τ₀ * s) • (fderiv ℝ Theta (s⁻¹ ^ 3 • chartReading Φ M.φ p)
          (s⁻¹ ^ 3 • chartReading Φ ζ p) : Alt 4), 0, 0) := by
  intro p hp
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = s⁻¹ := ⟨_, rfl⟩
  rw [← hcdef]
  have hc : c ≠ 0 := by rw [hcdef]; exact inv_ne_zero hs.ne'
  have hρc : s * c ^ 4 = c ^ 3 := by
    have := hs.ne'
    rw [hcdef]; field_simp
  have hφ1 : TauCeti.IsSmoothForm 𝓘₇ 1 M.φ := M.smooth.of_le (by simp)
  have hu1 : TauCeti.IsSmoothForm 𝓘₇ 1 (csnU1 M ζ) :=
    csn_isSmoothForm_dTheta M.φ ζ M.smooth hζ M.positive
  have hη : TauCeti.IsSmoothForm 𝓘₇ 1 (csnT M ζ) :=
    csn_isSmoothForm_opT M.φ ζ M.smooth hζ M.positive
  have hF : TauCeti.IsSmoothForm 𝓘₇ 1 (csnS M ζ) :=
    csn_isSmoothForm_star M.φ _ M.smooth hη M.positive
  -- pointwise naturality at points of the ball
  have hnatΘ : ∀ y ∈ V,
      (fderiv ℝ Theta (c ^ 3 • chartReading Φ M.φ y) (c ^ 3 • chartReading Φ ζ y) : Alt 4) =
        c ^ 4 • chartReading Φ (csnU1 M ζ) y := by
    intro y hy
    obtain ⟨B, hB⟩ := be_exists_B hinv hy
    rw [be_scaled Φ M.φ B hB c hc, be_scaled Φ ζ B hB c hc, be_scaled Φ (csnU1 M ζ) B hB c hc,
      fderiv_Theta_pullAlt (show IsPositive (atPoint (k := 3) M.φ (Φ y)) from M.positive _)]
    rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · -- first component
    obtain ⟨B, hB⟩ := be_exists_B hinv hp
    show c ^ 3 • chartReading Φ (M.P ζ) p =
      atPoint (k := 4) (TauCeti.mextDeriv (M := E7) (fun y => c ^ 3 • chartReading Φ ζ y)) p -
        (M.τ₀ * s) • (fderiv ℝ Theta (c ^ 3 • chartReading Φ M.φ p)
          (c ^ 3 • chartReading Φ ζ p) : Alt 4)
    rw [be_extDeriv_scaled hΦ ζ hζ, hnatΘ p hp]
    have : chartReading Φ (M.P ζ) p =
        chartReading Φ (TauCeti.mextDeriv ζ) p -
          M.τ₀ • chartReading Φ (csnU1 M ζ) p := by
      rw [be_reading Φ (M.P ζ) B hB, be_reading Φ (TauCeti.mextDeriv ζ) B hB,
        be_reading Φ (csnU1 M ζ) B hB, ← csn_pullAlt_smul', ← pullAlt_sub]
      rfl
    have hk : (M.τ₀ * s) * c ^ 4 = c ^ 3 * M.τ₀ := by rw [mul_assoc, hρc]; ring
    rw [this, smul_sub, smul_smul, smul_smul, hk]
  · -- second component
    show c ^ 4 • chartReading Φ (M.dThetaPrime ζ) p =
      (dTComponents (M := E7) (fun q => c ^ 3 • chartReading Φ M.φ q)
        (fun q => c ^ 3 • chartReading Φ ζ q) p).2.1 - 0
    rw [sub_zero]
    show c ^ 4 • chartReading Φ (M.dThetaPrime ζ) p =
      atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y =>
        (fderiv ℝ Theta (c ^ 3 • chartReading Φ M.φ y)
          (c ^ 3 • chartReading Φ ζ y) : Alt 4))) p
    have e1 : atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y =>
        (fderiv ℝ Theta (c ^ 3 • chartReading Φ M.φ y)
          (c ^ 3 • chartReading Φ ζ y) : Alt 4))) p =
        atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y => c ^ 4 • chartReading Φ
          (csnU1 M ζ) y)) p :=
      csn_mextDeriv_congr (by
        filter_upwards [hV.mem_nhds hp] with y hy
        exact hnatΘ y hy)
    rw [e1, be_extDeriv_scaled hΦ _ hu1]
    rfl
  · -- third component (gauge)
    obtain ⟨B, hB⟩ := be_exists_B hinv hp
    have hwp : IsPositive (atPoint (k := 3) M.φ (Φ p)) := M.positive _
    -- the scaled form `𝖳ζ` and the star of it, on the ball
    have hTt : ∀ y ∈ V,
        opTφ (c ^ 3 • chartReading Φ M.φ y) (c ^ 3 • chartReading Φ ζ y) =
          c ^ 3 • chartReading Φ (csnT M ζ) y := by
      intro y hy
      obtain ⟨B', hB'⟩ := be_exists_B hinv hy
      rw [be_scaled Φ M.φ B' hB' c hc, be_scaled Φ ζ B' hB' c hc,
        be_scaled Φ (csnT M ζ) B' hB' c hc,
        csn_opTφ_pullAlt (show IsPositive (atPoint (k := 3) M.φ (Φ y)) from M.positive _)]
      rfl
    have hstar : ∀ y ∈ V,
        starφ (c ^ 3 • chartReading Φ M.φ y) three_add_four
          (opTφ (c ^ 3 • chartReading Φ M.φ y) (c ^ 3 • chartReading Φ ζ y)) =
          c ^ 4 • chartReading Φ (csnS M ζ) y := by
      intro y hy
      obtain ⟨B', hB'⟩ := be_exists_B hinv hy
      rw [hTt y hy, be_scaled Φ M.φ B' hB' c hc, be_scaled Φ (csnT M ζ) B' hB' c hc,
        be_scaled Φ (csnS M ζ) B' hB' c hc,
        csn_starφ_pullAlt (show IsPositive (atPoint (k := 3) M.φ (Φ y)) from M.positive _)]
      rfl
    have hd5 : atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y =>
        starφ (c ^ 3 • chartReading Φ M.φ y) three_add_four
          (opTφ (c ^ 3 • chartReading Φ M.φ y) (c ^ 3 • chartReading Φ ζ y)))) p =
        c⁻¹ • pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 5) (TauCeti.mextDeriv (csnS M ζ)) (Φ p)) := by
      have e1 : atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y =>
          starφ (c ^ 3 • chartReading Φ M.φ y) three_add_four
            (opTφ (c ^ 3 • chartReading Φ M.φ y) (c ^ 3 • chartReading Φ ζ y)))) p =
          atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y => c ^ 4 • chartReading Φ
            (csnS M ζ) y)) p :=
        csn_mextDeriv_congr (by
          filter_upwards [hV.mem_nhds hp] with y hy
          exact hstar y hy)
      rw [e1, be_extDeriv_scaled hΦ _ hF, be_reading Φ _ B hB, csn_pullAlt_Sc, smul_smul]
      congr 1; field_simp
    have hdφ : atPoint (k := 4) (TauCeti.mextDeriv (M := E7) (fun y => c ^ 3 • chartReading Φ M.φ y)) p =
        c⁻¹ • pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 4) (TauCeti.mextDeriv M.φ) (Φ p)) := by
      rw [be_extDeriv_scaled hΦ M.φ hφ1, be_reading Φ _ B hB, csn_pullAlt_Sc, smul_smul]
      congr 1; field_simp
    have hφp : c ^ 3 • chartReading Φ M.φ p =
        pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 3) M.φ (Φ p)) :=
      be_scaled Φ M.φ B hB c hc
    have hηp : opTφ (c ^ 3 • chartReading Φ M.φ p) (c ^ 3 • chartReading Φ ζ p) =
        pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 3) (csnT M ζ) (Φ p)) := by
      rw [be_scaled Φ M.φ B hB c hc, be_scaled Φ ζ B hB c hc, csn_opTφ_pullAlt hwp]
      rfl
    have hcodiff : codiff3 (M := E7) (fun q => c ^ 3 • chartReading Φ M.φ q)
        (fun y => opTφ (c ^ 3 • chartReading Φ M.φ y) (c ^ 3 • chartReading Φ ζ y)) p =
        c⁻¹ • pullAlt (csnSc B hc : E7 →L[ℝ] E7) (codiff3 M.φ (csnT M ζ) (Φ p)) := by
      show -(starφ (c ^ 3 • chartReading Φ M.φ p) five_add_two
        (atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y =>
          starφ (c ^ 3 • chartReading Φ M.φ y) three_add_four
            (opTφ (c ^ 3 • chartReading Φ M.φ y) (c ^ 3 • chartReading Φ ζ y)))) p)) =
        c⁻¹ • pullAlt (csnSc B hc : E7 →L[ℝ] E7) (-(starφ (atPoint (k := 3) M.φ (Φ p)) five_add_two
          (atPoint (k := 5) (TauCeti.mextDeriv (csnS M ζ)) (Φ p))))
      rw [hd5, hφp, csn_starφ_smul, csn_starφ_pullAlt hwp, csn_pullAlt_neg, smul_neg]
    have key : ∀ Z : E7, gaugeFun (M := E7) (fun q => c ^ 3 • chartReading Φ M.φ q)
        (fun y => opTφ (c ^ 3 • chartReading Φ M.φ y) (c ^ 3 • chartReading Φ ζ y)) p Z =
        gaugeFun M.φ (csnT M ζ) (Φ p) (B Z) := by
      intro Z
      have hSZ : csnSc B hc Z = c • B Z := by
        simp [csnSc]
      have halg := csn_gauge_algebra (atPoint (k := 3) M.φ (Φ p)) hwp (csnSc B hc) B hc Z hSZ
        (codiff3 M.φ (csnT M ζ) (Φ p))
        (atPoint (k := 4) (TauCeti.mextDeriv M.φ) (Φ p))
        (atPoint (k := 3) (csnT M ζ) (Φ p))
      have eL : gaugeFun (M := E7) (fun q => c ^ 3 • chartReading Φ M.φ q)
          (fun y => opTφ (c ^ 3 • chartReading Φ M.φ y) (c ^ 3 • chartReading Φ ζ y)) p Z =
          inner2φ (pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 3) M.φ (Φ p)))
            ((pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 3) M.φ (Φ p))).curryLeft Z)
            (c⁻¹ • pullAlt (csnSc B hc : E7 →L[ℝ] E7) (codiff3 M.φ (csnT M ζ) (Φ p))) +
          inner3φ (pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 3) M.φ (Φ p)))
            ((c⁻¹ • pullAlt (csnSc B hc : E7 →L[ℝ] E7)
              (atPoint (k := 4) (TauCeti.mextDeriv M.φ) (Φ p))).curryLeft Z)
            (pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 3) (csnT M ζ) (Φ p))) := by
        show inner2φ (c ^ 3 • chartReading Φ M.φ p)
            ((c ^ 3 • chartReading Φ M.φ p).curryLeft Z)
            (codiff3 (M := E7) (fun q => c ^ 3 • chartReading Φ M.φ q)
              (fun y => opTφ (c ^ 3 • chartReading Φ M.φ y) (c ^ 3 • chartReading Φ ζ y)) p) +
          inner3φ (c ^ 3 • chartReading Φ M.φ p)
            ((atPoint (k := 4) (TauCeti.mextDeriv (M := E7) (fun y => c ^ 3 • chartReading Φ M.φ y)) p).curryLeft Z)
            (opTφ (c ^ 3 • chartReading Φ M.φ p) (c ^ 3 • chartReading Φ ζ p)) = _
        rw [hcodiff, hdφ, hηp, hφp]
      rw [eL]
      exact halg
    show chartReading Φ (M.gaugeT ζ) p = (dTComponents (M := E7) (fun q => c ^ 3 • chartReading Φ M.φ q)
        (fun q => c ^ 3 • chartReading Φ ζ q) p).2.2 - 0
    rw [sub_zero]
    ext v
    rw [be_reading Φ _ B hB]
    show (pullAlt (B : E7 →L[ℝ] E7) (gaugeForm M.φ (csnT M ζ) (Φ p))) v =
      (gaugeForm (M := E7) (fun q => c ^ 3 • chartReading Φ M.φ q)
        (fun y => opTφ (c ^ 3 • chartReading Φ M.φ y) (c ^ 3 • chartReading Φ ζ y)) p) v
    have h1 := csn_gaugeForm_apply M.φ (csnT M ζ) (Φ p) (fun i => B (v i))
    have h2 := csn_gaugeForm_apply (M := E7) (fun q => c ^ 3 • chartReading Φ M.φ q)
        (fun y => opTφ (c ^ 3 • chartReading Φ M.φ y) (c ^ 3 • chartReading Φ ζ y)) p v
    exact h1.trans ((key (v 0)).symm.trans h2.symm)
theorem be_phi0_nondeg (w : E7) (h : ∀ a b : E7, phi0 ![w, a, b] = 0) : w = 0 := by
  have hc : ∀ a, cross w a = 0 := fun a => by
    have : ⟪cross w a, cross w a⟫ = 0 := by rw [inner_cross]; exact h _ _
    exact inner_self_eq_zero.1 this
  have h2 : ∀ a, (⟪w, a⟫) ^ 2 = ‖w‖ ^ 2 * ‖a‖ ^ 2 := fun a => by
    have := norm_cross_sq w a
    rw [hc a, inner_zero_left] at this
    linarith
  have h3 : ∀ i, (E7.coord i w) * (E7.coord i w) = ‖w‖ ^ 2 := fun i => by
    have := h2 (E7.e i)
    rw [E7.inner_e_right] at this
    have hn : ‖E7.e i‖ = 1 := by
      have := E7.norm_sq_eq (E7.e i)
      have h1 : ∑ j, E7.coord j (E7.e i) * E7.coord j (E7.e i) = 1 := by
        simp [Finset.sum_ite_eq]
      rw [h1] at this
      nlinarith [norm_nonneg (E7.e i)]
    rw [hn] at this
    nlinarith
  have h4 := E7.norm_sq_eq w
  simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  have : ‖w‖ ^ 2 = 0 := by push_cast at h4; linarith
  exact norm_eq_zero.1 (by simpa using this)


theorem be_norm_le_holderENormOn_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {S : Set E7} (f : E7 → F) {p : E7} (hp : p ∈ S) :
    ENNReal.ofReal ‖f p‖ ≤ holderENormOn 1 α S f := by
  unfold holderENormOn
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ⨆ x ∈ S, ‖iteratedFDeriv ℝ j f x‖ₑ)
    (fun _ _ => bot_le) (Finset.mem_range.2 (by norm_num : 0 < 2)))
  refine le_trans ?_ (le_iSup₂ (f := fun p (_ : p ∈ S) => ‖iteratedFDeriv ℝ 0 f p‖ₑ) p hp)
  rw [← ofReal_norm, norm_iteratedFDeriv_zero]

theorem be_inv_of_pos {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] {Φ : E7 → M} {s : ℝ}
    (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) {p : E7}
    (hpos : IsPositive (s⁻¹ ^ 3 • chartReading Φ φ p)) :
    (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible := by
  obtain ⟨A, hA⟩ := hpos
  set T : E7 →L[ℝ] E7 := mfderiv 𝓘₇ 𝓘₇ Φ p with hT
  have hker : ∀ v, T v = 0 → v = 0 := by
    intro v hv
    have hAv : A v = 0 := by
      refine be_phi0_nondeg _ (fun a b => ?_)
      obtain ⟨a', rfl⟩ := A.surjective a
      obtain ⟨b', rfl⟩ := A.surjective b
      have := congrArg (fun Om : Alt 3 => Om ![v, a', b']) hA
      simp only [pullAlt_apply] at this
      rw [← stdPhi_eq_phi0]
      have e : (fun i => (A : E7 →L[ℝ] E7) (![v, a', b'] i)) = ![A v, A a', A b'] := by
        ext i; fin_cases i <;> rfl
      rw [e] at this
      rw [← this]
      simp only [ContinuousAlternatingMap.smul_apply, chartReading, smul_eq_mul]
      change s⁻¹ ^ 3 * (φ (Φ p)) (fun i => T (![v, a', b'] i)) = 0
      have e3 := ContinuousAlternatingMap.map_coord_zero (φ (Φ p)) (0 : Fin 3)
        (m := fun i => T (![v, a', b'] i)) (by show T v = 0; exact hv)
      rw [e3, mul_zero]
    exact A.injective (by simpa using hAv)
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    exact hker
  have hsurj : Function.Surjective T :=
    LinearMap.surjective_of_injective (f := (T : E7 →ₗ[ℝ] E7)) hinj
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj), rfl⟩


end Existence
end EinsteinSmallDiameter
