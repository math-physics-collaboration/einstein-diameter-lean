import EinsteinSmallDiameter.Existence.PackageSplit1
import EinsteinSmallDiameter.Existence.PackageSplit2Aux
import EinsteinSmallDiameter.Existence.PackageSplit2Aux2
import EinsteinSmallDiameter.Existence.PackageSplit2AuxD5
import EinsteinSmallDiameter.Existence.PackageSplit2AuxQ12
import EinsteinSmallDiameter.Existence.PackageSplitStokes3
import EinsteinSmallDiameter.Existence.PackageSplitJet1

/-!
# Non-linear split, part 2: the lemmas behind `reduced_ineq`, `exists_nonlinear`, `multiplier_bound`

`W_δ = (L_b/g_s)^{|δ|}` is written out (it is `Wloss D δ i` of `PackageFields.lean`, definitionally).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-! ### The reduced-operator assumption on the spaces -/

/-- **Lemma. `π_K(Pη) = ∫⟨η, ⋆Pκ_a⟩` (the gauge lemma, (ii), integration by parts)**:
`∫ κ_a ∧ Pη/vol dμ = ∫ ⟨η, ⋆_φPκ_a⟩_φ dμ` for `η ∈ C¹`, `κ_a` smooth. Proof plan:
`∫κ∧dη = ∫η∧dκ` (Stokes for `C¹` forms, `integralTopForm_mextDeriv_eq_zero_of_disjoint_boundary`,
`d(κ∧η) = dκ∧η - κ∧dη`), `κ∧Θ'η = η∧Θ'κ` (symmetry of the Hessian of the Hitchin volume:
pointwise, `fderiv_Theta_eq_star_opS`, `𝖲` symmetric), and `α∧f/vol = ⟨α, ⋆f⟩` (identity (S2)). -/
theorem piK4_P_formula (H : L2Hyps D α δ) (i : ℕ) (S : Spaces (D i) (H.G.atlas i) δ (H.κ i))
    (η : S.X) (a : Fin 7) :
    (D i).piK4 (H.κ i) ((D i).P (S.toForm η)) a = |(D i).τ₀|⁻¹ * ∫ z,
      inner3φ ((D i).φ z.ofWithMetric) (S.toForm η z.ofWithMetric)
        (starφ ((D i).φ z.ofWithMetric) Models.four_add_three
          (atPoint (k := 4) ((D i).P (H.κ i a)) z.ofWithMetric)) ∂Models.normVol (D i) :=
  ps_piK4_P_formula H i S η a

open Models Assembly in
/-- **Lemma. `reduced_ineq` from the formula.** With `M i = sign(τ₀)·𝖬` (`𝖬 = Mr` of
`H.reduced`, an invertible matrix, `Matrix.toLin'` as a `ContinuousLinearEquiv` of
`EuclideanSpace ℝ (Fin 7)`): `πK(Pη)_a - (M Π_Kη)_a = sign(τ₀) ∫⟨η, e_a⟩/|τ₀|·|τ₀|…` with
`e_a = ⋆Pκ_a - τ₀∑Mr_ab κ_b`, bounded by `ε₃‖η‖_{C^0_δ}` (`H.reduced`, `|η| ≤ w_δ‖η‖_{C^0_δ}`,
`formNorm_le_chartReading`); `ε_R = C ε₃`. -/
theorem reduced_ineq_of_formula (H : L2Hyps D α δ)
    (hf : ∀ i (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (η : S.X) (a : Fin 7),
      (D i).piK4 (H.κ i) ((D i).P (S.toForm η)) a = |(D i).τ₀|⁻¹ * ∫ z,
        inner3φ ((D i).φ z.ofWithMetric) (S.toForm η z.ofWithMetric)
          (starφ ((D i).φ z.ofWithMetric) Models.four_add_three
            (atPoint (k := 4) ((D i).P (H.κ i a)) z.ofWithMetric)) ∂Models.normVol (D i)) :
    ∃ Cm : ℝ, ∃ εR : ℕ → ℝ, Tendsto εR atTop (𝓝 0) ∧ ∃ M : ℕ → (EuclideanSpace ℝ (Fin 7) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 7)), (∀ i, ‖((M i).symm : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7))‖ ≤ Cm) ∧
      ∀ᶠ i in atTop, ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (P : S.X →L[ℝ] S.Y),
        (∀ η, S.toForm4 (P η) = (D i).P (S.toForm η)) →
        ∀ η, ‖S.πK (P η) - M i ((D i).PiK (H.κ i) (S.toForm η))‖ ≤ εR i * ‖η‖ := by
  obtain ⟨Mr, ε₃, hMr, hε, hred⟩ := H.reduced.matrix
  obtain ⟨Cs, hCs, hsup⟩ := ps2_formNorm_le_w H
  have hsg : ∀ i, ((D i).τ₀ / |(D i).τ₀|) * ((D i).τ₀ / |(D i).τ₀|) = 1 := fun i => by
    have hτ : |(D i).τ₀| ≠ 0 := abs_ne_zero.2 (D i).τ₀_ne
    rw [div_mul_div_comm, ← sq, ← sq, sq_abs]; exact div_self (pow_ne_zero 2 (D i).τ₀_ne)
  choose M hM hMs using fun i => ps2_matrixEquiv Mr hMr _ (hsg i)
  refine ⟨‖Matrix.toEuclideanCLM (n := Fin 7) (𝕜 := ℝ) Mr⁻¹‖, fun i => 7 * (343 / 6 * Cs) * max (ε₃ i) 0,
    ?_, M, fun i => ?_, Filter.Eventually.of_forall fun i => ?_⟩
  · have := (hε.max (tendsto_const_nhds (x := (0:ℝ)))).const_mul (7 * (343 / 6 * Cs))
    simpa using this
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    exact hMs i v
  · intro S P hP η
    have hκ := (H.kernel.smooth i)
    have hηs := S.c1X η
    have hco := fun a => ps2_core (D i) (H.κ i) hκ (S.toForm η) hηs Mr a
    have hb := fun a => ps2_bound (D i) (H.κ i) hκ (S.toForm η) hηs Mr a δ Cs ‖η‖ (max (ε₃ i) 0)
      hCs (norm_nonneg _) (le_max_right _ _) (fun x => by
        have := hsup i S η x; nlinarith [this]) ((hred i a).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))))
    refine (sia_norm_le_sum _).trans ?_
    have hv : ∀ a, (S.πK (P η) - M i ((D i).PiK (H.κ i) (S.toForm η))) a =
        |(D i).τ₀|⁻¹ * ∫ z : TauCeti.WithMetric (formMetric (D i)),
          inner3φ ((D i).φ z.ofWithMetric) (S.toForm η z.ofWithMetric)
            (ps2e (D i) (H.κ i) Mr a z.ofWithMetric) ∂Models.normVol (D i) := fun a => by
      rw [PiLp.sub_apply, hM, S.πK_eq, hP, ← (hco a).2, ← hf i S η a]
    calc ∑ a, |(S.πK (P η) - M i ((D i).PiK (H.κ i) (S.toForm η))) a|
        ≤ ∑ _a : Fin 7, 343 / 6 * Cs * ‖η‖ * max (ε₃ i) 0 := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [hv a, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ |(D i).τ₀|⁻¹)]
          exact hb a
      _ = 7 * (343 / 6 * Cs) * max (ε₃ i) 0 * ‖η‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp only [nsmul_eq_mul]; push_cast; ring

/-! ### The nonlinear terms -/

open Models Assembly in
/-- **Lemma. `T₁(φ) ∈ Y` with `‖T₁‖_{Y,K} ≤ C_Tϑ`**: `ϑ = C ε₂` with
`ε₂` of `H.torsion` (so `ϑ → 0`, `ϑW_δ → 0`); `‖T₁‖_{C^{0,α}_{δ;1}} ≤ L_b‖T₁‖_{C^{1,α}_0}`
(`w_δ ≥ 1`, `ρ ≤ L_b`, `|τ₀|L_b → 0` from `H.scales`), `|τ₀|⁻¹‖dT₁‖ ≤ Cε₂`, `|π_K T₁| ≤ C₁ sup|T₁|`;
`dT₁` is the classical (smooth) derivative (`S.memY`). -/
theorem T1_in_Y (H : L2Hyps D α δ) : ∃ CT : ℝ, ∃ ϑ : ℕ → ℝ, Tendsto ϑ atTop (𝓝 0) ∧
    Tendsto (fun i => ϑ i * ((D i).Lb / (D i).gs) ^ |δ|) atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
    ∀ S : Spaces (D i) (H.G.atlas i) δ (H.κ i), ∃ e : S.Y, S.toForm4 e = (D i).T₁ ∧ ‖e‖ ≤ CT * ϑ i := by
  obtain ⟨e, he0, heW, hT⟩ := H.torsion.ε₂
  obtain ⟨Cd, hCd, hd⟩ := ps2_wnorm_mextDeriv_le 4
  obtain ⟨C₁, hC₁0, hκ1, -, -⟩ := H.kernel.C₁
  have hc₀ := H.G.c₀_pos
  have hc1 := H.G.c₀_lt_one.le
  have hα1 : α ≤ 1 := by exact_mod_cast H.hα1.le
  set K0 : ℝ := (max H.G.C₀ 0) ^ (((3 : ℕ) : ℝ) / 2) with hK0
  set K4 : ℝ := (max H.G.C₀ 0) ^ (((4 : ℕ) : ℝ) / 2) with hK4
  have hK0n : 0 ≤ K0 := Real.rpow_nonneg (le_max_right _ _) _
  have hK4n : 0 ≤ K4 := Real.rpow_nonneg (le_max_right _ _) _
  refine ⟨2 + Cd + 7 * (35 * (K0 * C₁) * K4), fun i => max (e i) 0, ?_, ?_, ?_⟩
  · simpa using he0.max (tendsto_const_nhds (x := (0 : ℝ)))
  · have hW : ∀ i, 0 < ((D i).Lb / (D i).gs) ^ |δ| := fun i => by
      have := (D i).gs_pos
      have hLb : 0 < (D i).Lb := (D i).gs_pos.trans ((D i).gs_lt.trans (D i).LT_lt)
      positivity
    have h := heW.max (tendsto_const_nhds (x := (0 : ℝ)))
    simp only [max_self] at h
    refine h.congr fun i => ?_
    rw [max_mul_of_nonneg _ _ (hW i).le, zero_mul]
  · filter_upwards [(H.scales.τ₀_Lb.eventually (gt_mem_nhds (zero_lt_one' ℝ)))] with i hi
    intro S
    set T := (D i).T₁ with hTdef
    have hτpos : 0 < |(D i).τ₀| := abs_pos.2 (D i).τ₀_ne
    have hLb : 0 < (D i).Lb := (D i).gs_pos.trans ((D i).gs_lt.trans (D i).LT_lt)
    have hτL : |(D i).τ₀| * (D i).Lb ≤ 1 := hi.le
    set eb : ℝ := max (e i) 0 with heb
    have heb0 : 0 ≤ eb := le_max_right _ _
    set r : ℝ := eb * |(D i).τ₀| with hr
    have hr0 : 0 ≤ r := by positivity
    have hTs : TauCeti.IsSmoothForm 𝓘₇ ∞ T := isSmoothForm_T₁ (D i)
    have hT1 : TauCeti.IsSmoothForm 𝓘₇ 1 T := hTs.of_le (by simp)
    have hE : (H.G.atlas i).weightedNorm 1 0 0 T ≤ ENNReal.ofReal r :=
      (hT i).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
    have hEfin : (H.G.atlas i).weightedNorm 1 0 0 T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
    have hEr : ((H.G.atlas i).weightedNorm 1 0 0 T).toReal ≤ r := ENNReal.toReal_le_of_le_ofReal hr0 hE
    have F1 : (H.G.atlas i).weightedNorm 0 δ 1 T ≤ ENNReal.ofReal ((D i).Lb * (2 * r)) := by
      calc (H.G.atlas i).weightedNorm 0 δ 1 T = (H.G.atlas i).weightedNorm 0 δ (0 + 1) T := by norm_num
        _ ≤ ENNReal.ofReal (D i).Lb * (H.G.atlas i).weightedNorm 0 δ 0 T := (H.G.atlas i).weightedNorm_succ_le 0 δ 0 T
        _ ≤ ENNReal.ofReal (D i).Lb * (H.G.atlas i).weightedNorm 0 0 0 T := by
            gcongr; exact (H.G.atlas i).weightedNorm_le_of_nonpos 0 H.hδ0.le 0 T
        _ ≤ ENNReal.ofReal (D i).Lb * (2 * (H.G.atlas i).weightedNorm 1 0 0 T) := by
            gcongr; exact ps2_wnorm_zero_le_one (H.G.atlas i) hα1 hc1 T hT1 0 0
        _ ≤ ENNReal.ofReal (D i).Lb * (2 * ENNReal.ofReal r) := by gcongr
        _ = ENNReal.ofReal ((D i).Lb * (2 * r)) := by
            rw [ENNReal.ofReal_mul hLb.le, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; simp
    have F2 : (H.G.atlas i).weightedNorm 0 δ 1 (TauCeti.mextDeriv T) ≤ ENNReal.ofReal (Cd * r) := by
      calc (H.G.atlas i).weightedNorm 0 δ 1 (TauCeti.mextDeriv T) =
            (H.G.atlas i).weightedNorm 0 δ (0 + 1) (TauCeti.mextDeriv T) := by norm_num
        _ ≤ ENNReal.ofReal Cd * (H.G.atlas i).weightedNorm 1 δ 0 T := hd (H.G.atlas i) T hT1 δ 0
        _ ≤ ENNReal.ofReal Cd * (H.G.atlas i).weightedNorm 1 0 0 T := by
            gcongr; exact (H.G.atlas i).weightedNorm_le_of_nonpos 1 H.hδ0.le 0 T
        _ ≤ ENNReal.ofReal Cd * ENNReal.ofReal r := by gcongr
        _ = ENNReal.ofReal (Cd * r) := by rw [ENNReal.ofReal_mul hCd.le]
    have t1 : ((H.G.atlas i).weightedNorm 0 δ 1 T).toReal ≤ (D i).Lb * (2 * r) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) F1
    have t2 : ((H.G.atlas i).weightedNorm 0 δ 1 (TauCeti.mextDeriv T)).toReal ≤ Cd * r :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) F2
    have hweak : (H.G.atlas i).HasWeakExtDeriv T (TauCeti.mextDeriv T) := by
      intro x
      have e' : chartReading ((H.G.atlas i).chart x) (TauCeti.mextDeriv T) =
          extDeriv (chartReading ((H.G.atlas i).chart x) T) :=
        funext fun p => chartReading_mextDeriv ((H.G.atlas i).chart x) (((H.G.atlas i).smooth x).of_le (by simp)) T
          hT1 p
      rw [e']
      exact hasWeakExtDerivOn_extDeriv isOpen_ball
        (contDiff_chartReading ((H.G.atlas i).chart x) ((H.G.atlas i).smooth x) T hT1).contDiffOn
    obtain ⟨y, hy1, hy2⟩ := S.memY' T (TauCeti.mextDeriv T)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top F1) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top F2) hweak
    have hw0 : ∀ x : (D i).M, (D i).w 0 x = 1 := fun x => by simp [G2Datum.w]
    have hκb : ∀ a x, formNorm ((D i).φ x) (H.κ i a x) ≤ K0 * C₁ := by
      intro a x
      have hf : (H.G.atlas i).weightedNorm 1 0 0 (H.κ i a) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hκ1 i a)
      have h := ps2_formNorm_le_wn (H.G.atlas i) hc₀ (H.κ i a) 0 hf x
      rw [hw0, mul_one] at h
      have h2 : ((H.G.atlas i).weightedNorm 1 0 0 (H.κ i a)).toReal ≤ C₁ :=
        ENNReal.toReal_le_of_le_ofReal hC₁0 (hκ1 i a)
      exact h.trans (mul_le_mul_of_nonneg_left h2 hK0n)
    have hTb : ∀ x, formNorm ((D i).φ x) (T x) ≤ K4 * r := by
      intro x
      have h := ps2_formNorm_le_wn (H.G.atlas i) hc₀ T 0 hEfin x
      rw [hw0, mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left hEr hK4n)
    have hpi : ‖(D i).piK4 (H.κ i) T‖ ≤ 7 * (35 * (K0 * C₁) * K4) * eb := by
      refine (sia_norm_le_sum _).trans ?_
      have hb : ∀ a : Fin 7, |((D i).piK4 (H.κ i) T) a| ≤ 35 * (K0 * C₁) * K4 * eb := by
        intro a
        refine (ps2_piK4_le (D i) (H.κ i) T a (K0 * C₁) (K4 * r) (mul_nonneg hK0n hC₁0)
          (mul_nonneg hK4n hr0) (hκb a) hTb).trans ?_
        rw [hr]
        field_simp
        rfl
      calc ∑ a, |((D i).piK4 (H.κ i) T) a| ≤ ∑ _a : Fin 7, 35 * (K0 * C₁) * K4 * eb :=
            Finset.sum_le_sum fun a _ => hb a
        _ = 7 * (35 * (K0 * C₁) * K4) * eb := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp only [nsmul_eq_mul]; push_cast; ring
    refine ⟨y, hy1, ?_⟩
    rw [S.normY y, hy1, hy2, S.πK_eq, hy1]
    have h1 : ((H.G.atlas i).weightedNorm 0 δ 1 T).toReal ≤ 2 * eb := by
      refine t1.trans ?_
      calc (D i).Lb * (2 * r) = 2 * ((|(D i).τ₀| * (D i).Lb) * eb) := by rw [hr]; ring
        _ ≤ 2 * (1 * eb) := by gcongr
        _ = 2 * eb := by ring
    have h2 : |(D i).τ₀|⁻¹ * ((H.G.atlas i).weightedNorm 0 δ 1 (TauCeti.mextDeriv T)).toReal ≤ Cd * eb := by
      calc _ ≤ |(D i).τ₀|⁻¹ * (Cd * r) := by gcongr
        _ = Cd * eb := by rw [hr]; field_simp
    show _ ≤ (2 + Cd + 7 * (35 * (K0 * C₁) * K4)) * eb
    linarith

/-- **Lemma. The quadratic map `N = -τ₀Q_φ` on the ball `‖η‖_X ≤ c_δ/W_δ`**: `Q_φ(η)` lies in `Y` (finite norms, classical `dQ`), `N 0 = 0`, and
`‖N η - N η'‖ ≤ (L_q/2)(‖η‖ + ‖η'‖)‖η - η'‖` with `L_q ≤ C₃W_δ`. Proof plan: `quadratic_estimate`
on the compact admissible set (`isCompact_admissible`), `holderENormOn_one_comp`, (N2)-(N4)
(`WeightedNorm.lean`), `‖η‖_{C^{1,α}_0} ≤ W_δ‖η‖_X`; `N` is defined by `S.memY'` on the ball and by
`0` outside (only the ball is used). It splits into `Q_mem_Y` (membership and the weak
derivative) and `Q_lip` (the estimate). -/
theorem quadratic_N (H : L2Hyps D α δ) : ∃ C₃ cδ : ℝ, 0 < cδ ∧ ∀ᶠ i in atTop,
    ∀ S : Spaces (D i) (H.G.atlas i) δ (H.κ i), ∃ (N : S.X → S.Y) (δ' : ℝ) (Lq : ℝ≥0),
      N 0 = 0 ∧ cδ / ((D i).Lb / (D i).gs) ^ |δ| ≤ δ' ∧ (Lq : ℝ) ≤ C₃ * ((D i).Lb / (D i).gs) ^ |δ| ∧
      (∀ η, ‖η‖ ≤ δ' → S.toForm4 (N η) = -(D i).τ₀ • (D i).Q (S.toForm η)) ∧
      ∀ η ∈ closedBall (0 : S.X) δ', ∀ η' ∈ closedBall (0 : S.X) δ',
        ‖N η - N η'‖ ≤ Lq / 2 * (‖η‖ + ‖η'‖) * ‖η - η'‖ :=
  hq_quadratic_N H

/-! ### The multiplier vanishes -/

/-- The 1-form `Z ↦ ((ι_Z(ψ - ψ̃))∧μ)/vol`, `ψ̃ = Θ(φ + η)`. -/
noncomputable def diracDiff {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    (φ η : TauCeti.RoughForm 𝓘₇ M ℝ 3) (μ : TauCeti.RoughForm 𝓘₇ M ℝ 4) :
    TauCeti.RoughForm 𝓘₇ M ℝ 1 :=
  fun x => basisForm fun Z => topRatio (φ x)
    (ContinuousAlternatingMap.wedge ((Theta (φ x) - Theta (φ x + η x)).curryLeft Z)
      (atPoint (k := 4) μ x))

/-- **Lemma. `𝔻(V,u) = ι(ψ - ψ̃)∧μ/vol` at a solution of the modified equation**
If `e + (Pη - μv) + Nη = 0` with `‖η‖ ≤ r ≤ min δ' (r₀/W_δ)`, then
`T₁(φ + η) = μ(V,u)` (`T₁_add`), so `dΘ(φ+η) = 0` (weak `d` of the exact `μ` is `0`, `Θ(φ+η) ∈ C¹`),
and `lem_identity_C1` for `φ̃ = φ + η` (positive: `exists_isPositive_add`, `sup_bound`-type
`|η| ≤ C W_δ ‖η‖`) gives `(ι_Zψ̃)∧μ = 0`. -/
theorem dirac_eq_diracDiff (H : L2Hyps D α δ) : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ᶠ i in atTop,
    ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (P : S.X →L[ℝ] S.Y) (μ : S.V →L[ℝ] S.Y)
      (N : S.X → S.Y) (e : S.Y) (δ' : ℝ),
      (∀ η, S.toForm4 (P η) = (D i).P (S.toForm η)) →
      (∀ v, S.toForm4 (μ v) = muGen (D i).φ (S.toVF v) (S.toFn v)) →
      S.toForm4 e = (D i).T₁ →
      (∀ η, ‖η‖ ≤ δ' → S.toForm4 (N η) = -(D i).τ₀ • (D i).Q (S.toForm η)) →
      ∀ r, r ≤ δ' → r ≤ r₀ / ((D i).Lb / (D i).gs) ^ |δ| → ∀ η v, e + (P η - μ v) + N η = 0 →
        ‖η‖ ≤ r → diracForm (D i).φ (S.toVF v) (S.toFn v) =
          diracDiff (D i).φ (S.toForm η) (muGen (D i).φ (S.toVF v) (S.toFn v)) := by
  obtain ⟨r₀, hr₀, h⟩ := hj_dirac_eq H
  exact ⟨r₀, hr₀, Filter.Eventually.of_forall fun i S P μ N e δ' hP hμ he hN r h1 h2 η v heq hη =>
    h i S P μ N e δ' hP hμ he hN r h1 h2 η v heq hη⟩

/-- **Lemma. The bound on `ι(ψ - ψ̃)∧μ`**: for `‖η‖ ≤ r ≤ r₀/W_δ`,
`‖ψ - ψ̃‖_{C^{0,α}_0} ≤ C W_δ ‖η‖_X` (`quadratic_estimate`-type Lipschitz bound of `Θ` on the
admissible set, `‖η‖_{C^{0,α}_0} ≤ W_δ‖η‖_X`), and the product estimate (N2) with
`‖μ(v)‖_{C^{0,α}_{δ;1}} ≤ C_μ‖v‖` (`mu_wnorm`). `r₀` keeps `φ + η` in the Taylor neighbourhood
(an arbitrary `r₀` would make the statement false: `Θ` is junk off the positive forms). -/
theorem diracDiff_bound (H : L2Hyps D α δ) : ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ Cθ : ℝ, ∀ᶠ i in atTop,
    ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (r : ℝ),
      r ≤ r₀ / ((D i).Lb / (D i).gs) ^ |δ| → ∀ (η : S.X) (v : S.V), ‖η‖ ≤ r →
        ((H.G.atlas i).weightedNorm 0 δ 1
          (diracDiff (D i).φ (S.toForm η) (muGen (D i).φ (S.toVF v) (S.toFn v)))).toReal ≤
          Cθ * ((D i).Lb / (D i).gs) ^ |δ| * r * ‖v‖ := by
  obtain ⟨r₀, hr₀, Cθ, h⟩ := hd_diracDiff_wnorm H
  exact ⟨r₀, hr₀, Cθ, Filter.Eventually.of_forall fun i S r hr η v hη => h i S r hr η v hη⟩

end Existence
end EinsteinSmallDiameter
