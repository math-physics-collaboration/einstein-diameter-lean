import EinsteinSmallDiameter.Approx.Gauge8ExtDefs
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesPotAux1
import EinsteinSmallDiameter.Approx.BulkTorsionSmooth

/-!
# Chart jets of the own-family potential `h_Fm` near its plane

For `F = Fm`, on the wide tube `‖X‖ < 3L_T/8`, the function `ξ = (u, X) ↦ h_Fm(Ψ̂ξ) + 2g_s/|X|` depends on `X` only:
`= −2ε(log(L₂/2L_T) + γ) + 2ε·greenR1(X₄,X₅ / (2L₂)) + ε·R(X/L_T)`, `R = arrayPot + 2/|·|` (`hσ_eq_reg_all`,
`chiB = 1` on the plane `(0,0)` and `0` on the other arrays). Jets by composing with the linear maps `Tg`, `Tr`.
The statement is split: the own family is proved here; the other-family statement is `HRegOtherStmt` and
`hRegChart_jets_split` derives the lemma `hRegChart_jets` from the own-family theorem and `HRegOtherStmt`.
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.GaugeExtX.PotAux2a
open Construction Construction.PrequantumCert Nil Curv Assembly.Potentials EndDefs

/-! ### Generic composition bound -/

/-- `‖D^i(f ∘ g)(x)‖ ≤ ‖D^i f(gx)‖ ‖g‖^i` for a continuous linear `g`, `f` smooth on an open set containing `gx`. -/
theorem norm_iter_comp {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F] (g : G →L[ℝ] E) {f : E → F} {s : Set E}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : G} (hx : g x ∈ s) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (f ∘ g) x‖ ≤ ‖iteratedFDeriv ℝ i f (g x)‖ * ‖g‖ ^ i := by
  have hs' : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  have h1 : iteratedFDeriv ℝ i (f ∘ g) x = iteratedFDerivWithin ℝ i (f ∘ g) (g ⁻¹' s) x :=
    (iteratedFDerivWithin_of_isOpen i hs' hx).symm
  have h3 : iteratedFDerivWithin ℝ i f s (g x) = iteratedFDeriv ℝ i f (g x) :=
    iteratedFDerivWithin_of_isOpen i hs hx
  have h2 := g.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn hs'.uniqueDiffOn hx (i := i)
    (by exact_mod_cast le_top)
  rw [h1, h2, h3]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp [Finset.prod_const]

/-! ### The linear maps `Tg`, `Tr` -/

/-- `ξ ↦ (X₄, X₅)/(2L₂) ∈ ℝ²`. -/
noncomputable def Tgf (P : Params) (ξ : NX) : Assembly.Potentials.E2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![ξ.2 0 / (2 * P.L2), ξ.2 1 / (2 * P.L2)]

theorem Tgf_norm (P : Params) (ξ : NX) : ‖Tgf P ξ‖ ≤ (2 * P.L2)⁻¹ * ‖ξ.2‖ := by
  have hL := P.L2_pos
  have hc : (0 : ℝ) ≤ (2 * P.L2)⁻¹ := by positivity
  have hn : ‖ξ.2‖ = Real.sqrt (ξ.2 0 ^ 2 + ξ.2 1 ^ 2 + ξ.2 2 ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have h2 : ‖Tgf P ξ‖ = Real.sqrt ((ξ.2 0 / (2 * P.L2)) ^ 2 + (ξ.2 1 / (2 * P.L2)) ^ 2) := by
    rw [Tgf, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    simp
  rw [h2, hn]
  calc Real.sqrt ((ξ.2 0 / (2 * P.L2)) ^ 2 + (ξ.2 1 / (2 * P.L2)) ^ 2)
      ≤ Real.sqrt (((2 * P.L2)⁻¹) ^ 2 * (ξ.2 0 ^ 2 + ξ.2 1 ^ 2 + ξ.2 2 ^ 2)) := by
        apply Real.sqrt_le_sqrt
        have : (ξ.2 0 / (2 * P.L2)) ^ 2 + (ξ.2 1 / (2 * P.L2)) ^ 2 =
            ((2 * P.L2)⁻¹) ^ 2 * (ξ.2 0 ^ 2 + ξ.2 1 ^ 2) := by field_simp
        rw [this]
        have := sq_nonneg (ξ.2 2)
        have h' : 0 ≤ ((2 * P.L2)⁻¹) ^ 2 := by positivity
        nlinarith
    _ = (2 * P.L2)⁻¹ * Real.sqrt (ξ.2 0 ^ 2 + ξ.2 1 ^ 2 + ξ.2 2 ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc]

/-- The continuous linear map `ξ ↦ (X₄, X₅)/(2L₂)`, `NX → ℝ²`. -/
noncomputable def Tg (P : Params) : NX →L[ℝ] Assembly.Potentials.E2 :=
  LinearMap.mkContinuous
    { toFun := Tgf P
      map_add' := fun a b => by
        ext i; fin_cases i <;> simp [Tgf] <;> ring
      map_smul' := fun c a => by
        ext i; fin_cases i <;> simp [Tgf] <;> ring }
    ((2 * P.L2)⁻¹) (fun ξ => (Tgf_norm P ξ).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le ξ) (by have := P.L2_pos; positivity)))

theorem Tg_apply (P : Params) (ξ : NX) : Tg P ξ = Tgf P ξ := rfl

theorem Tg_norm_le (P : Params) : ‖Tg P‖ ≤ (2 * P.L2)⁻¹ := by
  have := P.L2_pos
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The continuous linear map `ξ ↦ X/L_T`, `NX → ℝ³`. -/
noncomputable def Tr (P : Params) : NX →L[ℝ] Assembly.Potentials.E3 :=
  (1 / P.LT) • ContinuousLinearMap.snd ℝ Construction.E3 Construction.E3

theorem Tr_apply (P : Params) (ξ : NX) : Tr P ξ = (1 / P.LT) • ξ.2 := rfl

theorem Tr_norm_le (P : Params) : ‖Tr P‖ ≤ 1 / P.LT := by
  have := P.LT_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
  rw [Tr_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_snd_le ξ) (by positivity)

theorem Tr_norm_apply (P : Params) (ξ : NX) : ‖Tr P ξ‖ = ‖ξ.2‖ / P.LT := by
  have := P.LT_pos
  rw [Tr_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  ring

/-! ### The chart formula for the own family -/

theorem chart_pre (P : Params) (Fm : Fam) (n₀ : Construction.E3) (ξ : NX) :
    (Phi Fm)⁻¹ (toE6.symm (psiHat P Fm n₀ ξ)) =
      prodChart ((nxPt P n₀ ξ).1 0) ((nxPt P n₀ ξ).1 1) ((nxPt P n₀ ξ).1 2)
        (ξ.2 0 / P.L2) (ξ.2 1 / P.L3) (ξ.2 2 / P.LT) := by
  simp [psiHat, npd6C, chartF, nxPt]

/-- **Own-family chart formula.** On `‖X‖ < 3L_T/8` (and `L₂ = L₃`), `h_Fm(Ψ̂ξ)` equals
`−2ε(log(L₂/2L_T) + γ) + 2ε greenR1(X₄,X₅/2L₂) + ε arrayPot(X/L_T)` (`hσ_eq_reg_all`). -/
theorem own_formula (P : Params) (h23 : P.L2 = P.L3) (Fm : Fam) (n₀ : Construction.E3) (ξ : NX)
    (hξ : ‖ξ.2‖ < 3 * P.LT / 8) :
    EinsteinSmallDiameter.Approx.hF P Fm (toE6.symm (psiHat P Fm n₀ ξ)) =
      -2 * Scales.ε P * (Real.log (P.L2 / (2 * P.LT)) + Real.eulerMascheroniConstant) +
        2 * Scales.ε P * greenR1 (Tg P ξ) + Scales.ε P * arrayPot (Tr P ξ) := by
  have hT := P.LT_pos
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have hL2 := P.L2_ge
  unfold EinsteinSmallDiameter.Approx.hF
  rw [chart_pre]
  set y0 : H := prodChart ((nxPt P n₀ ξ).1 0) ((nxPt P n₀ ξ).1 1) ((nxPt P n₀ ξ).1 2)
        (ξ.2 0 / P.L2) (ξ.2 1 / P.L3) (ξ.2 2 / P.LT) with hy0
  have hy4 : y0.y4 = ξ.2 0 / P.L2 := rfl
  have hy5 : y0.y5 = ξ.2 1 / P.L3 := rfl
  have hy6 : y0.y6 = ξ.2 2 / P.LT + (nxPt P n₀ ξ).1 1 * (ξ.2 1 / P.L3) + (nxPt P n₀ ξ).1 2 * (ξ.2 0 / P.L2) := rfl
  have hy2 : y0.y2 = (nxPt P n₀ ξ).1 1 := rfl
  have hy3 : y0.y3 = (nxPt P n₀ ξ).1 2 := rfl
  have hb : baseUnit P y0 = Tg P ξ := by
    ext i
    fin_cases i
    · simp [baseUnit, Tg_apply, Tgf, hy4]; field_simp
    · simp [baseUnit, Tg_apply, Tgf, hy5]; field_simp
  have hbn : ‖Tg P ξ‖ < 3 / 64 := by
    refine (Tgf_norm P ξ).trans_lt ?_
    rw [inv_mul_eq_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hX : Xarr P (2 * ((0 : ℤ), (0 : ℤ)).1) (2 * ((0 : ℤ), (0 : ℤ)).2) y0 = ξ.2 := by
    ext i
    fin_cases i
    · simp [fa_Xarr0, hy4]; field_simp
    · simp [fa_Xarr1, hy5]; field_simp
    · simp [fa_Xarr2, hy6, hy5, hy4, hy2, hy3]; field_simp; ring
  have hchi : ∀ mn : ℤ × ℤ, chiB P mn y0 = cutoff (8 * ‖Tg P ξ - latPt mn‖) := by
    intro mn; rw [Curv.CS.chiB_eq P h23, hb]
  have hcut0 : ∀ mn : ℤ × ℤ, mn ≠ (0, 0) → cutoff (8 * ‖Tg P ξ - latPt mn‖) = 0 := by
    intro mn hmn
    apply cutoff_of_ge
    have h1 := one_le_norm_latPt mn hmn
    have h4 := norm_sub_norm_le (latPt mn) (Tg P ξ)
    rw [norm_sub_rev] at h4
    linarith
  have hcut1 : cutoff (8 * ‖Tg P ξ - latPt (0, 0)‖) = 1 := by
    apply cutoff_of_le
    rw [latPt_zero, sub_zero]; linarith
  have hsum : ∑' mn : ℤ × ℤ, cutoff (8 * ‖baseUnit P y0 - latPt mn‖) = 1 := by
    rw [hb, tsum_eq_single (0, 0) (fun mn hmn => hcut0 mn hmn), hcut1]
  rw [BulkTorsion.hσ_eq_reg_all P h23 y0]
  rw [tsum_eq_single (0, 0) (fun mn hmn => by rw [hchi, hcut0 mn hmn, zero_mul])]
  rw [hchi, hcut1, hX]
  unfold hbarReg
  rw [hsum, hb]
  have : (1 / P.LT) • ξ.2 = Tr P ξ := rfl
  rw [this]
  ring

/-! ### Scales -/

theorem eps_eq (P : Params) (h23 : P.L2 = P.L3) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) :
    Scales.ε P = 5 * P.LT ^ 2 / (2 * Real.pi * P.L2 ^ 2) := by
  have hT := P.LT_pos
  have h2 := P.L2_pos
  have hp := Real.pi_pos
  unfold Scales.ε
  rw [hgs]
  unfold Scales.mt
  rw [← h23]
  field_simp

theorem eps_pos (P : Params) (h23 : P.L2 = P.L3) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) :
    0 < Scales.ε P := by
  rw [eps_eq P h23 hgs]
  have := P.LT_pos; have := P.L2_pos; have := Real.pi_pos
  positivity

theorem one_le_logeps (P : Params) (h23 : P.L2 = P.L3)
    (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) : 1 ≤ Real.log (1 / Scales.ε P) := by
  have hT := P.LT_pos
  have h2 := P.L2_pos
  have hp := Real.pi_pos
  have hL2 := P.L2_ge
  have hε := eps_pos P h23 hgs
  rw [Real.le_log_iff_exp_le (by positivity)]
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hle : Scales.ε P ≤ 5 / (32 * Real.pi) := by
    rw [eps_eq P h23 hgs, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : 16 * P.LT ^ 2 ≤ P.L2 ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq hp.le]
  have h1 : 32 * Real.pi / 5 ≤ 1 / Scales.ε P := by
    rw [le_div_iff₀ hε]
    calc 32 * Real.pi / 5 * Scales.ε P ≤ 32 * Real.pi / 5 * (5 / (32 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by field_simp
  nlinarith

theorem log_ratio_le (P : Params) (h23 : P.L2 = P.L3)
    (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) :
    Real.log (P.L2 / (2 * P.LT)) ≤ Real.log (1 / Scales.ε P) ∧ 0 ≤ Real.log (P.L2 / (2 * P.LT)) := by
  have hT := P.LT_pos
  have h2 := P.L2_pos
  have hp := Real.pi_pos
  have hL2 := P.L2_ge
  have hε := eps_pos P h23 hgs
  constructor
  · apply Real.log_le_log (by positivity)
    rw [le_div_iff₀ hε, eps_eq P h23 hgs]
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have : P.L2 / (2 * P.LT) * (5 * P.LT ^ 2 / (2 * Real.pi * P.L2 ^ 2)) =
        5 * P.LT / (4 * Real.pi * P.L2) := by field_simp; norm_num
    rw [this, div_le_one (by positivity)]
    nlinarith
  · exact Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)

/-! ### The own-family function and its jets -/

/-- The own-family potential in the chart with the monopole removed, as an explicit function (this is
`hRegChart P Fm Fm n₀` after unfolding). -/
noncomputable def ownFn (P : Params) (Fm : Fam) (n₀ : Construction.E3) (ξ : NX) : ℝ :=
  EinsteinSmallDiameter.Approx.hF P Fm (toE6.symm (psiHat P Fm n₀ ξ)) + 2 * P.gs / ‖ξ.2‖

/-- The model function `Fo ξ = c + 2ε greenR1(X₄,X₅/2L₂) + ε(arrayPot + 2/|·|)(X/L_T)`. -/
noncomputable def Fo (P : Params) (ξ : NX) : ℝ :=
  -2 * Scales.ε P * (Real.log (P.L2 / (2 * P.LT)) + Real.eulerMascheroniConstant) +
    2 * Scales.ε P * greenR1 (Tg P ξ) +
    Scales.ε P * ((fun X : Assembly.Potentials.E3 => arrayPot X + 2 / ‖X‖) (Tr P ξ))

theorem ownFn_eq_Fo (P : Params) (h23 : P.L2 = P.L3) (Fm : Fam) (n₀ : Construction.E3) (ξ : NX)
    (hξ : ‖ξ.2‖ < 3 * P.LT / 8) : ownFn P Fm n₀ ξ = Fo P ξ := by
  have hT := P.LT_pos
  unfold ownFn Fo
  rw [own_formula P h23 Fm n₀ ξ hξ]
  have : 2 * P.gs / ‖ξ.2‖ = Scales.ε P * (2 / ‖Tr P ξ‖) := by
    rw [Tr_norm_apply]
    unfold Scales.ε
    rcases eq_or_ne ‖ξ.2‖ 0 with h | h
    · simp [h]
    · field_simp
  simp only []
  rw [mul_add, this]
  ring

theorem contDiff_greenR1 : ContDiff ℝ ∞ greenR1 := contDiff_iff_contDiffAt.mpr contDiffAt_greenR1

theorem Fo_contDiffOn (P : Params) :
    ContDiffOn ℝ ∞ (Fo P) {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} := by
  obtain ⟨CR, hRc, -⟩ := arrayPot_regular
  have hT := P.LT_pos
  have h1 : ContDiffOn ℝ ∞ ((fun X : Assembly.Potentials.E3 => arrayPot X + 2 / ‖X‖) ∘ Tr P)
      (Tr P ⁻¹' Metric.ball 0 1) :=
    (hRc.of_le le_top).comp_continuousLinearMap (Tr P)
  have h2 : ContDiff ℝ ∞ (greenR1 ∘ Tg P) := contDiff_greenR1.comp_continuousLinearMap (g := Tg P)
  have hsub : {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} ⊆ Tr P ⁻¹' Metric.ball 0 1 := by
    intro ξ (hξ : ‖ξ.2‖ < 3 * P.LT / 8)
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Tr_norm_apply]
    rw [div_lt_one hT]; linarith
  have h3 := (h1.mono hsub)
  have h4 : ContDiffOn ℝ ∞ (fun _ : NX => -2 * Scales.ε P *
      (Real.log (P.L2 / (2 * P.LT)) + Real.eulerMascheroniConstant))
      {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} := contDiffOn_const
  exact (h4.add (h2.contDiffOn.const_smul (2 * Scales.ε P))).add (h3.const_smul (Scales.ε P))

theorem Fo_jets (P : Params) (Cg CR : ℝ) (hCg0 : 0 ≤ Cg) (hCR0 : 0 ≤ CR)
    (hCg : ∀ k ≤ 6, ∀ x : Assembly.Potentials.E2, ‖iteratedFDeriv ℝ k greenR1 x‖ ≤ Cg)
    (hCR : ∀ k ≤ 6, ∀ X ∈ Metric.ball (0 : Assembly.Potentials.E3) 1,
      ‖iteratedFDeriv ℝ k (fun X : Assembly.Potentials.E3 => arrayPot X + 2 / ‖X‖) X‖ ≤ CR)
    (hRc : ContDiffOn ℝ ∞ (fun X : Assembly.Potentials.E3 => arrayPot X + 2 / ‖X‖) (Metric.ball 0 1))
    (hε : 0 < Scales.ε P) (ξ : NX) (hξ : ‖ξ.2‖ ≤ 9 * P.LT / 32) (k : ℕ) (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    ‖iteratedFDeriv ℝ k (Fo P) ξ‖ ≤ (2 * Cg + CR) * Scales.ε P * (P.LT ^ k)⁻¹ := by
  have hT := P.LT_pos
  have h2 := P.L2_pos
  have hL2 := P.L2_ge
  have hmem : Tr P ξ ∈ Metric.ball (0 : Assembly.Potentials.E3) 1 := by
    simp only [Metric.mem_ball, dist_zero_right, Tr_norm_apply]
    rw [div_lt_one hT]; linarith
  have hopen : IsOpen (Tr P ⁻¹' Metric.ball (0 : Assembly.Potentials.E3) 1) :=
    Metric.isOpen_ball.preimage (Tr P).continuous
  have h1 : ContDiffOn ℝ ∞ ((fun X : Assembly.Potentials.E3 => arrayPot X + 2 / ‖X‖) ∘ Tr P)
      (Tr P ⁻¹' Metric.ball 0 1) := hRc.comp_continuousLinearMap (Tr P)
  have hrat : ContDiffAt ℝ k ((fun X : Assembly.Potentials.E3 => arrayPot X + 2 / ‖X‖) ∘ Tr P) ξ :=
    (h1.contDiffAt (hopen.mem_nhds hmem)).of_le (by exact_mod_cast le_top)
  have hgl : ContDiff ℝ ∞ (greenR1 ∘ Tg P) := contDiff_greenR1.comp_continuousLinearMap (g := Tg P)
  have hgat : ContDiffAt ℝ k (greenR1 ∘ Tg P) ξ :=
    hgl.contDiffAt.of_le (by exact_mod_cast le_top)
  have hFo : Fo P = ((fun _ : NX => -2 * Scales.ε P *
      (Real.log (P.L2 / (2 * P.LT)) + Real.eulerMascheroniConstant)) +
      (2 * Scales.ε P) • (greenR1 ∘ Tg P)) +
      Scales.ε P • ((fun X : Assembly.Potentials.E3 => arrayPot X + 2 / ‖X‖) ∘ Tr P) := by
    funext ζ; simp [Fo, smul_eq_mul]
  have hq : (1 / P.LT) ^ k = (P.LT ^ k)⁻¹ := by rw [one_div, inv_pow]
  have hg : ‖iteratedFDeriv ℝ k (greenR1 ∘ Tg P) ξ‖ ≤ Cg * (1 / P.LT) ^ k := by
    refine (norm_iter_comp (Tg P) isOpen_univ contDiff_greenR1.contDiffOn (Set.mem_univ _) k).trans ?_
    refine mul_le_mul (hCg k hk6 _) ?_ (by positivity) hCg0
    refine (pow_le_pow_left₀ (norm_nonneg _) (Tg_norm_le P) k).trans ?_
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hT]
    nlinarith
  have hr : ‖iteratedFDeriv ℝ k ((fun X : Assembly.Potentials.E3 => arrayPot X + 2 / ‖X‖) ∘ Tr P) ξ‖ ≤
      CR * (1 / P.LT) ^ k := by
    refine (norm_iter_comp (Tr P) Metric.isOpen_ball hRc hmem k).trans ?_
    exact mul_le_mul (hCR k hk6 _ hmem) (pow_le_pow_left₀ (norm_nonneg _) (Tr_norm_le P) k)
      (by positivity) hCR0
  have hC : ContDiffAt ℝ k (fun _ : NX => -2 * Scales.ε P *
      (Real.log (P.L2 / (2 * P.LT)) + Real.eulerMascheroniConstant)) ξ := contDiffAt_const
  have hD : ContDiffAt ℝ k ((2 * Scales.ε P) • (greenR1 ∘ Tg P)) ξ := hgat.const_smul (2 * Scales.ε P)
  have hA : ContDiffAt ℝ k ((fun _ : NX => -2 * Scales.ε P *
      (Real.log (P.L2 / (2 * P.LT)) + Real.eulerMascheroniConstant)) +
      (2 * Scales.ε P) • (greenR1 ∘ Tg P)) ξ := hC.add hD
  have hB : ContDiffAt ℝ k (Scales.ε P • ((fun X : Assembly.Potentials.E3 => arrayPot X + 2 / ‖X‖) ∘ Tr P)) ξ :=
    hrat.const_smul (Scales.ε P)
  rw [hFo, iteratedFDeriv_add_apply hA hB,
    iteratedFDeriv_add_apply hC hD,
    iteratedFDeriv_const_of_ne (by omega), iteratedFDeriv_const_smul_apply hgat,
    iteratedFDeriv_const_smul_apply hrat]
  simp only [Pi.zero_apply, zero_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hε.le, ← hq]
  nlinarith [mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ 2 * Scales.ε P),
    mul_le_mul_of_nonneg_left hr hε.le]

/-! ### The conclusion of `hRegChart_jets` for one function, the own-family theorem and the split -/

/-- The conclusion of the lemma `hRegChart_jets` for one function `f` on `NX` (the potentials lemma, (ii),(iii)): smooth on
`{|X| < 3L_T/8}`, `|f| ≤ Cε log(1/ε)` and `‖D^k f‖ ≤ Cε L_T^{−k}`, `1 ≤ k ≤ 6`, on `{|u| ≤ L_T, |X| ≤ 9L_T/32}`. -/
def RegConcl (P : Params) (C : ℝ) (f : NX → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} ∧
    ∀ ξ : NX, ‖ξ.1‖ ≤ P.LT → ‖ξ.2‖ ≤ 9 * P.LT / 32 →
      |f ξ| ≤ C * Scales.ε P * Real.log (1 / Scales.ε P) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 6 → ‖iteratedFDeriv ℝ k f ξ‖ ≤ C * Scales.ε P * P.LT ^ (-(k : ℤ))

theorem RegConcl.mono (P : Params) (h23 : P.L2 = P.L3) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi)
    {C C' : ℝ} {f : NX → ℝ} (h : RegConcl P C f) (hC : C ≤ C') : RegConcl P C' f := by
  have hε := eps_pos P h23 hgs
  have hL := one_le_logeps P h23 hgs
  have hT := P.LT_pos
  refine ⟨h.1, fun ξ h1 h2 => ?_⟩
  obtain ⟨a, b⟩ := h.2 ξ h1 h2
  refine ⟨a.trans ?_, fun k hk1 hk6 => (b k hk1 hk6).trans ?_⟩
  · have : 0 ≤ Scales.ε P * Real.log (1 / Scales.ε P) := by positivity
    nlinarith
  · have : 0 < Scales.ε P * P.LT ^ (-(k : ℤ)) := by positivity
    nlinarith

/-- **P2a (own family).** The own-family part of `hRegChart_jets`: for `F = Fm`, `hRegChart = ownFn` has the jets
of `hRegChart_jets`. Proof: `ownFn = Fo` on the wide tube (`own_formula`), `Fo = c + 2ε·greenR1∘Tg + ε·R∘Tr`,
`greenR1_bound6`, `arrayPot_regular`, `norm_iter_comp`. Behaviour at `X = 0` (Lean's `2/|0| = 0`): consistent with the
continuous extension, because `arrayPot_regular` is stated with Lean's value of `2/‖X‖` and `hσ_eq_reg_all` holds on the
plane. -/
theorem own_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm : Fam) (n₀ : Construction.E3),
    RegConcl P C (ownFn P Fm n₀) := by
  obtain ⟨CR, hRc, hRb⟩ := arrayPot_regular
  obtain ⟨Cg, hCg0, hCg⟩ := PotAux1.greenR1_bound6
  have hCR : ∀ k ≤ 6, ∀ X ∈ Metric.ball (0 : Assembly.Potentials.E3) 1,
      ‖iteratedFDeriv ℝ k (fun X : Assembly.Potentials.E3 => arrayPot X + 2 / ‖X‖) X‖ ≤ |CR| :=
    fun k hk X hX => (hRb k hk X hX).trans (le_abs_self _)
  refine ⟨5 + 2 * Cg + |CR|, by positivity, ?_⟩
  intro P h23 hgs Fm n₀
  have hε := eps_pos P h23 hgs
  have hL := one_le_logeps P h23 hgs
  obtain ⟨hlog1, hlog0⟩ := log_ratio_le P h23 hgs
  have hT := P.LT_pos
  refine ⟨(Fo_contDiffOn P).congr (fun ξ hξ => ownFn_eq_Fo P h23 Fm n₀ ξ hξ), ?_⟩
  intro ξ _ hξ
  have hU : ‖ξ.2‖ < 3 * P.LT / 8 := by linarith
  refine ⟨?_, fun k hk1 hk6 => ?_⟩
  · rw [ownFn_eq_Fo P h23 Fm n₀ ξ hU]
    have hmem : Tr P ξ ∈ Metric.ball (0 : Assembly.Potentials.E3) 1 := by
      simp only [Metric.mem_ball, dist_zero_right, Tr_norm_apply]
      rw [div_lt_one hT]; linarith
    have hg : |greenR1 (Tg P ξ)| ≤ Cg := by
      have := hCg 0 (by norm_num) (Tg P ξ)
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    have hR : |arrayPot (Tr P ξ) + 2 / ‖Tr P ξ‖| ≤ |CR| := by
      have := hCR 0 (by norm_num) _ hmem
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    have hγ0 := Real.one_half_lt_eulerMascheroniConstant
    have hγ1 := Real.eulerMascheroniConstant_lt_two_thirds
    set L := Real.log (1 / Scales.ε P) with hLdef
    set a := Real.log (P.L2 / (2 * P.LT)) with hadef
    set g := greenR1 (Tg P ξ) with hgdef
    set R := arrayPot (Tr P ξ) + 2 / ‖Tr P ξ‖ with hRdef
    have hFoe : Fo P ξ = -(2 * Scales.ε P * (a + Real.eulerMascheroniConstant)) +
        2 * Scales.ε P * g + Scales.ε P * R := by
      simp only [Fo]; ring
    rw [hFoe]
    have e1 : |-(2 * Scales.ε P * (a + Real.eulerMascheroniConstant))| ≤ 2 * Scales.ε P * (L + 1) := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      have : a + Real.eulerMascheroniConstant ≤ L + 1 := by linarith
      nlinarith
    have e2 : |2 * Scales.ε P * g| ≤ 2 * Scales.ε P * Cg := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hg (by positivity)
    have e3 : |Scales.ε P * R| ≤ Scales.ε P * |CR| := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left hR hε.le
    have tri := abs_add_three (-(2 * Scales.ε P * (a + Real.eulerMascheroniConstant)))
      (2 * Scales.ε P * g) (Scales.ε P * R)
    have ha : 0 ≤ Scales.ε P * (L - 1) := mul_nonneg hε.le (by linarith)
    have hb : 0 ≤ Scales.ε P * (L - 1) * Cg := mul_nonneg ha hCg0
    have hc : 0 ≤ Scales.ε P * (L - 1) * |CR| := mul_nonneg ha (abs_nonneg _)
    nlinarith
  · have hev : ownFn P Fm n₀ =ᶠ[nhds ξ] Fo P := by
      have : {ζ : NX | ‖ζ.2‖ < 3 * P.LT / 8} ∈ nhds ξ :=
        (isOpen_lt (continuous_snd.norm) continuous_const).mem_nhds hU
      filter_upwards [this] with ζ hζ using ownFn_eq_Fo P h23 Fm n₀ ζ hζ
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]
    have hj := Fo_jets P Cg |CR| hCg0 (abs_nonneg _) hCg hCR (hRc.of_le le_top) hε ξ hξ k hk1 hk6
    refine hj.trans ?_
    rw [zpow_neg, zpow_natCast]
    have : 0 ≤ Scales.ε P * (P.LT ^ k)⁻¹ := by positivity
    nlinarith

/-- **The other-family statement (P2b).** For `F ≠ Fm`, the potential `h_F` along the chart `Ψ̂` of the
base plane of `Fm` has the jets of `hRegChart_jets`, with no monopole term. -/
def HRegOtherStmt : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 → P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi →
    ∀ (Fm F : Fam), F ≠ Fm → ∀ (n₀ : Construction.E3),
    RegConcl P C (fun ξ : NX => EinsteinSmallDiameter.Approx.hF P F (toE6.symm (psiHat P Fm n₀ ξ)))

/-- **Split.** `hRegChart_jets` follows from the own-family theorem `own_jets` and `HRegOtherStmt`. The conclusion is the
statement of `hRegChart_jets` with `hRegChart` unfolded (`hRegChart P Fm F n₀` is definitionally the function below), so
the lemma is closed by `exact hRegChart_jets_split h` once `h : HRegOtherStmt`. -/
theorem hRegChart_jets_split (h : HRegOtherStmt) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm F : Fam) (n₀ : Construction.E3),
    ContDiffOn ℝ ∞ (fun ξ : NX => EinsteinSmallDiameter.Approx.hF P F (toE6.symm (psiHat P Fm n₀ ξ)) +
        (if F = Fm then 2 * P.gs / ‖ξ.2‖ else 0)) {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} ∧
    ∀ ξ : NX, ‖ξ.1‖ ≤ P.LT → ‖ξ.2‖ ≤ 9 * P.LT / 32 →
      |EinsteinSmallDiameter.Approx.hF P F (toE6.symm (psiHat P Fm n₀ ξ)) +
          (if F = Fm then 2 * P.gs / ‖ξ.2‖ else 0)| ≤ C * Scales.ε P * Real.log (1 / Scales.ε P) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 6 → ‖iteratedFDeriv ℝ k (fun ξ : NX =>
          EinsteinSmallDiameter.Approx.hF P F (toE6.symm (psiHat P Fm n₀ ξ)) +
            (if F = Fm then 2 * P.gs / ‖ξ.2‖ else 0)) ξ‖ ≤ C * Scales.ε P * P.LT ^ (-(k : ℤ)) := by
  obtain ⟨C1, hC1, h1⟩ := own_jets
  obtain ⟨C2, hC2, h2⟩ := h
  refine ⟨max C1 C2, le_max_of_le_left hC1, fun P h23 hgs Fm F n₀ => ?_⟩
  change RegConcl P (max C1 C2) (fun ξ : NX =>
    EinsteinSmallDiameter.Approx.hF P F (toE6.symm (psiHat P Fm n₀ ξ)) + (if F = Fm then 2 * P.gs / ‖ξ.2‖ else 0))
  by_cases hF : F = Fm
  · subst hF
    have e : (fun ξ : NX => EinsteinSmallDiameter.Approx.hF P F (toE6.symm (psiHat P F n₀ ξ)) +
        (if F = F then 2 * P.gs / ‖ξ.2‖ else 0)) = ownFn P F n₀ := by
      funext ξ; simp [ownFn]
    rw [e]
    exact (h1 P h23 hgs F n₀).mono P h23 hgs (le_max_left C1 C2)
  · have e : (fun ξ : NX => EinsteinSmallDiameter.Approx.hF P F (toE6.symm (psiHat P Fm n₀ ξ)) +
        (if F = Fm then 2 * P.gs / ‖ξ.2‖ else 0)) =
        fun ξ : NX => EinsteinSmallDiameter.Approx.hF P F (toE6.symm (psiHat P Fm n₀ ξ)) := by
      funext ξ; simp [hF]
    rw [e]
    exact (h2 P h23 hgs Fm F hF n₀).mono P h23 hgs (le_max_right C1 C2)

end EinsteinSmallDiameter.Approx.GaugeExtX.PotAux2a
