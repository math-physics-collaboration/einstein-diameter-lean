import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN5g
import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN5m

/-!
# `arrN_theta`, part h: proof of the near-plane curvature bound `n5_FF_near'`

Assembly (statement and mathematics: `AtlasModelsArrNearAuxN5n.lean`): translation to the base plane (`AuxN5e`), the
formula `FF ∘ Ψ̂ = Σ (frameCoef − 2g_s n5Mono)e^{ab}` (`AuxN5f`) with the jets of `frameCoef ∘ Ψ̂` (`frameCoef_jets`) and of
`n5Mono` (`AuxN5m`), the transition `κ = Ψ̂⁻¹ ∘ abxBase` (`AuxN5g`), and Faà di Bruno after rescaling the chart variable of
`Ψ̂` by `ρ` (`norm_iteratedFDerivWithin_comp_le`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN5

open Construction Construction.PrequantumCert Existence Nil Curv RminLip BulkTorsion ChartNorm EndDefs GaugeExtX
open GaugeExtX.JFAux GaugeExtX.CoefAux2a Curv.CD

variable {Is : ℕ → ConstructionInput}

theorem n5h_rmin_cont (P : Params) (ρ : ℝ) (u : E6) :
    Continuous fun q : E7 => rmin P.L2 P.L3 P.LT (toE6.symm (abxBase P ρ u q)) :=
  (continuous_rmin P.L2_pos P.L3_pos P.LT_pos).comp
    (continuous_toE6_symm.comp (abx_base_contDiff P ρ u).continuous)

theorem n5_mono_contDiffOn (P : Params) (Fm : Fam) (a b : Fin 6) :
    ContDiffOn ℝ ∞ (n5Mono P Fm a b) {X | X ≠ 0} := by
  have hfun : n5Mono P Fm a b = fun Y => ∑ i : Fin 3, n5hX i Y * n5cZ Fm a b i (Scales.mt P • Y) := by
    funext Y; exact n5_mono_sum P Fm a b Y
  rw [hfun]
  exact ContDiffOn.sum fun i _ => (n5_hX_contDiffOn i).mul
    ((n5_cZ_contDiff Fm a b i).comp (contDiff_const_smul _)).contDiffOn

/-- Jets of `ξ ↦ f(ξ.2)` are bounded by those of `f` (on the open set `{X ≠ 0}`). -/
theorem n5_snd_jets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E3 → F)
    (hf : ContDiffOn ℝ ∞ f {X | X ≠ 0}) (k : ℕ) (ξ : NX) (hξ : ξ.2 ≠ 0) :
    ‖iteratedFDeriv ℝ k (fun ξ : NX => f ξ.2) ξ‖ ≤ ‖iteratedFDeriv ℝ k f ξ.2‖ := by
  have hs : IsOpen {X : E3 | X ≠ 0} := isOpen_ne
  set g : NX →L[ℝ] E3 := ContinuousLinearMap.snd ℝ E3 E3 with hg
  have hs' : IsOpen (g ⁻¹' {X : E3 | X ≠ 0}) := hs.preimage g.continuous
  have hx : g ξ ∈ {X : E3 | X ≠ 0} := hξ
  have e := g.iteratedFDerivWithin_comp_right (i := k) hf hs.uniqueDiffOn hs'.uniqueDiffOn hx
    (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen k hs' hx, iteratedFDerivWithin_of_isOpen k hs hx] at e
  have e2 : (fun ξ : NX => f ξ.2) = f ∘ g := rfl
  rw [e2, e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hgn : ‖g‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ E3 E3
  have : ∏ _i : Fin k, ‖g‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hgn
  calc ‖iteratedFDeriv ℝ k f (g ξ)‖ * ∏ _i : Fin k, ‖g‖ ≤ ‖iteratedFDeriv ℝ k f (g ξ)‖ * 1 := by gcongr
    _ = _ := by rw [mul_one]; rfl

/-- Jets of `ξ ↦ φ(ξ) • e` for a fixed form `e`. -/
theorem n5_smul_const_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E → ℝ) (e : Alt 2)
    (k : ℕ) (ξ : E) (hφ : ContDiffAt ℝ k φ ξ) :
    ‖iteratedFDeriv ℝ k (fun ξ => φ ξ • e) ξ‖ ≤ ‖iteratedFDeriv ℝ k φ ξ‖ * ‖e‖ := by
  set L : ℝ →L[ℝ] Alt 2 := (ContinuousLinearMap.id ℝ ℝ).smulRight e with hL
  have e1 : (fun ξ => φ ξ • e) = L ∘ φ := by funext ξ; simp [hL]
  rw [e1, L.iteratedFDeriv_comp_left hφ le_rfl]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  have hLn : ‖L‖ ≤ ‖e‖ := by
    rw [hL, ContinuousLinearMap.norm_smulRight_apply]
    have : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg e]
  rw [mul_comm]
  gcongr

theorem n5_mt_LT (P : Params) : Scales.mt P * P.LT ≤ 1 / 32 := by
  have h2 := P.L2_ge
  have h3 := P.L3_ge
  have hT := P.LT_pos
  have hm : Scales.mt P = P.LT / (2 * P.L2 * P.L3) := rfl
  rw [hm, div_mul_eq_mul_div, div_le_iff₀ (by have := P.L2_pos; have := P.L3_pos; positivity)]
  nlinarith [mul_le_mul h2 h3 (by positivity) (by linarith)]

/-- Arithmetic of the rescaled jets of `G`. -/
theorem n5_arith2 (Se Cfc Cm m g LT ρ X : ℝ) (i : ℕ) (hi : i ≤ 3) (hSe : 0 ≤ Se) (hCfc : 0 ≤ Cfc) (hCm : 0 ≤ Cm)
    (hm : 0 ≤ m) (hg : 0 ≤ g) (hLT : 0 < LT) (hρ : 0 < ρ) (hX : 0 < X) (hXlo : ρ / 64 ≤ X) (hρLT : ρ < 4 * LT) :
    Se * (Cfc * m * LT ^ (-(i : ℤ)) + 2 * g * (Cm * (X ^ (i + 2))⁻¹)) * ρ ^ i ≤
      Se * (64 * Cfc * m + 2 * 64 ^ 5 * Cm * g / ρ ^ 2) := by
  rw [zpow_neg, zpow_natCast]
  have h1 : (LT ^ i)⁻¹ * ρ ^ i ≤ 64 := by
    rw [← inv_pow, ← mul_pow]
    have : LT⁻¹ * ρ ≤ 4 := by rw [inv_mul_le_iff₀ hLT]; linarith
    calc (LT⁻¹ * ρ) ^ i ≤ 4 ^ i := pow_le_pow_left₀ (by positivity) this i
      _ ≤ 4 ^ 3 := pow_le_pow_right₀ (by norm_num) hi
      _ = 64 := by norm_num
  have h2 : (X ^ (i + 2))⁻¹ * ρ ^ i ≤ 64 ^ 5 / ρ ^ 2 := by
    have hXi : X⁻¹ ≤ 64 / ρ := by
      have h := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ρ / 64) hXlo
      rw [one_div, one_div, inv_div] at h
      exact h
    have e : (X ^ (i + 2))⁻¹ * ρ ^ i = (X⁻¹ * ρ) ^ i * (X⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow, inv_pow, pow_add]; field_simp
    rw [e]
    have hb : X⁻¹ * ρ ≤ 64 := by
      calc X⁻¹ * ρ ≤ 64 / ρ * ρ := by gcongr
        _ = 64 := by field_simp
    have h3 : (X⁻¹ * ρ) ^ i ≤ 64 ^ 3 := (pow_le_pow_left₀ (by positivity) hb i).trans
      (pow_le_pow_right₀ (by norm_num) hi)
    have h4 : (X⁻¹) ^ 2 ≤ (64 / ρ) ^ 2 := pow_le_pow_left₀ (by positivity) hXi 2
    calc (X⁻¹ * ρ) ^ i * (X⁻¹) ^ 2 ≤ 64 ^ 3 * (64 / ρ) ^ 2 := by gcongr
      _ = 64 ^ 5 / ρ ^ 2 := by rw [div_pow]; ring
  have e : Se * (Cfc * m * (LT ^ i)⁻¹ + 2 * g * (Cm * (X ^ (i + 2))⁻¹)) * ρ ^ i =
      Se * (Cfc * m * ((LT ^ i)⁻¹ * ρ ^ i) + 2 * g * Cm * ((X ^ (i + 2))⁻¹ * ρ ^ i)) := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hSe
  calc Cfc * m * ((LT ^ i)⁻¹ * ρ ^ i) + 2 * g * Cm * ((X ^ (i + 2))⁻¹ * ρ ^ i) ≤
      Cfc * m * 64 + 2 * g * Cm * (64 ^ 5 / ρ ^ 2) := by gcongr
    _ = 64 * Cfc * m + 2 * 64 ^ 5 * Cm * g / ρ ^ 2 := by ring

set_option maxHeartbeats 3200000 in
/-- **The near-plane curvature bound** (statement of `n5_FF_near`). -/
theorem n5_FF_near' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (K : ℝ) (N₀ : ℕ), 0 ≤ K ∧ ∀ N : ℕ, N₀ ≤ N → ∀ ρ : ℝ, 0 < ρ → Scales.mt (Is N).P * ρ ≤ 1 / 4 →
      ∀ (u : E6) (q : E7), ‖q‖ < 1 →
      (Is N).P.R < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (toE6.symm (abxBase (Is N).P ρ u q)) →
      ρ / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (toE6.symm (abxBase (Is N).P ρ u q)) →
      rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (toE6.symm (abxBase (Is N).P ρ u q)) < (Is N).P.LT / 16 →
      ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun q => FF (Is N) (abxBase (Is N).P ρ u q)) q‖ ≤
        K * (Scales.mt (Is N).P + (Is N).P.gs / ρ ^ 2) := by
  obtain ⟨Cfc, hCfc0, hfc⟩ := frameCoef_jets
  obtain ⟨Cm, hCm0, hmono⟩ := n5_mono_jets
  obtain ⟨Cκ, hCκ0, hκj⟩ := n5_kappa_jets
  set Se : ℝ := ∑ a : Fin 6, ∑ b : Fin 6, ‖e2s a.succ b.succ‖ with hSe
  have hSe0 : 0 ≤ Se := by positivity
  set Dκ : ℝ := max Cκ 1 with hDκ
  have hDκ1 : 1 ≤ Dκ := le_max_right _ _
  refine ⟨6 * Dκ ^ 3 * (Se * (64 * Cfc + 2 * 64 ^ 5 * Cm)), 0, by positivity, ?_⟩
  intro N _ ρ hρ hmρ u q hq hR hρr hnear j hj
  set I := Is N with hIdef
  set P := I.P with hP
  have h23 : P.L2 = P.L3 := hI.L2_eq_L3 N
  have hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi := hI.gs_eq N
  obtain ⟨α, β, ω₂₄, ω₃₅, h24, h35, hα, hβ, hFeq⟩ := (hF N).curv
  have hab : CurvAB I α β := ⟨ω₂₄, ω₃₅, h24, h35, hα, hβ, hFeq⟩
  have hm := abx_mt_nonneg P
  have hLT := P.LT_pos
  have hmLT := n5_mt_LT P
  have hgs0 := P.gs_pos
  set y₀ := toE6.symm (abxBase P ρ u q) with hy₀
  -- the nearest plane and the lattice translation
  obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt hnear
  obtain ⟨γ, hγ, hγp⟩ := n5_plane_to_base P p
  set Fm := p.F with hFm
  set u' : E6 := toE6 (γ * toE6.symm u) with hu'
  have hbase' : ∀ q', abxBase P ρ u' q' = toE6 (γ * toE6.symm (abxBase P ρ u q')) := fun q' =>
    n5_abxBase_mul P ρ u γ q'
  -- step 1: the functions agree near `q`
  have hev : (fun q' => FF I (abxBase P ρ u q')) =ᶠ[𝓝 q] fun q' => FF I (abxBase P ρ u' q') := by
    have hopen : IsOpen {q' : E7 | P.R < rmin P.L2 P.L3 P.LT (toE6.symm (abxBase P ρ u q'))} :=
      isOpen_lt continuous_const (n5h_rmin_cont P ρ u)
    filter_upwards [hopen.mem_nhds hR] with q' hq'
    rw [hbase', n5_FF_transl I (hF N) h23 hγ _ hq']
    simp
  rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
  -- step 2: the chart of the base plane centred at the translated point
  set w₁ := psiE Fm (abxBase P ρ u' q) with hw₁
  set n₀ : E3 := WithLp.toLp 2 ![w₁ 0, w₁ 1, w₁ 2] with hn₀
  set κ : E7 → NX := fun q' => n5psiInv P Fm n₀ (abxBase P ρ u' q') with hκ
  set G : NX → Alt 2 := fun ξ => FF I (psiHat P Fm n₀ ξ) with hG
  have hGκ : (fun q' => FF I (abxBase P ρ u' q')) = G ∘ κ := by
    funext q'; simp only [hG, hκ, Function.comp, n5_psiHat_psiInv]
  rw [hGκ]
  set ξ₀ := κ q with hξ₀
  have hξ₀1 : ξ₀.1 = 0 := by
    show (n5psiInv P Fm n₀ (abxBase P ρ u' q)).1 = 0
    simp only [n5psiInv]
    ext i; fin_cases i <;> simp [hn₀, hw₁]
  -- the transverse coordinate of `ξ₀` is the distance to the plane
  have hy₁ : toE6.symm (psiHat P Fm n₀ ξ₀) = γ * y₀ := by
    rw [hξ₀, hκ]; simp only [n5_psiHat_psiInv, hbase', Equiv.symm_apply_apply, hy₀]
  have hX₀ : ‖ξ₀.2‖ = rPlane P.L2 P.L3 P.LT p y₀ := by
    rw [← hγp y₀, ← hy₁, toE6_symm_psiHat]
    exact (npd_rPlane_chartF P Fm _ _).symm
  have hrminle : rmin P.L2 P.L3 P.LT y₀ ≤ rPlane P.L2 P.L3 P.LT p y₀ := rmin_le_rPlane _ _ _ p y₀
  have hX₀lo : ρ / 64 ≤ ‖ξ₀.2‖ := by rw [hX₀]; linarith
  have hX₀hi : ‖ξ₀.2‖ < P.LT / 16 := by rw [hX₀]; exact hp
  have hX₀pos : 0 < ‖ξ₀.2‖ := lt_of_lt_of_le (by positivity) hX₀lo
  have hX₀ne : ξ₀.2 ≠ 0 := norm_pos_iff.1 hX₀pos
  have hξ₀n : ‖ξ₀‖ = ‖ξ₀.2‖ := by
    rw [Prod.norm_def, hξ₀1, norm_zero]; exact max_eq_right (norm_nonneg _)
  have hρLT : ρ < 4 * P.LT := by linarith
  -- step 3: the set where the formula for `G` holds
  have hrmin₁ : P.R < rmin P.L2 P.L3 P.LT (toE6.symm (psiHat P Fm n₀ ξ₀)) := by
    rw [hy₁]
    have := rmin_Pihat (L2 := P.L2) (L3 := P.L3) (LT := P.LT) (n5_L_mem hγ) y₀
    simp only [L_apply] at this
    rw [this]; exact hR
  set V : Set NX := {ξ | 0 < ‖ξ.2‖} ∩ ({ξ | ‖ξ.2‖ < 3 * P.LT / 8} ∩
    {ξ | P.R < rmin P.L2 P.L3 P.LT (toE6.symm (psiHat P Fm n₀ ξ))}) with hV
  have hVo : IsOpen V := by
    have hc2 : Continuous fun ξ : NX => ‖ξ.2‖ := continuous_norm.comp continuous_snd
    have hcr : Continuous fun ξ : NX => rmin P.L2 P.L3 P.LT (toE6.symm (psiHat P Fm n₀ ξ)) :=
      (continuous_rmin P.L2_pos P.L3_pos P.LT_pos).comp (continuous_toE6_symm.comp (contDiff_psiHat P Fm n₀).continuous)
    exact (isOpen_lt continuous_const hc2).inter ((isOpen_lt hc2 continuous_const).inter (isOpen_lt continuous_const hcr))
  have hξ₀V : ξ₀ ∈ V := ⟨hX₀pos, by show ‖ξ₀.2‖ < 3 * P.LT / 8; linarith, hrmin₁⟩
  set Gf : NX → Alt 2 := fun ξ => ∑ a : Fin 6, ∑ b : Fin 6, if a < b then
      (frameCoef P Fm α β a b (psiHat P Fm n₀ ξ) - 2 * P.gs * n5Mono P Fm a b ξ.2) • e2s a.succ b.succ else 0
    with hGf
  have hGeq : ∀ ξ ∈ V, G ξ = Gf ξ := fun ξ hξ =>
    n5_FF_psiHat I h23 α β hab Fm n₀ ξ hξ.1 hξ.2.1 hξ.2.2
  have hGsm : ContDiffOn ℝ ∞ G V := by
    intro ξ hξ
    have hpos : psiHat P Fm n₀ ξ ∈ posSet P := by
      show 0 < rmin _ _ _ (toE6.symm (psiHat P Fm n₀ ξ))
      exact lt_trans P.R_pos hξ.2.2
    exact ((FF_smooth I (hF N) h23 _ hpos).comp ξ (contDiff_psiHat P Fm n₀).contDiffAt).contDiffWithinAt
  -- step 4: jets of `G` at `ξ₀`
  have hfcj := hfc P h23 hgs α β hα hβ Fm n₀
  have hc1 : ∀ (a b : Fin 6) (i : ℕ), ContDiffAt ℝ i (fun ξ => frameCoef P Fm α β a b (psiHat P Fm n₀ ξ)) ξ₀ :=
    fun a b i => (((hfcj a b).1.contDiffAt ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
      (show ‖ξ₀.2‖ < 3 * P.LT / 8 by linarith)))).of_le (by exact_mod_cast le_top)
  have hc2 : ∀ (a b : Fin 6) (i : ℕ), ContDiffAt ℝ i (fun ξ : NX => n5Mono P Fm a b ξ.2) ξ₀ :=
    fun a b i => (((n5_mono_contDiffOn P Fm a b).contDiffAt (isOpen_ne.mem_nhds hX₀ne)).comp ξ₀
      contDiff_snd.contDiffAt).of_le (by exact_mod_cast le_top)
  have hc3 : ∀ (a b : Fin 6) (i : ℕ), ContDiffAt ℝ i (fun ξ : NX => 2 * P.gs * n5Mono P Fm a b ξ.2) ξ₀ :=
    fun a b i => contDiffAt_const.mul (hc2 a b i)
  have hcd : ∀ (a b : Fin 6) (i : ℕ), ContDiffAt ℝ i (fun ξ => if a < b then
      (frameCoef P Fm α β a b (psiHat P Fm n₀ ξ) - 2 * P.gs * n5Mono P Fm a b ξ.2) • e2s a.succ b.succ
        else (0 : Alt 2)) ξ₀ := by
    intro a b i
    by_cases hab' : a < b
    · simp only [hab', if_true]; exact ((hc1 a b i).sub (hc3 a b i)).smul contDiffAt_const
    · simp only [hab', if_false]; exact contDiffAt_const
  set Bi : ℕ → ℝ := fun i => Cfc * Scales.mt P * P.LT ^ (-(i : ℤ)) + 2 * P.gs * (Cm * (‖ξ₀.2‖ ^ (i + 2))⁻¹)
    with hBi
  have hBi0 : ∀ i, 0 ≤ Bi i := fun i => by simp only [hBi]; positivity
  have hterm : ∀ (a b : Fin 6) (i : ℕ), i ≤ 3 → ‖iteratedFDeriv ℝ i (fun ξ => if a < b then
      (frameCoef P Fm α β a b (psiHat P Fm n₀ ξ) - 2 * P.gs * n5Mono P Fm a b ξ.2) • e2s a.succ b.succ
        else (0 : Alt 2)) ξ₀‖ ≤ ‖e2s a.succ b.succ‖ * Bi i := by
    intro a b i hi
    by_cases hab' : a < b
    · simp only [hab', if_true]
      refine (n5_smul_const_jets _ _ i ξ₀ ((hc1 a b i).sub (hc3 a b i))).trans ?_
      rw [mul_comm ‖iteratedFDeriv ℝ i _ ξ₀‖ ‖e2s a.succ b.succ‖]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      simp only [hBi]
      rw [show (fun ξ => frameCoef P Fm α β a b (psiHat P Fm n₀ ξ) - 2 * P.gs * n5Mono P Fm a b ξ.2) =
          (fun ξ => frameCoef P Fm α β a b (psiHat P Fm n₀ ξ)) - (fun ξ : NX => 2 * P.gs * n5Mono P Fm a b ξ.2)
          from rfl, iteratedFDeriv_sub_apply (hc1 a b i) (hc3 a b i)]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact (hfcj a b).2 i (by omega) ξ₀ (by rw [hξ₀1, norm_zero]; linarith) (by linarith)
      · have e : (fun ξ : NX => 2 * P.gs * n5Mono P Fm a b ξ.2) = fun ξ => (2 * P.gs) • n5Mono P Fm a b ξ.2 := by
          funext ξ; rw [smul_eq_mul]
        rw [e, iteratedFDeriv_const_smul_apply' (hc2 a b i), norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        gcongr
        refine (n5_snd_jets (n5Mono P Fm a b) (n5_mono_contDiffOn P Fm a b) i ξ₀ hX₀ne).trans ?_
        exact hmono P Fm a b i hi ξ₀.2 hX₀ne (by nlinarith) hm
    · simp only [hab', if_false]
      rw [iteratedFDeriv_fun_zero]
      simp only [Pi.zero_apply, norm_zero]
      exact mul_nonneg (norm_nonneg _) (hBi0 i)
  have hGj : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i G ξ₀‖ ≤ Se * Bi i := by
    intro i hi
    have hevG : G =ᶠ[𝓝 ξ₀] Gf := by
      filter_upwards [hVo.mem_nhds hξ₀V] with ξ hξ using hGeq ξ hξ
    rw [(hevG.iteratedFDeriv ℝ i).self_of_nhds, hGf]
    rw [iteratedFDeriv_fun_sum_apply (fun a _ => ContDiffAt.sum fun b _ => hcd a b i)]
    refine (norm_sum_le _ _).trans ?_
    rw [hSe, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [iteratedFDeriv_fun_sum_apply (fun b _ => hcd a b i)]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun b _ => hterm a b i hi
  -- step 5: jets of `κ`
  have hκc : ContDiff ℝ ∞ κ := (n5_psiInv_contDiff P Fm n₀).comp (abx_base_contDiff P ρ u')
  set U : Set E7 := {q' | ‖q'‖ < 1} ∩ {q' | ‖κ q'‖ < 2 * P.LT} with hU
  have hUo : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_norm.comp hκc.continuous) continuous_const)
  have hqU : q ∈ U := ⟨hq, by show ‖κ q‖ < 2 * P.LT; rw [← hξ₀, hξ₀n]; linarith⟩
  have hκb : ∀ q' ∈ U, Scales.mt P * ‖n5psiInv P Fm n₀ (abxBase P ρ u' q')‖ ≤ 1 / 4 := by
    intro q' hq'
    have h1 : ‖κ q'‖ < 2 * P.LT := hq'.2
    have : Scales.mt P * ‖κ q'‖ ≤ Scales.mt P * (2 * P.LT) := by gcongr
    show Scales.mt P * ‖κ q'‖ ≤ 1 / 4
    nlinarith
  have hκjU := hκj P Fm n₀ ρ u' U hρ hmρ hUo (fun q' hq' => hq'.1.le) hκb
  -- step 6: Faà di Bruno after rescaling by `ρ`
  set g : NX → Alt 2 := fun ζ => G (ρ • ζ) with hgdef
  set f : E7 → NX := fun q' => ρ⁻¹ • κ q' with hfdef
  have hgf : G ∘ κ = g ∘ f := by
    funext q'; simp only [Function.comp, hgdef, hfdef, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  rw [hgf]
  set tt : Set NX := {ζ | ρ • ζ ∈ V} with htt
  have htto : IsOpen tt := hVo.preimage (continuous_const_smul ρ)
  set s : Set E7 := U ∩ {q' | κ q' ∈ V} with hs
  have hso : IsOpen s := hUo.inter (hVo.preimage hκc.continuous)
  have hqs : q ∈ s := ⟨hqU, hξ₀V⟩
  have hgc : ContDiffOn ℝ ∞ g tt := hGsm.comp (contDiff_const_smul ρ).contDiffOn (fun ζ hζ => hζ)
  have hfc : ContDiffOn ℝ ∞ f s := (hκc.const_smul ρ⁻¹).contDiffOn
  have hst : MapsTo f s tt := by
    intro q' hq'
    show ρ • (ρ⁻¹ • κ q') ∈ V
    rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]; exact hq'.2
  have hfq : ρ • f q = ξ₀ := by
    show ρ • (ρ⁻¹ • κ q) = κ q
    rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  set Cg : ℝ := Se * (64 * Cfc * Scales.mt P + 2 * 64 ^ 5 * Cm * P.gs / ρ ^ 2) with hCg
  have hC : ∀ i, i ≤ j → ‖iteratedFDerivWithin ℝ i g tt (f q)‖ ≤ Cg := by
    intro i hi
    have hftt : f q ∈ tt := hst hqs
    rw [iteratedFDerivWithin_of_isOpen i htto hftt]
    refine (n5_iter_smul G hρ.ne' i (f q)).trans ?_
    rw [hfq, abs_of_pos hρ]
    refine (mul_le_mul_of_nonneg_right (hGj i (by omega)) (by positivity)).trans ?_
    simp only [hBi, hCg]
    exact n5_arith2 Se Cfc Cm (Scales.mt P) P.gs P.LT ρ ‖ξ₀.2‖ i (by omega) hSe0 hCfc0 hCm0 hm hgs0.le hLT hρ
      hX₀pos hX₀lo hρLT
  have hD : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDerivWithin ℝ i f s q‖ ≤ Dκ ^ i := by
    intro i hi1 hij
    rw [iteratedFDerivWithin_of_isOpen i hso hqs, hfdef,
      iteratedFDeriv_const_smul_apply' (hκc.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ)]
    have h1 := hκjU i hi1 (by omega) q hqU
    calc ρ⁻¹ * ‖iteratedFDeriv ℝ i κ q‖ ≤ ρ⁻¹ * (Cκ * ρ) := by gcongr
      _ = Cκ := by field_simp
      _ ≤ Dκ := le_max_left _ _
      _ ≤ Dκ ^ i := le_self_pow₀ hDκ1 (by omega)
  have hFdB := norm_iteratedFDerivWithin_comp_le hgc hfc (n := j) (by exact_mod_cast le_top) htto.uniqueDiffOn
    hso.uniqueDiffOn hst hqs hC hD
  rw [iteratedFDerivWithin_of_isOpen j hso hqs] at hFdB
  refine hFdB.trans ?_
  have hj! : (j.factorial : ℝ) ≤ 6 := by
    have : j.factorial ≤ 6 := (Nat.factorial_le hj).trans (by decide)
    exact_mod_cast this
  have hDj : Dκ ^ j ≤ Dκ ^ 3 := pow_le_pow_right₀ hDκ1 hj
  have hCg0 : 0 ≤ Cg := by simp only [hCg]; positivity
  have hCgle : Cg ≤ Se * (64 * Cfc + 2 * 64 ^ 5 * Cm) * (Scales.mt P + P.gs / ρ ^ 2) := by
    simp only [hCg]
    have : 64 * Cfc * Scales.mt P + 2 * 64 ^ 5 * Cm * P.gs / ρ ^ 2 ≤
        (64 * Cfc + 2 * 64 ^ 5 * Cm) * (Scales.mt P + P.gs / ρ ^ 2) := by
      have h1 : 0 ≤ 64 * Cfc * (P.gs / ρ ^ 2) := by positivity
      have h2 : 0 ≤ 2 * 64 ^ 5 * Cm * Scales.mt P := by positivity
      have e : 2 * 64 ^ 5 * Cm * P.gs / ρ ^ 2 = 2 * 64 ^ 5 * Cm * (P.gs / ρ ^ 2) := by ring
      rw [e]; nlinarith
    calc Se * (64 * Cfc * Scales.mt P + 2 * 64 ^ 5 * Cm * P.gs / ρ ^ 2) ≤
        Se * ((64 * Cfc + 2 * 64 ^ 5 * Cm) * (Scales.mt P + P.gs / ρ ^ 2)) := by gcongr
      _ = _ := by ring
  have hpos : 0 ≤ Se * (64 * Cfc + 2 * 64 ^ 5 * Cm) * (Scales.mt P + P.gs / ρ ^ 2) := by positivity
  calc (j.factorial : ℝ) * Cg * Dκ ^ j ≤ 6 * Cg * Dκ ^ 3 := by gcongr
    _ ≤ 6 * (Se * (64 * Cfc + 2 * 64 ^ 5 * Cm) * (Scales.mt P + P.gs / ρ ^ 2)) * Dκ ^ 3 := by gcongr
    _ = 6 * Dκ ^ 3 * (Se * (64 * Cfc + 2 * 64 ^ 5 * Cm)) * (Scales.mt P + P.gs / ρ ^ 2) := by ring

end ArrNearN5
end Approx
end EinsteinSmallDiameter
