import EinsteinSmallDiameter.Existence.ChartSystemAuxNat2
import EinsteinSmallDiameter.Existence.SpacesLeavesAux2
import EinsteinSmallDiameter.Existence.WeightedNorm

/-!
# Helpers of `BlowupEquation.lean` (3): pointwise comparison of readings

`be_norm_reading_le_formNorm` (generalisation of `csn_norm_reading_le_formNorm` to an arbitrary map `Φ` whose
rescaled pulled-back `φ` has a bounded frame), `be_frame_bound`, `be_wn_pointwise`, `be_comp_bound`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set
namespace EinsteinSmallDiameter
namespace Existence
open G2
local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem be_norm_reading_le_formNorm {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    (Φ : E7 → M) {s Λ : ℝ} (hs : 0 < s) (hΛ : 0 ≤ Λ) {k : ℕ}
    (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (u : TauCeti.RoughForm 𝓘₇ M ℝ k) (p : E7)
    (hφ : IsPositive (atPoint (k := 3) φ (Φ p)))
    (hinv : (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible)
    (hup : ∀ v, ‖frame (s⁻¹ ^ 3 • chartReading Φ φ p) v‖ ≤ Λ * ‖v‖) :
    ‖s⁻¹ ^ k • chartReading Φ u p‖ ≤ Λ ^ k * formNorm (φ (Φ p)) (atPoint u (Φ p)) := by
  obtain ⟨B0', hB0⟩ := hinv
  let B0 : E7 ≃L[ℝ] E7 := B0'
  have hB0' : ∀ v : E7, B0 v = mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p v := fun v => by
    show B0' v = _
    rw [← hB0]; rfl
  set r := s⁻¹ with hr
  have hrpos : 0 < r := inv_pos.2 hs
  obtain ⟨A', hA'⟩ := hφ
  rw [stdPhi_eq_phi0] at hA'
  have hA'' : φ (Φ p) = pullAlt (A' : E7 →L[ℝ] E7) stdPhi := by rw [stdPhi_eq_phi0]; exact hA'
  have hcomp : ∀ {j : ℕ} (w : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ j),
      chartReading Φ w p = (w (Φ p)).compContinuousLinearMap ((B0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) := by
    intro j w
    unfold chartReading
    have : (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p : E7 →L[ℝ] E7) = ((B0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) := by
      ext v; exact (hB0' v).symm
    rw [this]
  let E : E7 ≃L[ℝ] E7 := ContinuousLinearEquiv.equivOfInverse
    (r • ((A' : E7 →L[ℝ] E7).comp ((B0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)))
    (((B0.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp (((A'.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp
      (r⁻¹ • ContinuousLinearMap.id ℝ E7)))
    (fun v => by simp [smul_smul, hrpos.ne'])
    (fun v => by simp [smul_smul, hrpos.ne'])
  have hE : ∀ v, E v = r • A' (B0 v) := fun v => by simp [E]
  have hframe : r ^ 3 • chartReading Φ φ p = pullAlt (E : E7 →L[ℝ] E7) stdPhi := by
    rw [hcomp, hA'']
    ext v
    change r ^ 3 * stdPhi (fun i => A' (B0 (v i))) = stdPhi (fun i => E (v i))
    have h1 : (fun i => E (v i)) = fun i => r • A' (B0 (v i)) := funext fun i => hE _
    rw [h1]
    have e2 := stdPhi.toContinuousMultilinearMap.map_smul_univ (fun _ => r)
      (fun i => A' (B0 (v i)))
    have e3 : stdPhi (fun i => r • A' (B0 (v i))) = (∏ _i : Fin 3, r) * stdPhi (fun i => A' (B0 (v i))) := e2
    rw [e3]
    simp
  have hEv : ∀ w, ‖E w‖ ≤ Λ * ‖w‖ := by
    intro w
    have h3 := hup w
    rw [hframe, norm_frame_apply_eq] at h3
    exact h3
  have hnorm : ‖(E : E7 →L[ℝ] E7)‖ ≤ Λ :=
    ContinuousLinearMap.opNorm_le_bound _ hΛ hEv
  have hfn : formNorm (φ (Φ p)) (atPoint u (Φ p)) =
      ‖pullAlt ((A'.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (u (Φ p))‖ := by
    rw [hA'', formNorm_eq]; rfl
  have hid : r ^ k • (u (Φ p)).compContinuousLinearMap ((B0 : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      (pullAlt ((A'.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (u (Φ p))).compContinuousLinearMap
        (E : E7 →L[ℝ] E7) := by
    ext v
    have h1 : (fun i => A'.symm ((E : E7 →L[ℝ] E7) (v i))) = fun i => r • B0 (v i) := by
      ext i; simp [hE]
    have e2 := (u (Φ p)).toContinuousMultilinearMap.map_smul_univ (fun _ => r) (fun i => B0 (v i))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e2
    simp only [ContinuousAlternatingMap.smul_apply]
    erw [ContinuousAlternatingMap.compContinuousLinearMap_apply, pullAlt_apply]
    exact ((congrArg (u (Φ p)) h1).trans e2).symm
  rw [hfn, hcomp u, hid]
  refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Fintype.card_fin]
  rw [mul_comm]
  gcongr


theorem be_norm_e (i : Fin 7) : ‖E7.e i‖ = 1 := by
  have := E7.norm_sq_eq (E7.e i)
  have h1 : ∑ j, E7.coord j (E7.e i) * E7.coord j (E7.e i) = 1 := by
    simp
  rw [h1] at this
  nlinarith [norm_nonneg (E7.e i)]

theorem be_frame_bound : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∃ η > 0, ∀ w : Alt 3, ‖w - stdPhi‖ < η →
    IsPositive w ∧ ∀ v : E7, ‖frame w v‖ ≤ Λ * ‖v‖ := by
  have hpos : IsPositive stdPhi := ⟨ContinuousLinearEquiv.refl ℝ E7, by ext v; rfl⟩
  have hUo : IsOpen {p : Alt 3 × (E7 × E7) | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  have hc : ∀ i : Fin 7, ContinuousAt (fun w : Alt 3 => slvMet w (E7.e i) (E7.e i)) stdPhi := by
    intro i
    have h0 := (slv_contDiffOn_met.continuousOn).continuousAt
      (hUo.mem_nhds (show (stdPhi, (E7.e i, E7.e i)) ∈ {p : Alt 3 × (E7 × E7) | IsPositive p.1} from hpos))
    exact h0.comp (f := fun w : Alt 3 => (w, (E7.e i, E7.e i))) (continuousAt_id.prodMk continuousAt_const)
  set B : ℝ := ∑ i, (slvMet stdPhi (E7.e i) (E7.e i) + 1) with hB
  have hMi : ∀ i, 0 ≤ slvMet stdPhi (E7.e i) (E7.e i) := fun i => by
    unfold slvMet; exact real_inner_self_nonneg
  have hBi : ∀ i, slvMet stdPhi (E7.e i) (E7.e i) + 1 ≤ B := fun i =>
    Finset.single_le_sum (f := fun i => slvMet stdPhi (E7.e i) (E7.e i) + 1)
      (fun j _ => by linarith [hMi j]) (Finset.mem_univ i)
  have hev : ∀ᶠ w in 𝓝 stdPhi, IsPositive w ∧ ∀ i, slvMet w (E7.e i) (E7.e i) <
      slvMet stdPhi (E7.e i) (E7.e i) + 1 := by
    refine (isOpen_setOf_isPositive.eventually_mem hpos).and ?_
    rw [Filter.eventually_all]
    intro i
    exact (hc i).eventually (Iio_mem_nhds (by linarith))
  obtain ⟨η, hη, hηP⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨7 * Real.sqrt B, by positivity, η, hη, fun w hw => ?_⟩
  obtain ⟨hwp, hwm⟩ := hηP (by rwa [dist_eq_norm])
  refine ⟨hwp, fun v => ?_⟩
  have hFe : ∀ i, ‖frame w (E7.e i)‖ ≤ Real.sqrt B := fun i => by
    have h1 : ‖frame w (E7.e i)‖ ^ 2 ≤ B := by
      have := hwm i
      have e : slvMet w (E7.e i) (E7.e i) = ‖(frame w : E7 ≃L[ℝ] E7) (E7.e i)‖ ^ 2 := by
        unfold slvMet; exact real_inner_self_eq_norm_sq _
      linarith [hBi i]
    exact Real.le_sqrt_of_sq_le h1
  have hv : frame w v = ∑ i, E7.coord i v • frame w (E7.e i) := by
    conv_lhs => rw [E7.eq_sum_e v]
    simp [map_sum, map_smul]
  rw [hv]
  refine (norm_sum_le _ _).trans ?_
  have hcoord : ∀ i, |E7.coord i v| ≤ ‖v‖ := fun i => by
    rw [← E7.inner_e_left]
    have := abs_real_inner_le_norm (E7.e i) v
    rwa [be_norm_e, one_mul] at this
  calc ∑ i, ‖E7.coord i v • frame w (E7.e i)‖ ≤ ∑ _i : Fin 7, ‖v‖ * Real.sqrt B := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hcoord i) (hFe i) (norm_nonneg _) (norm_nonneg _)
    _ = 7 * Real.sqrt B * ‖v‖ := by simp; ring

theorem be_term_le_holderENormOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {S : Set E7} (j : ℕ) (f : E7 → F) {p : E7} (hp : p ∈ S) :
    ENNReal.ofReal ‖f p‖ ≤ holderENormOn j α S f := by
  unfold holderENormOn
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ⨆ x ∈ S, ‖iteratedFDeriv ℝ j f x‖ₑ)
    (fun _ _ => bot_le) (Finset.mem_range.2 (Nat.succ_pos j)))
  refine le_trans ?_ (le_iSup₂ (f := fun p (_ : p ∈ S) => ‖iteratedFDeriv ℝ 0 f p‖ₑ) p hp)
  rw [← ofReal_norm, norm_iteratedFDeriv_zero]

theorem be_wn_pointwise {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    (hc₀ : 0 < c₀) {k : ℕ} (j : ℕ) (δ m : ℝ) (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (z : D.M)
    {N : ℝ≥0∞} (hN : A.weightedNorm j δ m u ≤ N) (hNt : N ≠ ⊤) :
    ‖(D.ρ z)⁻¹ ^ k • chartReading (A.chart z) u 0‖ ≤ D.w δ z * D.ρ z ^ (-m) * N.toReal := by
  have hρ : 0 < D.ρ z := D.ρ_pos z
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  have hw : 0 < D.w δ z := Real.rpow_pos_of_pos (div_pos hρ hLb) _
  set X : ℝ := (D.w δ z)⁻¹ * D.ρ z ^ m with hX
  have hXpos : 0 < X := mul_pos (inv_pos.2 hw) (Real.rpow_pos_of_pos hρ _)
  set f : E7 → Alt k := fun p => (D.ρ z)⁻¹ ^ k • chartReading (A.chart z) u p with hf
  have h0 : ENNReal.ofReal X * ENNReal.ofReal ‖f 0‖ ≤ A.weightedNorm j δ m u := by
    unfold ScaleAtlas.weightedNorm
    refine le_trans ?_ (le_iSup _ z)
    exact mul_le_mul_right (be_term_le_holderENormOn j f (mem_ball_self hc₀)) _
  have h1 : ENNReal.ofReal X * ENNReal.ofReal ‖f 0‖ ≤ N := h0.trans hN
  rw [← ENNReal.ofReal_mul hXpos.le] at h1
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hNt).1 h1
  have h3 : ‖f 0‖ ≤ N.toReal / X := by rw [le_div_iff₀ hXpos]; linarith
  have h4 : N.toReal / X = D.w δ z * D.ρ z ^ (-m) * N.toReal := by
    rw [hX, Real.rpow_neg hρ.le]; field_simp
  exact h3.trans h4.le

theorem be_comp_bound {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    (hc₀ : 0 < c₀) (δ : ℝ) (x : D.M) (Φ : E7 → D.M) (y : E7) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hinv : (mfderiv 𝓘₇ 𝓘₇ Φ y).IsInvertible)
    (hup : ∀ v, ‖frame ((D.ρ x)⁻¹ ^ 3 • chartReading Φ D.φ y) v‖ ≤ Λ * ‖v‖)
    {k j : ℕ} (m : ℝ) (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    {N : ℝ≥0∞} (hN : A.weightedNorm j δ m u ≤ N) (hNt : N ≠ ⊤) :
    ‖(D.w δ x)⁻¹ • ((D.ρ x)⁻¹ ^ k • chartReading Φ u y)‖ ≤
      Λ ^ k * C₀ ^ ((k : ℝ) / 2) *
        ((D.w δ (Φ y) / D.w δ x) * D.ρ (Φ y) ^ (-m) * N.toReal) := by
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  have hwx : 0 < D.w δ x := Real.rpow_pos_of_pos (div_pos (D.ρ_pos x) hLb) _
  have h1 := be_norm_reading_le_formNorm Φ (D.ρ_pos x) hΛ D.φ u y (D.positive _) hinv hup
  have h2 := A.formNorm_le_chartReading hc₀ u (Φ y)
  have h3 := be_wn_pointwise A hc₀ j δ m u (Φ y) hN hNt
  have hC : 0 ≤ C₀ ^ ((k : ℝ) / 2) := Real.rpow_nonneg (A.C₀_pos hc₀ x).le _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hwx)]
  have h4 : ‖(D.ρ x)⁻¹ ^ k • chartReading Φ u y‖ ≤
      Λ ^ k * C₀ ^ ((k : ℝ) / 2) * (D.w δ (Φ y) * D.ρ (Φ y) ^ (-m) * N.toReal) := by
    calc _ ≤ Λ ^ k * formNorm (D.φ (Φ y)) (atPoint u (Φ y)) := h1
      _ ≤ Λ ^ k * (C₀ ^ ((k : ℝ) / 2) * ‖(D.ρ (Φ y))⁻¹ ^ k • chartReading (A.chart (Φ y)) u 0‖) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg hΛ _)
      _ ≤ Λ ^ k * (C₀ ^ ((k : ℝ) / 2) * (D.w δ (Φ y) * D.ρ (Φ y) ^ (-m) * N.toReal)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC) (pow_nonneg hΛ _)
      _ = _ := by ring
  calc (D.w δ x)⁻¹ * ‖(D.ρ x)⁻¹ ^ k • chartReading Φ u y‖
      ≤ (D.w δ x)⁻¹ * (Λ ^ k * C₀ ^ ((k : ℝ) / 2) * (D.w δ (Φ y) * D.ρ (Φ y) ^ (-m) * N.toReal)) :=
        mul_le_mul_of_nonneg_left h4 (inv_pos.2 hwx).le
    _ = _ := by field_simp

end Existence
end EinsteinSmallDiameter
