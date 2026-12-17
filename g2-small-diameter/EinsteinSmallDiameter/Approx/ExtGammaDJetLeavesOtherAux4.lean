import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesOtherAux2
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2a_Faa
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2b_Red
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2a
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesFrame

/-!
# DJ-7 helpers, part 4: composition with `Θ̂`, the parallel atom `dσloc(w_k)`, one-form Leibniz

* `comp_theta_jets`: generic scaled Faà di Bruno for `Φ ∘ Θ̂` (the proof of `otherC_jets_assembly` for an arbitrary
  atom `Φ` with `JB P.LT Φ X B` away from the charges).
* `dsig_par`: for `k = 0, 1, 2`, `dsig P mn0 k X = pq P k X` (`wArr_k = −2m̃ X_{·} e_z` or `0`, `∂_z Hb∘xOf = 0`, `∂_z Tarr = χ ∂_z 𝔥`).
* `jets_oneform_sum`: Leibniz bound for `Σ_i q_i α_i` (one-forms).
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace OtherAux4

open Construction Construction.PrequantumCert Nil EndDefs Curv Curv.CM Curv.CD Curv.CS
open EinsteinSmallDiameter.Approx.GaugeExtX EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux2a
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux2b
open EinsteinSmallDiameter.Approx.BulkTorsion

/-- **Scaled Faà di Bruno for `Φ ∘ Θ̂`.** -/
theorem comp_theta_jets : ∃ K : ℝ, 1 ≤ K ∧ ∀ (P : Params), P.L2 = P.L3 → ∀ (Fm F : Fam), F ≠ Fm →
    ∀ (n₀ : Construction.E3) (mn0 : ℤ × ℤ) (Φ : E3p → ℝ) (B : ℝ), 0 ≤ B →
    (∀ X : E3p, (∀ c : ℤ, 3 * P.LT / 16 ≤ ‖X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖) →
      CoefAux2b.JB P.LT Φ X B) →
    (∀ ξ : NX, ‖ξ.2‖ < 3 * P.LT / 8 → ContDiffAt ℝ ∞ (fun ξ' => Φ (thetaHat P Fm F mn0 n₀ ξ')) ξ) ∧
    ∀ ξ : NX, ‖ξ.1‖ ≤ P.LT → ‖ξ.2‖ ≤ 9 * P.LT / 32 →
      ‖baseUnit P (toE6.symm (psiE F (psiHat P Fm n₀ ξ))) - latPt mn0‖ < 3 / 4 →
      ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (fun ξ' => Φ (thetaHat P Fm F mn0 n₀ ξ')) ξ‖ ≤
        120 * K ^ 5 * B * P.LT ^ (-(k : ℤ)) := by
  obtain ⟨CΘ, hCΘ0, hΘ⟩ := thetaHat_jets
  set K : ℝ := max CΘ 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  refine ⟨K, hK1, fun P h23 Fm F hF n₀ mn0 Φ B hB hΦ => ?_⟩
  have hLT := P.LT_pos
  have hdist : ∀ (ξ : NX), ‖ξ.2‖ < 3 * P.LT / 8 → ∀ (X : E3p),
      ‖X - thetaHat P Fm F mn0 n₀ ξ‖ < 3 * P.LT / 16 →
      ∀ c : ℤ, 3 * P.LT / 16 ≤ ‖X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖ := by
    intro ξ hξ X hX c
    have h1 := thetaHat_charge_dist P Fm F hF mn0 n₀ ξ hξ c
    have h2 : ‖thetaHat P Fm F mn0 n₀ ξ - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖ ≤
        ‖thetaHat P Fm F mn0 n₀ ξ - X‖ + ‖X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖ := by
      have := norm_add_le (thetaHat P Fm F mn0 n₀ ξ - X) (X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez)
      simpa using this
    have h3 : ‖thetaHat P Fm F mn0 n₀ ξ - X‖ = ‖X - thetaHat P Fm F mn0 n₀ ξ‖ := norm_sub_rev _ _
    linarith
  have hdist0 : ∀ (ξ : NX), ‖ξ.2‖ < 3 * P.LT / 8 →
      ∀ c : ℤ, 3 * P.LT / 16 ≤ ‖thetaHat P Fm F mn0 n₀ ξ - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖ :=
    fun ξ hξ => hdist ξ hξ _ (by rw [sub_self, norm_zero]; positivity)
  have hsmooth : ∀ ξ : NX, ‖ξ.2‖ < 3 * P.LT / 8 →
      ContDiffAt ℝ ∞ (fun ξ' => Φ (thetaHat P Fm F mn0 n₀ ξ')) ξ := by
    intro ξ hξ
    exact ContDiffAt.comp (g := Φ) (f := thetaHat P Fm F mn0 n₀) ξ
      (hΦ _ (hdist0 ξ hξ)).1 (contDiff_thetaHat P Fm F mn0 n₀).contDiffAt
  refine ⟨hsmooth, fun ξ hξ1 hξ2 hmn0 k hk => ?_⟩
  have hξ2' : ‖ξ.2‖ < 3 * P.LT / 8 := by linarith
  set Θ := thetaHat P Fm F mn0 n₀ with hΘdef
  have hξΘ : ξ ∈ thetaRegion P Fm F mn0 n₀ := ⟨by linarith, hξ2', by linarith⟩
  set t : Set E3p := Metric.ball (Θ ξ) (3 * P.LT / 16) with ht
  set s : Set NX := thetaRegion P Fm F mn0 n₀ ∩ {ξ' | ‖ξ'.2‖ < 3 * P.LT / 8} ∩ (Θ ⁻¹' t) with hs
  have hso : IsOpen s :=
    ((isOpen_thetaRegion P Fm F mn0 n₀).inter (isOpen_lt continuous_snd.norm continuous_const)).inter
      (Metric.isOpen_ball.preimage (contDiff_thetaHat P Fm F mn0 n₀).continuous)
  have hξs : ξ ∈ s := ⟨⟨hξΘ, hξ2'⟩, by simp [ht, Metric.mem_ball]; positivity⟩
  have hΦt : ContDiffOn ℝ k Φ t := by
    intro X hX
    have hX' := hdist ξ hξ2' X (by simpa [ht, Metric.mem_ball, dist_eq_norm] using hX)
    exact ((hΦ X hX').1.of_le (by exact_mod_cast le_top)).contDiffWithinAt
  have hΘs : ContDiffOn ℝ k Θ s :=
    (contDiff_thetaHat P Fm F mn0 n₀).contDiffOn.of_le (by exact_mod_cast le_top)
  have hmaps : Set.MapsTo Θ s t := fun ξ' hξ' => hξ'.2
  have hC : ∀ i' ≤ k, ‖iteratedFDeriv ℝ i' Φ (Θ ξ)‖ ≤ B * P.LT ^ (-(i' : ℤ)) := fun i' hi' =>
    (hΦ _ (hdist0 ξ hξ2')).2 i' (by omega)
  have hD : ∀ i', 1 ≤ i' → i' ≤ k → ‖iteratedFDeriv ℝ i' Θ ξ‖ ≤ K * P.LT ^ (1 - (i' : ℤ)) := by
    intro i' h1 h2
    refine (hΘ P h23 Fm F mn0 n₀ i' h1 (by omega) ξ hξΘ).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hLT.le _)
  have key := comp_scaled_bound k P.LT B K hLT hK1 Φ Θ s t ξ hso Metric.isOpen_ball hΦt hΘs hmaps hξs hC hD
  refine key.trans ?_
  have hf : (k.factorial : ℝ) ≤ 120 := by
    have : k.factorial ≤ (5 : ℕ).factorial := Nat.factorial_le hk
    exact_mod_cast this
  have hKk : K ^ k ≤ K ^ 5 := pow_le_pow_right₀ hK1 hk
  have hz : 0 ≤ P.LT ^ (-(k : ℤ)) := zpow_nonneg hLT.le _
  have hK0 : 0 ≤ K := by linarith
  calc (k.factorial : ℝ) * B * K ^ k * P.LT ^ (-(k : ℤ))
      ≤ 120 * B * K ^ 5 * P.LT ^ (-(k : ℤ)) := by
        refine mul_le_mul_of_nonneg_right ?_ hz
        calc (k.factorial : ℝ) * B * K ^ k ≤ 120 * B * K ^ k :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hB) (by positivity)
          _ ≤ 120 * B * K ^ 5 := mul_le_mul_of_nonneg_left hKk (by positivity)
    _ = 120 * K ^ 5 * B * P.LT ^ (-(k : ℤ)) := by ring

/-! ### The parallel atom -/

theorem fderiv_ez_Hbx (P : Params) (mn0 : ℤ × ℤ) (X : E3p) :
    fderiv ℝ (fun Y => Hb P (xOf P mn0 Y)) X (ev3 2) = 0 := by
  have hd : DifferentiableAt ℝ (fun Y => Hb P (xOf P mn0 Y)) X :=
    (ContDiffAt.comp (g := Hb P) (f := xOf P mn0) X (Hb_contDiffAt P _)
      (contDiff_xOf P mn0).contDiffAt).differentiableAt (by simp)
  refine Curv.CD.fderiv_eq_of_hasDerivAt_line hd 2 (d := 0) ?_
  have e : (fun s : ℝ => Hb P (xOf P mn0 (X + s • ev3 2))) = fun _ => Hb P (xOf P mn0 X) := by
    funext s
    simp [xOf, ev3]
  rw [e]
  exact hasDerivAt_const _ _

theorem fderiv_Tarr_ez (P : Params) (X : E3p) (hnc : (1 / P.LT) • X ∉ Assembly.Potentials.charges) :
    fderiv ℝ (Tarr P) X (ev3 2) = chiXf P X * gArr P 2 X := by
  have hρ0 : 0 < P.L2 / 4 := by have := P.L2_pos; positivity
  have hχ : DifferentiableAt ℝ (chiXf P) X := ((contDiff_chiX _ hρ0).differentiable (by simp)) _
  have hA : DifferentiableAt ℝ (hArr P) X := (contDiffAt_hArr P hnc).differentiableAt (by simp)
  have e : Tarr P = fun X => chiXf P X * (hArr P X - 2 * Scales.ε P * Real.eulerMascheroniConstant) := rfl
  rw [e, fderiv_fun_mul hχ (hA.sub_const _), fderiv_sub_const]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have h1 : fderiv ℝ (chiXf P) X (ev3 2) = 0 := chiG_two P X
  rw [h1, mul_zero, add_zero]
  rfl

/-- The three parallel values of `dsig`. -/
noncomputable def pq (P : Params) (k : Fin 6) (X : E3p) : ℝ :=
  if k = 1 then OtherAux2.parQ P 1 X else if k = 2 then OtherAux2.parQ P 0 X else 0

theorem dsig_par (P : Params) (mn0 : ℤ × ℤ) (X : E3p) (hnc : (1 / P.LT) • X ∉ Assembly.Potentials.charges)
    (k : Fin 6) (hk : k.val < 3) : dsig P mn0 k X = pq P k X := by
  have hz : ∀ s : ℝ, fderiv ℝ (sigLoc P mn0) X (s • ev3 2) = s * (chiXf P X * gArr P 2 X) := by
    intro s
    rw [fderiv_sigLoc P mn0 X hnc, map_smul, map_smul, fderiv_ez_Hbx, fderiv_Tarr_ez P X hnc]
    simp
  have w1 : wArr P 1 X = (-2 * Scales.mt P * X 1) • ev3 2 := by
    rw [wArr_eq, Mc_one]
    simp [wc, ev3]
  have w2 : wArr P 2 X = (-2 * Scales.mt P * X 0) • ev3 2 := by
    rw [wArr_eq, Mc_two]
    simp [wc, ev3]
  have w0 : wArr P 0 X = 0 := by
    rw [wArr_eq]
    simp [wc, Mc]
  unfold dsig pq
  fin_cases k
  · simp [w0]
  · simp only [Fin.mk_one, if_true]
    rw [w1, hz]
    rfl
  · have h2 : ((⟨2, by norm_num⟩ : Fin 6)) = 2 := rfl
    simp only [h2]
    rw [w2, hz]
    simp [OtherAux2.parQ]
  · simp at hk
  · simp at hk
  · simp at hk

/-- `pq` is a `JB` atom of size `C m̃ ε`, `k < 3`. -/
theorem pq_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (k : Fin 6), k.val < 3 → ∀ (X : E3p),
    (∀ c : ℤ, 3 * P.LT / 16 ≤ ‖X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖) →
    CoefAux2b.JB P.LT (pq P k) X (C * (Scales.mt P * Scales.ε P)) := by
  obtain ⟨C, hC0, hC⟩ := OtherAux2.parQ_jets
  refine ⟨C, hC0, fun P h23 hgs k hk X hX => ?_⟩
  have hLT := P.LT_pos
  have h1 := hC P h23 hgs 1 (by decide) X hX
  have h0 := hC P h23 hgs 0 (by decide) X hX
  fin_cases k
  · have := h1.const_mul 0
    refine (this.congr (Filter.Eventually.of_forall fun Y => ?_)).mono hLT ?_
    · simp [pq]
    · simp only [abs_zero, zero_mul]
      have hmt := mt_pos P
      have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
      positivity
  · have e : pq P 1 = OtherAux2.parQ P 1 := by funext Y; simp [pq]
    rw [show ((⟨1, by norm_num⟩ : Fin 6)) = 1 from rfl, e]
    exact h1
  · have e : pq P 2 = OtherAux2.parQ P 0 := by funext Y; simp [pq]
    rw [show ((⟨2, by norm_num⟩ : Fin 6)) = 2 from rfl, e]
    exact h0
  · simp at hk
  · simp at hk
  · simp at hk

/-! ### One-form Leibniz -/

theorem jets_oneform_sum (k : ℕ) (q : Fin 3 → NX → ℝ) (α : Fin 3 → NX → (NX →L[ℝ] ℝ))
    (U : Set NX) (ξ : NX) (A B L : ℝ) (hU : IsOpen U) (hξ : ξ ∈ U) (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq : ∀ i, ContDiffOn ℝ ∞ (q i) U) (hα : ∀ i, ContDiffOn ℝ ∞ (α i) U)
    (hqb : ∀ i, ∀ m ≤ k, ‖iteratedFDeriv ℝ m (q i) ξ‖ ≤ B * L ^ (-(m : ℤ)))
    (hαb : ∀ i, ∀ m ≤ k, ‖iteratedFDeriv ℝ m (α i) ξ‖ ≤ A * L ^ (-(m : ℤ))) :
    ‖iteratedFDeriv ℝ k (fun η => ∑ i : Fin 3, q i η • α i η) ξ‖ ≤ 3 * (B * A * 2 ^ k) * L ^ (-(k : ℤ)) := by
  have hterm : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun η => q i η • α i η) U := fun i =>
    JFAux.contDiffOn_bil (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (NX →L[ℝ] ℝ) →L[ℝ] (NX →L[ℝ] ℝ)) (hq i) (hα i)
  have hij : ∀ i : Fin 3, ‖iteratedFDeriv ℝ k (fun η => q i η • α i η) ξ‖ ≤ B * A * 2 ^ k * L ^ (-(k : ℤ)) := by
    intro i
    have := JFAux.bil_jets (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (NX →L[ℝ] ℝ) →L[ℝ] (NX →L[ℝ] ℝ))
      (by norm_num : (0:ℝ) ≤ 1) (fun a b => by simpa using norm_smul_le a b)
      (f := q i) (g := α i) (k := k) (Bf := B) (Bg := A) hU hξ hL (hq i) (hα i) (hqb i) (hαb i)
    simp only [ContinuousLinearMap.lsmul_apply] at this
    simpa using this
  have hcd : ∀ i : Fin 3, ContDiffAt ℝ k (fun η => q i η • α i η) ξ := by
    intro i
    exact ((hterm i).contDiffAt (hU.mem_nhds hξ)).of_le (show (k : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => hcd i)]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => hij i)).trans (le_of_eq ?_)
  simp
  ring

end OtherAux4
end DJet
end Approx
end EinsteinSmallDiameter
