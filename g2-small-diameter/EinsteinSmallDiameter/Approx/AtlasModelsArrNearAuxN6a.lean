import EinsteinSmallDiameter.Approx.AtlasModelsArrNear1
import EinsteinSmallDiameter.Approx.AtlasModelsArrFarAux4
import EinsteinSmallDiameter.Approx.AtlasModelsArrFarAux1
import EinsteinSmallDiameter.Approx.AtlasModelsArrFarAux2

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear

open Construction Existence Nil Models ChartNorm Curv BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)




/-- `φ₀^b` written pointwise (the exact analogue of `phiAdd` with all `c_F = 1`). -/
noncomputable def n6PhiStd0' (I : ConstructionInput) : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3 :=
  fun p ↦
    let J0 : Existence.Alt 2 := -w11 (eC 0 p) (eC 5 p) - w11 (eC 1 p) (eC 3 p) + w11 (eC 2 p) (eC 4 p)
    (w12 (Existence.atPoint (thetaCover I.D).val p) J0 +
      e3 0 1 2 p + e3 0 3 4 p + e3 2 3 5 p + e3 1 4 5 p : Existence.Alt 3)

theorem n6_phiStd0_eq (I : ConstructionInput) : phiStd0 I = n6PhiStd0' I := by
  have key : ∀ (t : Alt 1) (a b c : Alt 2),
      ContinuousAlternatingMap.wedge t (-a - b + c) = -(ContinuousAlternatingMap.wedge t a) -
        ContinuousAlternatingMap.wedge t b + ContinuousAlternatingMap.wedge t c := by
    intro t a b c
    let f : Alt 2 →+ Alt 3 := AddMonoidHom.mk' (fun x ↦ ContinuousAlternatingMap.wedge t x)
      (ContinuousAlternatingMap.wedge_add_right t)
    have : f (-a - b + c) = -f a - f b + f c := by rw [map_add, map_sub, map_neg]
    exact this
  funext p
  unfold phiStd0 n6PhiStd0'
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, kTh, kE, e3, w12, w11, eC, atPoint]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (key _ _ _ _).symm rfl) rfl) rfl) rfl

theorem n6_phiStd0_atPoint (I : ConstructionInput) (p : BulkCover I.D) :
    atPoint (phiStd0 I) p = pullAlt (BulkTorsion.cofr I p) stdPhi := by
  have h3 := cnp_pullAlt_cofr_e3 I p
  have hc : ∀ i : Fin 6, coframeCover I.D i p = covAlt I p i.succ := fun i ↦ rfl
  have ht : ((thetaCover I.D).val p : Alt 1) = covAlt I p 0 := rfl
  rw [cnp_stdPhi_eq_e3s]
  simp only [BulkTorsion.bt_pullAlt_add, BulkTorsion.bt_pullAlt_neg, BulkTorsion.bt_pullAlt_sub, h3]
  rw [n6_phiStd0_eq]
  unfold n6PhiStd0'
  simp only [atPoint, e3, w12, w11, eC]
  simp only [hc, ht]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have e1 : ((3 : Fin 6).succ : Fin 7) = 4 := rfl
  have e2 : ((4 : Fin 6).succ : Fin 7) = 5 := rfl
  have e3' : ((5 : Fin 6).succ : Fin 7) = 6 := rfl
  have e4 : ((2 : Fin 6).succ : Fin 7) = 3 := rfl
  simp only [e1, e2, e3', e4]
  simp only [ContinuousAlternatingMap.wedge_add_right, cnp_bt_wedge_neg_right, cnp_bt_wedge_sub_right]

/-- the scalar reading of `φ₀^b` is `Λ^*φ₀` (copy of `cn_psi_eq` with `c_F = 1`). -/
theorem n6_psi_eq (I : ConstructionInput) (Φ : E7 → BulkCover I.D) {ρ : ℝ} (hρ : 0 < ρ) (p : E7) :
    pullAlt (Lam I Φ ρ p) stdPhi = ρ⁻¹ ^ 3 • chartReading Φ (phiStd0 I) p := by
  rw [cn_chartReading_eq, n6_phiStd0_atPoint]
  have : (pullAlt (cofr I (Φ p)) stdPhi).compContinuousLinearMap (dPhi Φ p) =
      pullAlt ((cofr I (Φ p)).comp (dPhi Φ p)) stdPhi := by
    ext v; rfl
  rw [this, ← cn_pullAlt_scalar]
  simp only [Lam]


/-- **Graded smallness composition, orders `≤ 2`.** If `‖z‖ ≤ η₀ ≤ M`, `‖Dz‖ ≤ η₁`, `‖D²z‖ ≤ η₂` on an open `U`, then
`g ∘ z − g 0` has jets `≤ C η₀`, `C η₁`, `C (η₁² + η₂)` of orders `0, 1, 2` (`C` depends on `g`, `M` only). -/
theorem n6_comp2 {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {g : X → W} (hg : ContDiff ℝ ∞ g) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Set E7}, IsOpen U → ∀ {z : E7 → X}, ContDiffOn ℝ 2 z U →
      ∀ {η₀ η₁ η₂ : ℝ}, 0 ≤ η₀ → η₀ ≤ M → 0 ≤ η₁ → 0 ≤ η₂ →
      (∀ x ∈ U, ‖z x‖ ≤ η₀) → (∀ x ∈ U, ‖iteratedFDeriv ℝ 1 z x‖ ≤ η₁) →
      (∀ x ∈ U, ‖iteratedFDeriv ℝ 2 z x‖ ≤ η₂) →
      ContDiffOn ℝ 2 (fun x => g (z x) - g 0) U ∧
      ∀ x ∈ U, ‖g (z x) - g 0‖ ≤ C * η₀ ∧ ‖iteratedFDeriv ℝ 1 (fun x => g (z x) - g 0) x‖ ≤ C * η₁ ∧
        ‖iteratedFDeriv ℝ 2 (fun x => g (z x) - g 0) x‖ ≤ C * (η₁ ^ 2 + η₂) := by
  set R : ℝ := |M| + 1 with hR
  have hR0 : 0 < R := by positivity
  have hK : IsCompact (closedBall (0 : X) R) := isCompact_closedBall _ _
  have hb : ∀ i : ℕ, ∃ C : ℝ, ∀ z ∈ closedBall (0 : X) R, ‖iteratedFDeriv ℝ i g z‖ ≤ C := fun i => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hg.continuous_iteratedFDeriv (m := i)
      (by exact_mod_cast le_top)).continuousOn
    exact ⟨C, hC⟩
  choose Cb hCb using hb
  set C₀ : ℝ := |Cb 0| + |Cb 1| + |Cb 2| with hC₀
  have hC0 : 0 ≤ C₀ := by positivity
  have hCbi : ∀ i, i ≤ 2 → |Cb i| ≤ C₀ := by
    intro i h2
    interval_cases i
    · linarith [abs_nonneg (Cb 1), abs_nonneg (Cb 2)]
    · linarith [abs_nonneg (Cb 0), abs_nonneg (Cb 2)]
    · linarith [abs_nonneg (Cb 0), abs_nonneg (Cb 1)]
  refine ⟨2 * C₀, by positivity, fun {U} hU {z} hz {η₀ η₁ η₂} h0 hM h1 h2 hz0 hz1 hz2 => ?_⟩
  have hcd : ContDiffOn ℝ 2 (fun x => g (z x) - g 0) U :=
    ((hg.contDiffOn.of_le (by norm_cast)).comp hz (fun x _ => mem_univ _)).sub contDiffOn_const
  have uD : UniqueDiffOn ℝ (closedBall (0 : X) R) :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by rw [interior_closedBall _ hR0.ne']; exact ⟨0, mem_ball_self hR0⟩)
  refine ⟨hcd, fun x hx => ?_⟩
  have hst : MapsTo z U (closedBall (0 : X) R) := fun y hy => by
    rw [mem_closedBall_zero_iff]; exact (hz0 y hy).trans (hM.trans (by rw [hR]; linarith [le_abs_self M]))
  have hzx : ‖z x‖ ≤ R := mem_closedBall_zero_iff.1 (hst hx)
  have hgd : ∀ w, DifferentiableAt ℝ g w := fun w => hg.differentiable (by simp) w
  have hC : ∀ i, i ≤ 2 → ‖iteratedFDerivWithin ℝ i g (closedBall (0 : X) R) (z x)‖ ≤ C₀ := by
    intro i hi
    rw [iteratedFDerivWithin_eq_iteratedFDeriv uD (hg.contDiffAt.of_le (by exact_mod_cast le_top))
      (mem_closedBall_zero_iff.2 hzx)]
    exact (hCb i _ (mem_closedBall_zero_iff.2 hzx)).trans ((le_abs_self _).trans (hCbi i hi))
  have hzc : ContDiffAt ℝ 2 z x := hz.contDiffAt (hU.mem_nhds hx)
  have hgz : ∀ j, 1 ≤ j → j ≤ 2 → iteratedFDeriv ℝ j (fun x => g (z x) - g 0) x = iteratedFDeriv ℝ j (g ∘ z) x := by
    intro j hj hj2
    exact arrF_iter_sub_const (by omega) ((hg.contDiffAt.of_le (by exact_mod_cast le_top)).comp x
      (hzc.of_le (by exact_mod_cast hj2))) (g 0)
  have key : ∀ (n : ℕ) (D : ℝ), n ≤ 2 → (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i z x‖ ≤ D ^ i) →
      ‖iteratedFDeriv ℝ n (g ∘ z) x‖ ≤ n.factorial * C₀ * D ^ n := by
    intro n D hn hD
    have := norm_iteratedFDerivWithin_comp_le (g := g) (f := z) (n := n) (s := U) (t := closedBall (0 : X) R)
      (x := x) (N := 2) (hg.contDiffOn.of_le (by norm_cast)) hz (by exact_mod_cast hn) uD hU.uniqueDiffOn hst hx
      (C := C₀) (D := D) (fun i hi => hC i (hi.trans hn))
      (fun i h1 hi => by rw [iteratedFDerivWithin_of_isOpen i hU hx]; exact hD i h1 hi)
    rwa [iteratedFDerivWithin_of_isOpen n hU hx] at this
  refine ⟨?_, ?_, ?_⟩
  · have hmv := (convex_closedBall (0 : X) R).norm_image_sub_le_of_norm_fderiv_le (f := g) (C := |Cb 1|)
      (fun w _ => hgd w) (fun w hw => by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]; exact (hCb 1 w hw).trans (le_abs_self _))
      (mem_closedBall_self hR0.le) (mem_closedBall_zero_iff.2 hzx)
    calc ‖g (z x) - g 0‖ ≤ |Cb 1| * ‖z x - 0‖ := hmv
      _ ≤ C₀ * η₀ := by
        rw [sub_zero]
        exact mul_le_mul (hCbi 1 (by norm_num)) (hz0 x hx) (norm_nonneg _) hC0
      _ ≤ 2 * C₀ * η₀ := by nlinarith [mul_nonneg hC0 h0]
  · rw [hgz 1 le_rfl (by norm_num)]
    have := key 1 η₁ (by norm_num) (fun i h1' hi => by
      have : i = 1 := by omega
      subst this; rw [pow_one]; exact hz1 x hx)
    refine this.trans ?_
    simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
    nlinarith [mul_nonneg hC0 h1]
  · rw [hgz 2 (by norm_num) le_rfl]
    set D : ℝ := max η₁ (Real.sqrt η₂) with hD
    have hD1 : η₁ ≤ D := le_max_left _ _
    have hD2 : Real.sqrt η₂ ≤ D := le_max_right _ _
    have hD0 : 0 ≤ D := h1.trans hD1
    have := key 2 D le_rfl (fun i h1' hi => by
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · rw [pow_one]; exact (hz1 x hx).trans hD1
      · calc ‖iteratedFDeriv ℝ 2 z x‖ ≤ η₂ := hz2 x hx
          _ = Real.sqrt η₂ ^ 2 := (Real.sq_sqrt h2).symm
          _ ≤ D ^ 2 := by gcongr)
    refine this.trans ?_
    have hDsq : D ^ 2 ≤ η₁ ^ 2 + η₂ := by
      rcases le_total η₁ (Real.sqrt η₂) with h | h
      · rw [hD, max_eq_right h, Real.sq_sqrt h2]; nlinarith [sq_nonneg η₁]
      · rw [hD, max_eq_left h]; linarith
    have hf2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hf2] at this
    nlinarith [mul_nonneg hC0 (sq_nonneg D), mul_le_mul_of_nonneg_left hDsq hC0]


set_option maxHeartbeats 1600000 in
/-- **The `φ₀^b`-reading of a radial chart from the `θ̃`-error, jets of order `≤ 2` (graded).** `τ_j` bound the jets of
`ρ⁻¹Φ^*θ̃ − dx⁰`; then `ρ⁻³Φ^*φ₀^b − φ₀` has jets `≤ C(12m̃ρ + τ₀)`, `C(12m̃ρ + τ₁)`, `C((12m̃ρ+τ₁)² + τ₂)`. -/
theorem n6_core (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : ConstructionInput) {ρ : ℝ}, 0 < ρ → Scales.mt I.P * ρ ≤ 1 / 2 →
      ∀ (Φ : E7 → BulkCover I.D) {r : ℝ}, 0 < r → r ≤ 1 → (∀ p ∈ ball (0 : E7) r, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ p) →
      ∀ u : E6, (∀ p ∈ ball (0 : E7) r, toE6 (bulkProj I.D (Φ p)) = abxBase I.P ρ u p) →
      ∀ τ₀ τ₁ τ₂ : ℝ, 0 ≤ τ₀ → 0 ≤ τ₁ → 0 ≤ τ₂ → 12 * (Scales.mt I.P * ρ) + τ₀ ≤ M →
      ContDiffOn ℝ 2 (fun x => ρ⁻¹ • chartReading Φ (thetaCover I.D).val x - abxJ (E7.coord 0)) (ball 0 r) →
      (∀ x ∈ ball (0 : E7) r,
        ‖iteratedFDeriv ℝ 0 (fun x => ρ⁻¹ • chartReading Φ (thetaCover I.D).val x - abxJ (E7.coord 0)) x‖ ≤ τ₀ ∧
        ‖iteratedFDeriv ℝ 1 (fun x => ρ⁻¹ • chartReading Φ (thetaCover I.D).val x - abxJ (E7.coord 0)) x‖ ≤ τ₁ ∧
        ‖iteratedFDeriv ℝ 2 (fun x => ρ⁻¹ • chartReading Φ (thetaCover I.D).val x - abxJ (E7.coord 0)) x‖ ≤ τ₂) →
      ContDiffOn ℝ 2 (fun p => ρ⁻¹ ^ 3 • chartReading Φ (phiStd0 I) p - stdPhi) (ball 0 r) ∧
      ∀ x ∈ ball (0 : E7) r,
        ‖ρ⁻¹ ^ 3 • chartReading Φ (phiStd0 I) x - stdPhi‖ ≤ C * (12 * (Scales.mt I.P * ρ) + τ₀) ∧
        ‖iteratedFDeriv ℝ 1 (fun p => ρ⁻¹ ^ 3 • chartReading Φ (phiStd0 I) p - stdPhi) x‖ ≤
          C * (12 * (Scales.mt I.P * ρ) + τ₁) ∧
        ‖iteratedFDeriv ℝ 2 (fun p => ρ⁻¹ ^ 3 • chartReading Φ (phiStd0 I) p - stdPhi) x‖ ≤
          C * ((12 * (Scales.mt I.P * ρ) + τ₁) ^ 2 + τ₂) := by
  set X : Type := (E7 →L[ℝ] E7) × (E7 [⋀^Fin 1]→L[ℝ] ℝ) with hXdef
  set g : X → Alt 3 := fun z => pullAlt (z.1 + cvrS z.2) stdPhi with hgdef
  have hg : ContDiff ℝ ∞ g :=
    (csn_contDiff_pullAlt_joint 3).comp ((contDiff_fst.add (cvrS.contDiff.comp contDiff_snd)).prodMk contDiff_const)
  set ℓ₀ : E7 [⋀^Fin 1]→L[ℝ] ℝ := abxJ (E7.coord 0) with hℓ₀
  set a₀ : X := (ContinuousLinearMap.id ℝ E7 - cvrS ℓ₀, ℓ₀) with ha₀
  set g' : X → Alt 3 := fun w => g (a₀ + w) with hg'
  have hg'c : ContDiff ℝ ∞ g' := hg.comp (contDiff_const.add contDiff_id)
  obtain ⟨C, hC0, hC⟩ := n6_comp2 hg'c M
  refine ⟨C, hC0, fun I ρ hρ hmρ Φ r hr0 hr1 hΦsm u hG τ₀ τ₁ τ₂ h0 h1 h2 hM hℓsm hℓj => ?_⟩
  set P := I.P with hP
  set U : Set E7 := ball 0 r with hUdef
  set m := Scales.mt P with hm
  have hm0 : 0 ≤ m := abx_mt_nonneg P
  have hn2 : ∀ p ∈ U, ‖p‖ ≤ 1 := fun p hp => (mem_ball_zero_iff.1 hp).le.trans hr1
  set ℓ : E7 → (E7 [⋀^Fin 1]→L[ℝ] ℝ) := fun p => ρ⁻¹ • chartReading Φ (thetaCover I.D).val p with hℓ
  set Λh : E7 → (E7 →L[ℝ] E7) := fun p => ρ⁻¹ • abxLam P ρ p with hΛh
  have hΛc : ContDiff ℝ ∞ Λh := (abxLam_contDiff P ρ).const_smul ρ⁻¹
  have hΛ0 : Λh 0 = ContinuousLinearMap.id ℝ E7 - cvrS ℓ₀ := by
    have := hiC_lam0 P hρ
    exact eq_sub_of_add_eq this
  set Λ0c : E7 →L[ℝ] E7 := ContinuousLinearMap.id ℝ E7 - cvrS ℓ₀ with hΛ0c
  set z : E7 → X := fun p => (Λh p - Λ0c, ℓ p - ℓ₀) with hz
  have hΛz0 : ∀ p ∈ U, ‖Λh p - Λ0c‖ ≤ 12 * (m * ρ) := by
    intro p hp
    have e : Λh p - Λ0c = ρ⁻¹ • abxLam P ρ p - ρ⁻¹ • abxLam P ρ 0 := by
      rw [show ρ⁻¹ • abxLam P ρ 0 = Λh 0 from rfl, hΛ0]
    rw [e]
    refine (hiC_lamh_sub P hρ p).trans ?_
    have h1 : ‖p‖ ≤ 1 := hn2 p hp
    calc 12 * (m * ρ) * ‖p‖ ≤ 12 * (m * ρ) * 1 := by gcongr
      _ = 12 * (m * ρ) := by ring
  have hℓd : ∀ p ∈ U, ContDiffAt ℝ 2 (fun q => ℓ q - ℓ₀) p := fun p hp =>
    hℓsm.contDiffAt (isOpen_ball.mem_nhds hp)
  have hΛd : ContDiff ℝ ∞ (fun q => Λh q - Λ0c) := hΛc.sub contDiff_const
  have hz0 : ∀ p ∈ U, ‖z p‖ ≤ 12 * (m * ρ) + τ₀ := by
    intro p hp
    have h1 := hΛz0 p hp
    have h2' := (hℓj p hp).1
    rw [norm_iteratedFDeriv_zero] at h2'
    have h2'' : ‖ℓ p - ℓ₀‖ ≤ τ₀ := by simpa using h2'
    show max _ _ ≤ _
    exact max_le (by linarith) (by have : 0 ≤ m * ρ := mul_nonneg hm0 hρ.le; linarith)
  have hz1 : ∀ p ∈ U, ‖iteratedFDeriv ℝ 1 z p‖ ≤ 12 * (m * ρ) + τ₁ := by
    intro p hp
    have hΛi : ContDiffAt ℝ 1 (fun q => Λh q - Λ0c) p := hΛd.contDiffAt.of_le (by exact_mod_cast le_top)
    have hℓi : ContDiffAt ℝ 1 (fun q => ℓ q - ℓ₀) p := (hℓd p hp).of_le (by norm_num)
    have e1 := cvr_iter_prod hΛi hℓi
    have b1 := (hiC_lamh_jets P hρ Λ0c p).1
    have b2 := (hℓj p hp).2.1
    exact e1.trans (add_le_add b1 b2)
  have hz2 : ∀ p ∈ U, ‖iteratedFDeriv ℝ 2 z p‖ ≤ τ₂ := by
    intro p hp
    have hΛi : ContDiffAt ℝ 2 (fun q => Λh q - Λ0c) p := hΛd.contDiffAt.of_le (by norm_cast)
    have hℓi : ContDiffAt ℝ 2 (fun q => ℓ q - ℓ₀) p := hℓd p hp
    have e1 := cvr_iter_prod hΛi hℓi
    have b1 := (hiC_lamh_jets P hρ Λ0c p).2
    have b2 := (hℓj p hp).2.2
    rw [b1, norm_zero, zero_add] at e1
    exact e1.trans b2
  have hzc : ContDiffOn ℝ 2 z U :=
    ((hΛd.contDiffOn.of_le (by norm_cast)).prodMk hℓsm)
  have hrepr : ∀ x ∈ U, ρ⁻¹ ^ 3 • chartReading Φ (phiStd0 I) x = g' (z x) := by
    intro x hx
    have e : a₀ + z x = (Λh x, ℓ x) := by
      show (Λ0c + (Λh x - Λ0c), ℓ₀ + (ℓ x - ℓ₀)) = _
      rw [add_sub_cancel, add_sub_cancel]
    show _ = g (a₀ + z x)
    rw [e, ← n6_psi_eq I Φ hρ x]
    show _ = pullAlt (Λh x + cvrS (ℓ x)) stdPhi
    rw [cvr_Lam_eq I Φ isOpen_ball hΦsm ρ u hG hx]
  have hg0 : g' 0 = stdPhi := by
    show g (a₀ + 0) = stdPhi
    rw [add_zero]
    show pullAlt ((ContinuousLinearMap.id ℝ E7 - cvrS ℓ₀) + cvrS ℓ₀) stdPhi = stdPhi
    rw [sub_add_cancel, pullAlt_id]
  have hη0 : 0 ≤ 12 * (m * ρ) + τ₀ := by have : 0 ≤ m * ρ := mul_nonneg hm0 hρ.le; linarith
  have hη1 : 0 ≤ 12 * (m * ρ) + τ₁ := by have : 0 ≤ m * ρ := mul_nonneg hm0 hρ.le; linarith
  obtain ⟨hcd, hfj⟩ := hC isOpen_ball hzc hη0 hM hη1 h2 hz0 hz1 hz2
  have hfeq : ∀ x ∈ U, ρ⁻¹ ^ 3 • chartReading Φ (phiStd0 I) x - stdPhi = g' (z x) - g' 0 := by
    intro x hx
    rw [hrepr x hx, hg0]
  have hfe : ∀ x ∈ U, (fun p => ρ⁻¹ ^ 3 • chartReading Φ (phiStd0 I) p - stdPhi) =ᶠ[nhds x]
      fun p => g' (z p) - g' 0 := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with p hp using hfeq p hp
  refine ⟨hcd.congr hfeq, fun x hx => ?_⟩
  obtain ⟨b0, b1, b2⟩ := hfj x hx
  rw [hfeq x hx, (hfe x hx).iteratedFDeriv ℝ 1 |>.self_of_nhds, (hfe x hx).iteratedFDeriv ℝ 2 |>.self_of_nhds]
  exact ⟨b0, b1, b2⟩

end ArrNear
end Approx
end EinsteinSmallDiameter
