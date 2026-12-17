import EinsteinSmallDiameter.Approx.AtlasModelsArrWeightAux2
import EinsteinSmallDiameter.Approx.AtlasEndRawAux15
import EinsteinSmallDiameter.Approx.ShellReduceAux7
import EinsteinSmallDiameter.Approx.ShellSplitAux2

/-!
# Array near-plane analysis, file 1: generic tools

* `arrNSq ε` — a smooth map `ℝ⁷ → B(0, 1 + ε)` equal to the identity on `closedBall 0 1` (bump function times `v`).
  It replaces the squash `sqBall 1` (whose image reaches radius `2`) in the near-plane end charts: a point with
  `rmin` just below `2r_c = r₁` is only covered by end charts whose WHOLE image stays in the core cover `{g_s r_Y < r₁}`,
  so the image of `ℝ⁷` may exceed the unit ball only by a margin that depends on the point.
* `phiStd0 I` — the bulk form `φ₀^b = θ̃∧J₀ + e¹²³ + e¹⁴⁵ + e³⁴⁶ + e²⁵⁶` (`φ_add` with every `c_F` replaced by `1`), and its
  `Π̂`-invariance `phiStd0_pihat_inv` (term by term, as `phiAdd_pihat_inv`). Using `φ₀^b` instead of `φ_add` in the near
  part means that NO near-plane bound of `c_F` is needed: the deviation `c_F − 1 ≍ g_s/r` is carried by the end matching.
* `arrN_transfer3` — `arrN_transfer` (`AtlasModelsArrReadingAux4`, which this file cannot import) for jets of order `≤ 3`.
* `arrN_glue3` — `arrR_glue` for jets of order `≤ 3`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear

open Construction Existence Nil Models

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-! ### The squash with small overshoot -/

/-- The bump function `1` on `closedBall 0 1`, supported in `ball 0 (1 + ε)` (`ε > 0`; junk radius `2` otherwise). -/
noncomputable def arrNBump (ε : ℝ) : ContDiffBump (0 : E7) :=
  if h : 0 < ε then ⟨1, 1 + ε, one_pos, by linarith⟩ else ⟨1, 2, one_pos, by norm_num⟩

/-- **Squash with overshoot `ε`**: `v ↦ χ(v) v`. -/
noncomputable def arrNSq (ε : ℝ) (v : E7) : E7 := arrNBump ε v • v

theorem arrNSq_contDiff (ε : ℝ) : ContDiff ℝ ∞ (arrNSq ε) :=
  (arrNBump ε).contDiff.smul contDiff_id

theorem arrNSq_eq (ε : ℝ) {v : E7} (hv : ‖v‖ ≤ 1) : arrNSq ε v = v := by
  have h1 : arrNBump ε v = 1 := by
    refine (arrNBump ε).one_of_mem_closedBall ?_
    rw [mem_closedBall, dist_zero_right]
    unfold arrNBump; split_ifs <;> exact hv
  simp [arrNSq, h1]

theorem arrNSq_norm_lt {ε : ℝ} (hε : 0 < ε) (v : E7) : ‖arrNSq ε v‖ < 1 + ε := by
  have hr : (arrNBump ε).rOut = 1 + ε := by unfold arrNBump; rw [dif_pos hε]
  by_cases h0 : arrNBump ε v = 0
  · simp [arrNSq, h0]; linarith
  · have hs : v ∈ Function.support (arrNBump ε) := h0
    rw [(arrNBump ε).support_eq, hr, mem_ball, dist_zero_right] at hs
    have h1 : ‖(arrNBump ε v : ℝ)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg ((arrNBump ε).nonneg)]; exact (arrNBump ε).le_one
    calc ‖arrNSq ε v‖ = ‖(arrNBump ε v : ℝ)‖ * ‖v‖ := norm_smul _ _
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < 1 + ε := by linarith

theorem arrNSq_eventuallyEq (ε : ℝ) {v : E7} (hv : v ∈ ball (0 : E7) 1) : arrNSq ε =ᶠ[𝓝 v] id := by
  filter_upwards [isOpen_ball.mem_nhds hv] with w hw
  exact arrNSq_eq ε (mem_ball_zero_iff.1 hw).le

/-! ### The bulk standard form `φ₀^b` -/

/-- **`φ₀^b = θ̃∧J₀ + e¹²³ + e¹⁴⁵ + e³⁴⁶ + e²⁵⁶`**: `phiAdd` with every `c_F` replaced by `1` (`phiAdd_eq_rough`). -/
noncomputable def phiStd0 (I : ConstructionInput) : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3 :=
  -(kTh I.D 0 5) - kTh I.D 1 3 + kTh I.D 2 4 + kE I.D 0 1 2 + kE I.D 0 3 4 + kE I.D 2 3 5 + kE I.D 1 4 5

/-- `φ₀^b` is `Π̂`-invariant (copy of `phiAdd_pihat_inv` without the `c_F`). -/
theorem phiStd0_pihat_inv (I : ConstructionInput) (g : Pihat) :
    TauCeti.mpullback 𝓘₇ 𝓘₇ (fun p : BulkCover I.D => g • p) (phiStd0 I) = phiStd0 I := by
  obtain ⟨s, hs, hr⟩ := pihat_etaSigns g.2
  obtain ⟨-, -, h05, h13, h24, h012, h034, h235, h145⟩ := hr
  have hneg : ∀ ww : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 3,
      TauCeti.mpullback 𝓘₇ 𝓘₇ (fun p : BulkCover I.D => g • p) (-ww) =
        -TauCeti.mpullback 𝓘₇ 𝓘₇ (fun p : BulkCover I.D => g • p) ww := by
    intro ww
    rw [← neg_one_smul ℝ ww, TauCeti.mpullback_smul, neg_one_smul]
  unfold phiStd0
  simp only [TauCeti.mpullback_add, TauCeti.mpullback_sub, hneg,
    kTh_invariant I.D g hs 0 5 (by linarith), kTh_invariant I.D g hs 1 3 (by linarith),
    kTh_invariant I.D g hs 2 4 (by linarith), kE_invariant I.D g hs 0 1 2 (by linarith),
    kE_invariant I.D g hs 0 3 4 (by linarith), kE_invariant I.D g hs 2 3 5 (by linarith),
    kE_invariant I.D g hs 1 4 5 (by linarith)]

/-! ### Transfer of jets of order `≤ 3` through a map with `λ`-scaled jets (copy of `arrN_transfer`) -/

noncomputable def nScale (c : ℝ) (hc : c ≠ 0) : E7 ≃L[ℝ] E7 :=
  ContinuousLinearEquiv.equivOfInverse (c • ContinuousLinearMap.id ℝ E7) (c⁻¹ • ContinuousLinearMap.id ℝ E7)
    (fun x => by simp [smul_smul, mul_inv_cancel₀ hc]) (fun x => by simp [smul_smul, inv_mul_cancel₀ hc])

theorem nScale_apply (c : ℝ) (hc : c ≠ 0) (x : E7) : nScale c hc x = c • x := rfl

theorem iter_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E7 → F) (a : E7) {c : ℝ}
    (hc : c ≠ 0) (i : ℕ) (y : E7) :
    ‖iteratedFDeriv ℝ i (fun z => f (a + c • z)) y‖ ≤ ‖iteratedFDeriv ℝ i f (a + c • y)‖ * |c| ^ i := by
  set g := nScale c hc with hg
  have e1 : (fun z => f (a + c • z)) = (fun z => f (a + z)) ∘ g := by
    funext z; simp [hg, nScale_apply]
  have e2 := ContinuousLinearEquiv.iteratedFDerivWithin_comp_right g (fun z => f (a + z)) uniqueDiffOn_univ
    (mem_univ (g y)) i
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at e2
  rw [e1, e2]
  have e3 : iteratedFDeriv ℝ i (fun z => f (a + z)) (g y) = iteratedFDeriv ℝ i f (a + g y) := by
    have := iteratedFDerivWithin_comp_add_left (𝕜 := ℝ) (f := f) (s := univ) i a (g y)
    simpa [iteratedFDerivWithin_univ] using this
  rw [e3]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hgn : ‖(g : E7 →L[ℝ] E7)‖ ≤ |c| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun x => ?_
    show ‖g x‖ ≤ |c| * ‖x‖
    rw [hg, nScale_apply, norm_smul, Real.norm_eq_abs]
  have hprod : ∏ _j : Fin i, ‖(g : E7 →L[ℝ] E7)‖ ≤ |c| ^ i := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) hgn i
  rw [show a + g y = a + c • y from rfl]
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

theorem pullAlt_comp_smul {k : ℕ} (L : E7 →L[ℝ] E7) (t : ℝ) (w : Alt k) :
    pullAlt (L.comp (t • ContinuousLinearMap.id ℝ E7)) w = t ^ k • pullAlt L w := by
  ext v
  simp only [pullAlt_apply, ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
  simp only [map_smul]
  rw [ContinuousAlternatingMap.map_smul_univ]
  simp

theorem pullAlt_smul_right {k : ℕ} (L : E7 →L[ℝ] E7) (c : ℝ) (w : Alt k) :
    pullAlt L (c • w) = c • pullAlt L w := by
  ext v; simp [pullAlt_apply]

theorem pullAlt_sub_right {k : ℕ} (L : E7 →L[ℝ] E7) (a b : Alt k) :
    pullAlt L (a - b) = pullAlt L a - pullAlt L b := by
  ext v; simp [pullAlt_apply]

/-- **Transfer of jets (orders `≤ 3`) through a nonlinear map with `λ`-scaled jets** (`arrN_transfer` with
`jet_pullback 3 3`). -/
theorem arrN_transfer3 (b : ℝ) : ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ (G : E7 → Alt 3) (e : ℝ), 0 ≤ e →
    ContDiffOn ℝ 3 G (ball 0 1) → (∀ q ∈ ball (0 : E7) 1, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j G q‖ ≤ e) →
    ∀ (T : E7 → E7) (U : Set E7) (lam : ℝ), IsOpen U → ContDiffOn ℝ ∞ T U → (∀ q ∈ U, T q ∈ ball (0 : E7) 1) →
    0 < lam → (∀ q ∈ U, ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j T q‖ ≤ b * lam ^ j) →
    ∀ p ∈ U, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun q ↦ pullAlt (fderiv ℝ T q) (G (T q))) p‖ ≤ Kt * lam ^ (3 + j) * e := by
  obtain ⟨K, hK0, hJ⟩ := ShellReduceAux7.jet_pullback 3 3 le_rfl b
  refine ⟨6 * K, by positivity, fun G e he hGc hGj T U lam hU hT hTU hlam hTj p hp j hj => ?_⟩
  have hl0 : lam ≠ 0 := hlam.ne'
  have hli : lam⁻¹ ≠ 0 := inv_ne_zero hl0
  set A : E7 → E7 := fun y => p + lam⁻¹ • y with hA
  have hAc : Continuous A := continuous_const.add (continuous_const_smul _)
  set Uh : Set E7 := A ⁻¹' U with hUh
  have hUho : IsOpen Uh := hU.preimage hAc
  set τ : E7 → E7 := fun y => T (p + lam⁻¹ • y) with hτ
  have hAcd : ContDiff ℝ ∞ A := contDiff_const.add (contDiff_const_smul _)
  have hτc : ContDiffOn ℝ ∞ τ Uh := hT.comp hAcd.contDiffOn (fun y hy => hy)
  have hτU : MapsTo τ Uh (ball (0 : E7) 1) := fun y hy => hTU _ hy
  have hτj : ∀ i, 1 ≤ i → i ≤ 4 → ∀ x ∈ Uh, ‖iteratedFDeriv ℝ i τ x‖ ≤ b := by
    intro i hi1 hi4 x hx
    refine (iter_affine T p hli i x).trans ?_
    have h1 := hTj _ hx i hi1 hi4
    rw [abs_inv, abs_of_pos hlam]
    calc ‖iteratedFDeriv ℝ i T (p + lam⁻¹ • x)‖ * lam⁻¹ ^ i ≤ b * lam ^ i * lam⁻¹ ^ i :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = b := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hl0, one_pow, mul_one]
  set om : E7 → Alt 3 := fun q => lam ^ 3 • G q with hom
  have homc : ContDiffOn ℝ 3 om (ball 0 1) := hGc.const_smul _
  have homn : holderENormOn 3 0 (ball 0 1) om ≤ ENNReal.ofReal (lam ^ 3 * (6 * e)) := by
    have h := ShellReduceAux7.holder_of_jets (s := ball (0 : E7) 1) (f := om) (j := 3) (B := lam ^ 3 * e)
      (by positivity) (fun i hi x hx => by
        rw [hom, iteratedFDeriv_const_smul_apply' ((hGc.contDiffAt (isOpen_ball.mem_nhds hx)).of_le
          (by exact_mod_cast hi)), norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (hGj x hx i hi) (by positivity))
    refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    push_cast; ring
  have hp0 : (0 : E7) ∈ Uh := by show A 0 ∈ U; simpa [hA] using hp
  have hjet := hJ Uh τ om (lam ^ 3 * (6 * e)) (by positivity) hUho hτc hτU hτj homc homn 0 hp0 j hj
  set Ht : E7 → Alt 3 := fun y => pullAlt (fderiv ℝ τ y) (om (τ y)) with hHt
  have heq : (fun q ↦ pullAlt (fderiv ℝ T q) (G (T q))) =ᶠ[𝓝 p] fun q => Ht (-(lam • p) + lam • q) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    have hy : p + lam⁻¹ • (-(lam • p) + lam • q) = q := by
      rw [smul_add, smul_neg, smul_smul, smul_smul, inv_mul_cancel₀ hl0, one_smul, one_smul]; abel
    have hTd : DifferentiableAt ℝ T q :=
      ((hT.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
    have hd : HasFDerivAt τ ((fderiv ℝ T q).comp (lam⁻¹ • ContinuousLinearMap.id ℝ E7))
        (-(lam • p) + lam • q) := by
      have hA' : HasFDerivAt A (lam⁻¹ • ContinuousLinearMap.id ℝ E7) (-(lam • p) + lam • q) := by
        have := ((hasFDerivAt_id (𝕜 := ℝ) (-(lam • p) + lam • q)).const_smul lam⁻¹).const_add p
        simpa [hA] using this
      have hT' : HasFDerivAt T (fderiv ℝ T q) (A (-(lam • p) + lam • q)) := by
        rw [show A (-(lam • p) + lam • q) = q from hy]; exact hTd.hasFDerivAt
      exact hT'.comp _ hA'
    show pullAlt (fderiv ℝ T q) (G (T q)) = pullAlt (fderiv ℝ τ _) (om (τ _))
    rw [hd.fderiv, show τ (-(lam • p) + lam • q) = T q by simp only [hτ]; rw [hy],
      pullAlt_comp_smul, hom, pullAlt_smul_right, smul_smul, ← mul_pow, inv_mul_cancel₀ hl0, one_pow,
      one_smul]
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
  refine (iter_affine Ht (-(lam • p)) hl0 j p).trans ?_
  have h0 : -(lam • p) + lam • p = 0 := neg_add_cancel _
  rw [h0, abs_of_pos hlam]
  calc ‖iteratedFDeriv ℝ j Ht 0‖ * lam ^ j ≤ K * (lam ^ 3 * (6 * e)) * lam ^ j :=
        mul_le_mul_of_nonneg_right hjet (by positivity)
    _ = 6 * K * lam ^ (3 + j) * e := by rw [pow_add]; ring

/-- **Gluing of pointwise jet bounds of order `≤ 3`** (copy of `arrR_glue`). -/
theorem arrN_glue3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E7 → F} {B : Set E7} (hB : IsOpen B)
    (hf : ContDiffOn ℝ 3 f B) {g : E7 → ℝ} {c : ℝ} {b : ℕ → ℝ}
    (hfar : ∀ x ∈ B, (∀ᶠ y in 𝓝 x, c ≤ g y) → ∀ j ≤ 3, ‖iteratedFDeriv ℝ j f x‖ ≤ b j)
    (hnear : ∀ x ∈ B, g x < c → ∀ j ≤ 3, ‖iteratedFDeriv ℝ j f x‖ ≤ b j) :
    ∀ x ∈ B, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j f x‖ ≤ b j := by
  intro x hx j hj
  by_cases h : ∀ᶠ y in 𝓝 x, c ≤ g y
  · exact hfar x hx h j hj
  · have hfreq : ∃ᶠ y in 𝓝 x, g y < c := by
      rw [Filter.not_eventually] at h
      exact h.mono fun y hy => lt_of_not_ge hy
    have hB' : ∀ᶠ y in 𝓝 x, y ∈ B := hB.mem_nhds hx
    have hfreq2 : ∃ᶠ y in 𝓝 x, ‖iteratedFDeriv ℝ j f y‖ ∈ Set.Iic (b j) :=
      (hfreq.and_eventually hB').mono fun y hy => hnear y hy.2 hy.1 j hj
    have hcont : ContinuousAt (fun y => ‖iteratedFDeriv ℝ j f y‖) x := by
      have hca : ContDiffAt ℝ 3 f x := hf.contDiffAt (hB.mem_nhds hx)
      have h2 : ContDiffAt ℝ 0 (iteratedFDeriv ℝ j f) x :=
        hca.iteratedFDeriv_right (i := j) (m := 0) (by exact_mod_cast (by omega : 0 + j ≤ 3))
      exact h2.continuousAt.norm
    exact isClosed_Iic.mem_of_frequently_of_tendsto hfreq2 hcont

end ArrNear
end Approx
end EinsteinSmallDiameter
