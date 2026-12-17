import EinsteinSmallDiameter.Approx.AtlasModelsArrReadingAux3
import EinsteinSmallDiameter.Approx.ShellReduceAux7
import EinsteinSmallDiameter.Approx.AtlasCptAux16

/-!
# Array readings, NEAR part: generic transfer and `close3`

* `arrN_transfer` — jets at `p` of `q ↦ (DT q)^* G(T q)` when `‖DʲT‖ ≤ b λʲ` (`1 ≤ j ≤ 4`) on an open `U ∋ p`, `T(U) ⊆ B(0,1)`
  and the jets of order `≤ 2` of `G` on `B(0, 1)` are `≤ e`: `≤ Kt λ^{3+j} e` (rescale `y = λ(q − p)`, then the bounded-jets
  lemma `ShellReduceAux7.jet_pullback`).
* `arrN_close3` — `ApproxSolution.close3` for a globally smooth core chart with the `close3` domain clause on `B(0, 1)` and
  `RefPhi` of `φ_prod` (copy of `CoreReadingA4.coRA_G_close` with the weaker domain clause).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The dilation by `c ≠ 0` as a continuous linear equivalence. -/
noncomputable def arrNScale (c : ℝ) (hc : c ≠ 0) : E7 ≃L[ℝ] E7 :=
  ContinuousLinearEquiv.equivOfInverse (c • ContinuousLinearMap.id ℝ E7) (c⁻¹ • ContinuousLinearMap.id ℝ E7)
    (fun x => by simp [smul_smul, mul_inv_cancel₀ hc]) (fun x => by simp [smul_smul, inv_mul_cancel₀ hc])

theorem arrNScale_apply (c : ℝ) (hc : c ≠ 0) (x : E7) : arrNScale c hc x = c • x := rfl

/-- Iterated derivatives of `f(a + c y)`: `‖Dⁱ(f ∘ (a + c ·))(y)‖ ≤ ‖Dⁱf(a + c y)‖ · |c|ⁱ` (no smoothness needed). -/
theorem arrN_iter_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E7 → F) (a : E7) {c : ℝ}
    (hc : c ≠ 0) (i : ℕ) (y : E7) :
    ‖iteratedFDeriv ℝ i (fun z => f (a + c • z)) y‖ ≤ ‖iteratedFDeriv ℝ i f (a + c • y)‖ * |c| ^ i := by
  set g := arrNScale c hc with hg
  have e1 : (fun z => f (a + c • z)) = (fun z => f (a + z)) ∘ g := by
    funext z; simp [hg, arrNScale_apply]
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
    rw [hg, arrNScale_apply, norm_smul, Real.norm_eq_abs]
  have hprod : ∏ _j : Fin i, ‖(g : E7 →L[ℝ] E7)‖ ≤ |c| ^ i := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) hgn i
  rw [show a + g y = a + c • y from rfl]
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

theorem arrN_pullAlt_comp_smul {k : ℕ} (L : E7 →L[ℝ] E7) (t : ℝ) (w : Alt k) :
    pullAlt (L.comp (t • ContinuousLinearMap.id ℝ E7)) w = t ^ k • pullAlt L w := by
  ext v
  simp only [pullAlt_apply, ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
  simp only [map_smul]
  rw [ContinuousAlternatingMap.map_smul_univ]
  simp

theorem arrN_pullAlt_smul_right {k : ℕ} (L : E7 →L[ℝ] E7) (c : ℝ) (w : Alt k) :
    pullAlt L (c • w) = c • pullAlt L w := by
  ext v; simp [pullAlt_apply]

/-- **Transfer of jets through a nonlinear map with `λ`-scaled jets**. -/
theorem arrN_transfer (b : ℝ) : ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ (G : E7 → Alt 3) (e : ℝ), 0 ≤ e →
    ContDiffOn ℝ 2 G (ball 0 1) → (∀ q ∈ ball (0 : E7) 1, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j G q‖ ≤ e) →
    ∀ (T : E7 → E7) (U : Set E7) (lam : ℝ), IsOpen U → ContDiffOn ℝ ∞ T U → (∀ q ∈ U, T q ∈ ball (0 : E7) 1) →
    0 < lam → (∀ q ∈ U, ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j T q‖ ≤ b * lam ^ j) →
    ∀ p ∈ U, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun q ↦ pullAlt (fderiv ℝ T q) (G (T q))) p‖ ≤ Kt * lam ^ (3 + j) * e := by
  obtain ⟨K, hK0, hJ⟩ := ShellReduceAux7.jet_pullback 3 2 (by norm_num) b
  refine ⟨5 * K, by positivity, fun G e he hGc hGj T U lam hU hT hTU hlam hTj p hp j hj => ?_⟩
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
    refine (arrN_iter_affine T p hli i x).trans ?_
    have h1 := hTj _ hx i hi1 hi4
    rw [abs_inv, abs_of_pos hlam]
    calc ‖iteratedFDeriv ℝ i T (p + lam⁻¹ • x)‖ * lam⁻¹ ^ i ≤ b * lam ^ i * lam⁻¹ ^ i :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = b := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hl0, one_pow, mul_one]
  set om : E7 → Alt 3 := fun q => lam ^ 3 • G q with hom
  have homc : ContDiffOn ℝ 2 om (ball 0 1) := hGc.const_smul _
  have homn : holderENormOn 2 0 (ball 0 1) om ≤ ENNReal.ofReal (lam ^ 3 * (5 * e)) := by
    have h := ShellReduceAux7.holder_of_jets (s := ball (0 : E7) 1) (f := om) (j := 2) (B := lam ^ 3 * e)
      (by positivity) (fun i hi x hx => by
        rw [hom, iteratedFDeriv_const_smul_apply' ((hGc.contDiffAt (isOpen_ball.mem_nhds hx)).of_le
          (by exact_mod_cast hi)), norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (hGj x hx i hi) (by positivity))
    refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    push_cast; ring
  have hp0 : (0 : E7) ∈ Uh := by show A 0 ∈ U; simpa [hA] using hp
  have hjet := hJ Uh τ om (lam ^ 3 * (5 * e)) (by positivity) hUho hτc hτU hτj homc homn 0 hp0 j hj
  -- `H = H̃ ∘ (λ (· − p))` near `p`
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
      arrN_pullAlt_comp_smul, hom, arrN_pullAlt_smul_right, smul_smul, ← mul_pow, inv_mul_cancel₀ hl0, one_pow,
      one_smul]
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
  refine (arrN_iter_affine Ht (-(lam • p)) hl0 j p).trans ?_
  have h0 : -(lam • p) + lam • p = 0 := by
    exact neg_add_cancel _
  rw [h0, abs_of_pos hlam]
  calc ‖iteratedFDeriv ℝ j Ht 0‖ * lam ^ j ≤ K * (lam ^ 3 * (5 * e)) * lam ^ j :=
        mul_le_mul_of_nonneg_right hjet (by positivity)
    _ = 5 * K * lam ^ (3 + j) * e := by rw [pow_add]; ring

end Approx
end EinsteinSmallDiameter
