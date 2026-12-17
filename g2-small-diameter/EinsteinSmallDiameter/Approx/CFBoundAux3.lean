import EinsteinSmallDiameter.Approx.CFBoundAux2
import EinsteinSmallDiameter.Assembly.PotentialDecay

/-!
# Unit-scale analytic bounds for the potentials (helper of `CFBound.lean`)

* `cfb_logNorm_bound`, `cfb_log_rhoAx_bound`: `|D^k log ρ_X| ≤ C ρ^{-k}`, `k = 1,2,3` (homogeneity and compactness of the
  unit circle).
* `cfb_array_unit`: for `Y` at distance `≥ 1/64` from the charges `(0,0,2j)`, `|arrayPot Y| ≤ C(1+log(1+ρ_Y))` and
  `|D^k arrayPot Y| ≤ C(1+ρ_Y)^{-k}` (`k = 1,2,3`), from `arrayPot_osc_decay` (`ρ_Y ≥ 1/2`) and compactness plus
  `2e_z`-periodicity (`ρ_Y ≤ 1/2`).
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials

section LogNorm

/-- Iterated derivative of a composition with a CLM, on an open set where `f` is smooth. -/
theorem cfb_iter_comp_right {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (g : G →L[ℝ] E) (x : G) (hx : g x ∈ U) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (f ∘ g) x‖ ≤ ‖iteratedFDeriv ℝ k f (g x)‖ * ‖g‖ ^ k := by
  have hU' : IsOpen (g ⁻¹' U) := hU.preimage g.continuous
  have h := g.iteratedFDerivWithin_comp_right (n := ∞) (s := U) hf hU.uniqueDiffOn hU'.uniqueDiffOn hx
    (i := k) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen _ hU' (show x ∈ g ⁻¹' U from hx), iteratedFDerivWithin_of_isOpen _ hU hx] at h
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp

/-- The set where `‖·‖` is smooth. -/
theorem cfb_logNorm_contDiffOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiffOn ℝ ∞ (fun u : E => Real.log ‖u‖) {u | u ≠ 0} := by
  intro u hu
  have hu' : u ≠ 0 := hu
  exact ((Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hu')).comp u (contDiffAt_norm ℝ hu')).contDiffWithinAt


open Metric in
theorem cfb_logNorm_sphere_bound (k : ℕ) : ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
    ‖iteratedFDeriv ℝ k (fun w : EuclideanSpace ℝ (Fin 2) => Real.log ‖w‖) u‖ ≤ C := by
  have hS : IsOpen {u : EuclideanSpace ℝ (Fin 2) | u ≠ 0} := isOpen_ne
  have hc := (cfb_logNorm_contDiffOn (E := EuclideanSpace ℝ (Fin 2))).continuousOn_iteratedFDerivWithin
    (m := k) (by exact_mod_cast le_top) hS.uniqueDiffOn
  have hc' : ContinuousOn (fun w : EuclideanSpace ℝ (Fin 2) =>
      iteratedFDeriv ℝ k (fun w : EuclideanSpace ℝ (Fin 2) => Real.log ‖w‖) w) {u | u ≠ 0} := by
    refine hc.congr (fun w hw => ?_)
    exact (iteratedFDerivWithin_of_isOpen _ hS hw).symm
  have hsph : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ {u | u ≠ 0} := by
    intro u hu
    have : ‖u‖ = 1 := by simpa using hu
    intro h; rw [h] at this; simp at this
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_bound_of_continuousOn
    (hc'.mono hsph)
  exact ⟨C, fun u hu => hC u (by simpa using hu)⟩

theorem cfb_logNorm_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
    ‖iteratedFDeriv ℝ k (fun w : EuclideanSpace ℝ (Fin 2) => Real.log ‖w‖) v‖ ≤ C * (‖v‖⁻¹) ^ k := by
  choose C hC using cfb_logNorm_sphere_bound
  refine ⟨∑ k ∈ Finset.range 4, |C k|, by positivity, ?_⟩
  intro v hv k hk1 hk3
  have hs : 0 < ‖v‖ := norm_pos_iff.2 hv
  set s := ‖v‖ with hsdef
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := s⁻¹ • ContinuousLinearMap.id ℝ _
  have hM : ‖M‖ ≤ s⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
    simp [M, norm_smul, abs_of_pos hs]
  have hMv : ‖M v‖ = 1 := by
    simp only [M, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hs)]
    exact inv_mul_cancel₀ hs.ne'
  have hev : (fun w : EuclideanSpace ℝ (Fin 2) => Real.log ‖w‖) =ᶠ[nhds v]
      fun w => (fun u : EuclideanSpace ℝ (Fin 2) => Real.log ‖u‖) (M w) + Real.log s := by
    have : {w : EuclideanSpace ℝ (Fin 2) | w ≠ 0} ∈ nhds v := isOpen_ne.mem_nhds hv
    filter_upwards [this] with w hw
    have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    simp only [M, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
    rw [Real.log_mul (inv_ne_zero hs.ne') hw', Real.log_inv]
    ring
  have hFM : ContDiffAt ℝ ∞ ((fun u : EuclideanSpace ℝ (Fin 2) => Real.log ‖u‖) ∘ M) v :=
    (cfb_logNorm_contDiffOn.contDiffAt (isOpen_ne.mem_nhds (by
      intro h; rw [h] at hMv; simp at hMv))).comp v M.contDiff.contDiffAt
  have h1 := (hev.iteratedFDeriv ℝ k).self_of_nhds
  rw [h1]
  have h2 : iteratedFDeriv ℝ k (fun w => (fun u : EuclideanSpace ℝ (Fin 2) => Real.log ‖u‖) (M w) + Real.log s) v =
      iteratedFDeriv ℝ k ((fun u : EuclideanSpace ℝ (Fin 2) => Real.log ‖u‖) ∘ M) v := by
    have hsum : (fun w => (fun u : EuclideanSpace ℝ (Fin 2) => Real.log ‖u‖) (M w) + Real.log s) =
        ((fun u : EuclideanSpace ℝ (Fin 2) => Real.log ‖u‖) ∘ M) + fun _ => Real.log s := rfl
    rw [hsum, iteratedFDeriv_add_apply (hFM.of_le (by exact_mod_cast le_top)) contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero]
  rw [h2]
  refine (cfb_iter_comp_right _ _ isOpen_ne cfb_logNorm_contDiffOn M v (by
    intro h; rw [h] at hMv; simp at hMv) k).trans ?_
  have hCk : C k ≤ ∑ j ∈ Finset.range 4, |C j| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega)))
  have h3 := hC k (M v) hMv
  calc ‖iteratedFDeriv ℝ k (fun w : EuclideanSpace ℝ (Fin 2) => Real.log ‖w‖) (M v)‖ * ‖M‖ ^ k
      ≤ (∑ j ∈ Finset.range 4, |C j|) * (s⁻¹) ^ k := by
        apply mul_le_mul (h3.trans hCk) (pow_le_pow_left₀ (norm_nonneg _) hM k) (by positivity) (by positivity)
    _ = _ := by rw [hsdef]

/-- Projection of `E3` onto the horizontal plane `(X⁴, X⁵)`. -/
noncomputable def projE32 : Assembly.Potentials.E3 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![X 0, X 1]
      map_add' := fun X Y => by ext i; fin_cases i <;> simp
      map_smul' := fun c X => by ext i; fin_cases i <;> simp }

theorem norm_projE32 (X : Assembly.Potentials.E3) : ‖projE32 X‖ = rhoAx X := by
  simp only [projE32, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, rhoAx]
  simp

theorem norm_projE32_le : ‖projE32‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun X => ?_)
  rw [norm_projE32, one_mul, rhoAx, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  apply Real.sqrt_le_sqrt
  simp
  nlinarith [sq_nonneg (X 2)]

theorem cfb_log_rhoAx_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : Assembly.Potentials.E3, 0 < rhoAx Y → ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
    ‖iteratedFDeriv ℝ k (fun Y => Real.log (rhoAx Y)) Y‖ ≤ C * (rhoAx Y)⁻¹ ^ k := by
  obtain ⟨C, hC0, hC⟩ := cfb_logNorm_bound
  refine ⟨C, hC0, fun Y hY k hk1 hk3 => ?_⟩
  have hne : projE32 Y ≠ 0 := by
    intro h; have := norm_projE32 Y; rw [h, norm_zero] at this; linarith
  have hfun : (fun Y => Real.log (rhoAx Y)) = (fun w : EuclideanSpace ℝ (Fin 2) => Real.log ‖w‖) ∘ projE32 := by
    funext Y; simp [norm_projE32]
  rw [hfun]
  refine (cfb_iter_comp_right _ _ isOpen_ne cfb_logNorm_contDiffOn projE32 Y hne k).trans ?_
  have h1 := hC (projE32 Y) hne k hk1 hk3
  rw [norm_projE32] at h1
  calc _ ≤ (C * (rhoAx Y)⁻¹ ^ k) * ‖projE32‖ ^ k := mul_le_mul h1 le_rfl (by positivity) (by positivity)
    _ ≤ (C * (rhoAx Y)⁻¹ ^ k) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_one₀ (norm_nonneg _) norm_projE32_le
    _ = _ := mul_one _

end LogNorm

section ArrayUnit

theorem arrayPot_shift (j : ℤ) (Y : Assembly.Potentials.E3) :
    arrayPot (Y + ((2 * j : ℝ)) • ez) = arrayPot Y := by
  have h1 : ∀ n : ℕ, ∀ Y : Assembly.Potentials.E3, arrayPot (Y + ((2 * (n : ℝ))) • ez) = arrayPot Y := by
    intro n
    induction n with
    | zero => intro Y; simp
    | succ n ih =>
      intro Y
      have : Y + (2 * ((n + 1 : ℕ) : ℝ)) • ez = (Y + (2 * (n : ℝ)) • ez) + (2 : ℝ) • ez := by
        rw [add_assoc, ← add_smul]; congr 2; push_cast; ring
      rw [this, arrayPot_periodic, ih]
  rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
  · simpa using h1 n Y
  · have := h1 n (Y + (2 * ((-(n : ℤ) : ℤ) : ℝ)) • ez)
    rw [show Y + (2 * ((-(n : ℤ) : ℤ) : ℝ)) • ez + (2 * (n : ℝ)) • ez = Y by
      rw [add_assoc, ← add_smul]; push_cast; simp] at this
    exact this.symm

theorem iteratedFDeriv_arrayPot_shift (j : ℤ) (k : ℕ) (Y : Assembly.Potentials.E3) :
    iteratedFDeriv ℝ k arrayPot (Y + ((2 * j : ℝ)) • ez) = iteratedFDeriv ℝ k arrayPot Y := by
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := arrayPot) k (((2 * j : ℝ)) • ez) Y
  have e : (fun z => arrayPot (z + ((2 * j : ℝ)) • ez)) = arrayPot := funext (arrayPot_shift j)
  rw [e] at h
  exact h.symm

open Metric in
theorem cfb_array_near_bound (k : ℕ) : ∃ M : ℝ, ∀ Y : Assembly.Potentials.E3, rhoAx Y ≤ 1 / 2 →
    (∀ j : ℤ, 1 / 64 ≤ ‖Y - ((2 * j : ℝ)) • ez‖) → ‖iteratedFDeriv ℝ k arrayPot Y‖ ≤ M := by
  let K : Set Assembly.Potentials.E3 := {Y | rhoAx Y ≤ 1 / 2 ∧ |Y 2| ≤ 1 ∧ 1 / 64 ≤ ‖Y‖ ∧
    1 / 64 ≤ ‖Y - (2 : ℝ) • ez‖ ∧ 1 / 64 ≤ ‖Y + (2 : ℝ) • ez‖}
  have hcont : Continuous (fun Y : Assembly.Potentials.E3 => Y 2) := (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have c1 : Continuous rhoAx := Assembly.PotentialDecay.continuous_rhoAx
      refine (isClosed_le c1 continuous_const).inter ((isClosed_le (continuous_abs.comp hcont) continuous_const).inter
        ((isClosed_le continuous_const continuous_norm).inter ((isClosed_le continuous_const
          (continuous_norm.comp (continuous_id.sub continuous_const))).inter
          (isClosed_le continuous_const (continuous_norm.comp (continuous_id.add continuous_const))))))
    · refine (Metric.isBounded_closedBall (x := (0 : Assembly.Potentials.E3)) (r := 2)).subset ?_
      intro Y hY
      obtain ⟨h1, h2, -⟩ := hY
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      have h3 : Y 0 ^ 2 + Y 1 ^ 2 ≤ 1 / 4 := by
        have h0 : 0 ≤ rhoAx Y := Real.sqrt_nonneg _
        have : rhoAx Y ^ 2 ≤ 1 / 4 := by nlinarith
        rwa [rhoAx, Real.sq_sqrt (by positivity)] at this
      have h4 : Y 2 ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Y 2), sq_abs (Y 2)]
      apply Real.sqrt_le_iff.2
      refine ⟨by norm_num, ?_⟩
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
  have hKc : K ⊆ chargesᶜ := by
    intro Y hY hc
    obtain ⟨j, rfl⟩ := hc
    obtain ⟨-, h2, h3, -⟩ := hY
    have hz : ((2 * j : ℝ) • ez) 2 = 2 * j := by simp [ez]
    rw [hz] at h2
    have hj : (j : ℝ) = 0 := by
      have : |(2 * j : ℝ)| ≤ 1 := h2
      have h' : |(j : ℝ)| < 1 := by rw [abs_mul] at this; norm_num at this; linarith
      have := abs_lt.1 h'
      have : j = 0 := by
        have a1 : (-1 : ℝ) < j := this.1
        have a2 : (j : ℝ) < 1 := this.2
        have : -1 < j := by exact_mod_cast a1
        have : j < 1 := by exact_mod_cast a2
        omega
      simp [this]
    rw [hj] at h3
    simp at h3
    linarith
  have hopen : IsOpen chargesᶜ := Assembly.Potentials.isClosed_charges.isOpen_compl
  have hcd : ContDiffOn ℝ ∞ arrayPot chargesᶜ := Assembly.Potentials.arrayPot_props.1.of_le (by exact_mod_cast le_top)
  have hc := hcd.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top) hopen.uniqueDiffOn
  have hc' : ContinuousOn (fun Y => iteratedFDeriv ℝ k arrayPot Y) chargesᶜ :=
    hc.congr (fun w hw => (iteratedFDerivWithin_of_isOpen _ hopen hw).symm)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc'.mono hKc)
  refine ⟨M, fun Y hρ hd => ?_⟩
  -- shift into `K`
  set j : ℤ := round (Y 2 / 2) with hj
  have hjb : |Y 2 / 2 - j| ≤ 1 / 2 := by rw [hj]; exact abs_sub_round _
  let Y' := Y - ((2 * j : ℝ)) • ez
  have hY' : Y' ∈ K := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have : rhoAx Y' = rhoAx Y := by
        simp only [rhoAx, Y', ez]; simp
      rw [this]; exact hρ
    · have : Y' 2 = Y 2 - 2 * j := by simp [Y', ez]
      rw [this]
      have : |Y 2 - 2 * j| = 2 * |Y 2 / 2 - j| := by
        rw [show Y 2 - 2 * (j : ℝ) = 2 * (Y 2 / 2 - j) by ring, abs_mul]; norm_num
      rw [this]; linarith
    · have := hd j; simpa [Y'] using this
    · have := hd (j + 1)
      have e : Y' - (2 : ℝ) • ez = Y - ((2 * ((j + 1 : ℤ) : ℝ))) • ez := by
        simp only [Y']; push_cast; module
      rw [e]; exact this
    · have := hd (j - 1)
      have e : Y' + (2 : ℝ) • ez = Y - ((2 * ((j - 1 : ℤ) : ℝ))) • ez := by
        simp only [Y']; push_cast; module
      rw [e]; exact this
  have h1 := hM Y' hY'
  have e : Y = Y' + ((2 * j : ℝ)) • ez := by simp [Y']
  rw [e, iteratedFDeriv_arrayPot_shift]
  exact h1

theorem cfb_exp_decay (k : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ ρ : ℝ, 1 / 2 ≤ ρ → Real.exp (-Real.pi * ρ) ≤ D * (1 + ρ)⁻¹ ^ k := by
  refine ⟨(k.factorial : ℝ) * 3 ^ k, by positivity, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have h1 : (Real.pi * ρ) ^ k / k.factorial ≤ Real.exp (Real.pi * ρ) :=
    Real.pow_div_factorial_le_exp _ (by positivity) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h2 : Real.exp (-Real.pi * ρ) = (Real.exp (Real.pi * ρ))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  rw [h2]
  have h3 : (Real.exp (Real.pi * ρ))⁻¹ ≤ k.factorial / (Real.pi * ρ) ^ k := by
    rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    rw [div_le_iff₀ hf] at h1
    linarith
  refine h3.trans ?_
  have h4 : (ρ)⁻¹ ^ k ≤ 3 ^ k * (1 + ρ)⁻¹ ^ k := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hρ0 (by linarith)]
    nlinarith
  calc (k.factorial : ℝ) / (Real.pi * ρ) ^ k = k.factorial * (Real.pi ^ k)⁻¹ * ρ⁻¹ ^ k := by
        rw [mul_pow, div_eq_mul_inv, mul_inv, inv_pow, mul_assoc]
    _ ≤ k.factorial * 1 * (3 ^ k * (1 + ρ)⁻¹ ^ k) := by
        apply mul_le_mul _ h4 (by positivity) (by positivity)
        have : (Real.pi ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hpi)
        nlinarith
    _ = _ := by ring

theorem contDiffAt_log_rhoAx (Y : Assembly.Potentials.E3) (hY : 0 < rhoAx Y) :
    ContDiffAt ℝ ∞ (fun Y => Real.log (rhoAx Y)) Y := by
  have hne : projE32 Y ≠ 0 := by
    intro h; have := norm_projE32 Y; rw [h, norm_zero] at this; linarith
  have hfun : (fun Y => Real.log (rhoAx Y)) = (fun w : EuclideanSpace ℝ (Fin 2) => Real.log ‖w‖) ∘ projE32 := by
    funext Y; simp [norm_projE32]
  rw [hfun]
  exact (cfb_logNorm_contDiffOn.contDiffAt (isOpen_ne.mem_nhds hne)).comp Y projE32.contDiff.contDiffAt

theorem cfb_array_far : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : Assembly.Potentials.E3, 1 / 2 ≤ rhoAx Y →
    |arrayPot Y| ≤ C * (1 + Real.log (1 + rhoAx Y)) ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      ‖iteratedFDeriv ℝ k arrayPot Y‖ ≤ C * (1 + rhoAx Y)⁻¹ ^ k := by
  obtain ⟨Cu, hCu⟩ := Assembly.Potentials.arrayPot_osc_decay
  obtain ⟨CL, hCL0, hCL⟩ := cfb_log_rhoAx_bound
  choose D hD0 hD using cfb_exp_decay
  have hγ := abs_nonneg Real.eulerMascheroniConstant
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hl4 := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  refine ⟨(|Cu| + 2 * Real.log 2 + 2 * Real.log 4 + 2 * |Real.eulerMascheroniConstant| + 2) +
    ∑ k ∈ Finset.range 4, (|Cu| * D k + 2 * CL * 3 ^ k),
    add_nonneg (by positivity) (Finset.sum_nonneg (fun k _ => by have := hD0 k; positivity)), fun Y hY => ?_⟩
  have hρ : 0 < rhoAx Y := by linarith
  set ρ := rhoAx Y with hρdef
  have hYn : Y ∉ charges := fun hc => by have := Assembly.PotentialDecay.rhoAx_charge hc; linarith
  set U : Assembly.Potentials.E3 → ℝ := fun Y => arrayPot Y - (2 * Real.log (rhoAx Y / 4) +
    2 * Real.eulerMascheroniConstant) with hU
  have hopen : IsOpen chargesᶜ := Assembly.Potentials.isClosed_charges.isOpen_compl
  have hcd : ContDiffOn ℝ ∞ arrayPot chargesᶜ := Assembly.Potentials.arrayPot_props.1.of_le (by exact_mod_cast le_top)
  have hAP : ContDiffAt ℝ ∞ arrayPot Y := hcd.contDiffAt (hopen.mem_nhds hYn)
  have hLd := contDiffAt_log_rhoAx Y hρ
  have hpos : ∀ᶠ Y' in nhds Y, 0 < rhoAx Y' :=
    Assembly.PotentialDecay.continuous_rhoAx.continuousAt.eventually (lt_mem_nhds hρ)
  have hlogeq : ∀ᶠ Y' in nhds Y, Real.log (rhoAx Y' / 4) = Real.log (rhoAx Y') - Real.log 4 := by
    filter_upwards [hpos] with Y' h
    rw [Real.log_div h.ne' (by norm_num)]
  have hUd : ContDiffAt ℝ ∞ U Y := by
    have : U =ᶠ[nhds Y] fun Y' => arrayPot Y' - (2 * (Real.log (rhoAx Y') - Real.log 4) +
        2 * Real.eulerMascheroniConstant) := by
      filter_upwards [hlogeq] with Y' h
      simp only [hU, h]
    refine ContDiffAt.congr_of_eventuallyEq ?_ this
    exact hAP.sub (((hLd.sub contDiffAt_const).const_smul (2 : ℝ)).add contDiffAt_const)
  have hsplit : arrayPot =ᶠ[nhds Y] (U + (2 : ℝ) • fun Y => Real.log (rhoAx Y)) +
      fun _ => (-(2 * Real.log 4) + 2 * Real.eulerMascheroniConstant) := by
    filter_upwards [hlogeq] with Y' h
    simp only [hU, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hinv : ∀ k : ℕ, ρ⁻¹ ^ k ≤ 3 ^ k * (1 + ρ)⁻¹ ^ k := by
    intro k
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hρ (by linarith)]
    nlinarith
  have hexp1 : Real.exp (-Real.pi * ρ) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  have hP : 0 < (1 + ρ)⁻¹ := by positivity
  have hsum : ∀ k ∈ Finset.range 4, 0 ≤ |Cu| * D k + 2 * CL * 3 ^ k := fun k _ => by
    have := hD0 k; positivity
  have hle : ∀ k ∈ Finset.range 4, (|Cu| * D k + 2 * CL * 3 ^ k) ≤
      ∑ k ∈ Finset.range 4, (|Cu| * D k + 2 * CL * 3 ^ k) :=
    fun k hk => Finset.single_le_sum (f := fun k => |Cu| * D k + 2 * CL * 3 ^ k) hsum hk
  refine ⟨?_, fun k hk1 hk3 => ?_⟩
  · -- order zero
    have h0 := hCu 0 (by norm_num) Y hY
    simp only [norm_iteratedFDeriv_zero] at h0
    have hUY : |U Y| ≤ |Cu| := by
      have : |U Y| ≤ Cu * Real.exp (-Real.pi * ρ) := h0
      calc |U Y| ≤ Cu * Real.exp (-Real.pi * ρ) := this
        _ ≤ |Cu| * Real.exp (-Real.pi * ρ) := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |Cu| * 1 := mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)
        _ = |Cu| := mul_one _
    have hlog : |Real.log ρ| ≤ Real.log (1 + ρ) + Real.log 2 := by
      have h1 : Real.log ρ ≤ Real.log (1 + ρ) := Real.log_le_log hρ (by linarith)
      have h2 : -Real.log 2 ≤ Real.log ρ := by
        rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) (by linarith)
      have h3 : 0 ≤ Real.log (1 + ρ) := Real.log_nonneg (by linarith)
      rw [abs_le]; constructor <;> linarith
    have e : arrayPot Y = U Y + (2 * (Real.log ρ - Real.log 4) + 2 * Real.eulerMascheroniConstant) := by
      simp only [hU]; rw [Real.log_div hρ.ne' (by norm_num)]; ring
    rw [e]
    have hl1p : 0 ≤ Real.log (1 + ρ) := Real.log_nonneg (by linarith)
    have hab : |2 * (Real.log ρ - Real.log 4) + 2 * Real.eulerMascheroniConstant| ≤
        2 * (Real.log (1 + ρ) + Real.log 2) + 2 * Real.log 4 + 2 * |Real.eulerMascheroniConstant| := by
      have := abs_add_le (2 * (Real.log ρ - Real.log 4)) (2 * Real.eulerMascheroniConstant)
      have h2 : |2 * (Real.log ρ - Real.log 4)| ≤ 2 * (Real.log (1 + ρ) + Real.log 2) + 2 * Real.log 4 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := abs_sub (Real.log ρ) (Real.log 4)
        rw [abs_of_pos hl4] at this
        nlinarith
      have h3 : |2 * Real.eulerMascheroniConstant| = 2 * |Real.eulerMascheroniConstant| := by
        rw [abs_mul]; norm_num
      linarith
    have hS : 0 ≤ ∑ k ∈ Finset.range 4, (|Cu| * D k + 2 * CL * 3 ^ k) := Finset.sum_nonneg hsum
    calc |U Y + (2 * (Real.log ρ - Real.log 4) + 2 * Real.eulerMascheroniConstant)|
        ≤ |U Y| + |2 * (Real.log ρ - Real.log 4) + 2 * Real.eulerMascheroniConstant| := abs_add_le _ _
      _ ≤ _ := by
        have k1 := mul_nonneg hS (by linarith : 0 ≤ 1 + Real.log (1 + ρ))
        have k2 := mul_nonneg (by positivity : 0 ≤ |Cu| + 2 * Real.log 2 + 2 * Real.log 4 +
          2 * |Real.eulerMascheroniConstant|) hl1p
        nlinarith
  · -- orders 1..3
    have hev := (hsplit.iteratedFDeriv ℝ k).self_of_nhds
    have hg : ContDiffAt ℝ k ((2 : ℝ) • fun Y => Real.log (rhoAx Y)) Y :=
      (hLd.const_smul (2 : ℝ)).of_le (by exact_mod_cast le_top)
    have hUk : ContDiffAt ℝ k U Y := hUd.of_le (by exact_mod_cast le_top)
    have hf1 : ContDiffAt ℝ k (U + (2 : ℝ) • fun Y => Real.log (rhoAx Y)) Y := hUk.add hg
    rw [hev, iteratedFDeriv_add_apply hf1 contDiffAt_const,
      iteratedFDeriv_add_apply (f := U) (g := (2 : ℝ) • fun Y => Real.log (rhoAx Y)) hUk hg,
      iteratedFDeriv_const_smul_apply (hLd.of_le (by exact_mod_cast le_top)),
      iteratedFDeriv_const_of_ne (by omega)]
    simp only [Pi.add_apply, Pi.zero_apply, add_zero]
    have h1 := hCu k (by omega) Y hY
    have h2 := hCL Y hρ k hk1 hk3
    have h3 := hD k ρ hY
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have hk' : (|Cu| * D k + 2 * CL * 3 ^ k) * (1 + ρ)⁻¹ ^ k ≤
        (∑ k ∈ Finset.range 4, (|Cu| * D k + 2 * CL * 3 ^ k)) * (1 + ρ)⁻¹ ^ k :=
      mul_le_mul_of_nonneg_right (hle k (Finset.mem_range.2 (by omega))) (by positivity)
    have h4 : ‖iteratedFDeriv ℝ k U Y‖ ≤ |Cu| * (D k * (1 + ρ)⁻¹ ^ k) := by
      calc _ ≤ Cu * Real.exp (-Real.pi * ρ) := h1
        _ ≤ |Cu| * Real.exp (-Real.pi * ρ) := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |Cu| * (D k * (1 + ρ)⁻¹ ^ k) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    have h5 : ‖(2 : ℝ)‖ * ‖iteratedFDeriv ℝ k (fun Y => Real.log (rhoAx Y)) Y‖ ≤
        2 * CL * 3 ^ k * (1 + ρ)⁻¹ ^ k := by
      have : ‖(2 : ℝ)‖ = 2 := by norm_num
      rw [this]
      calc 2 * ‖iteratedFDeriv ℝ k (fun Y => Real.log (rhoAx Y)) Y‖ ≤ 2 * (CL * ρ⁻¹ ^ k) := by linarith
        _ ≤ 2 * (CL * (3 ^ k * (1 + ρ)⁻¹ ^ k)) := by
            have := hinv k; nlinarith [mul_le_mul_of_nonneg_left this hCL0]
        _ = _ := by ring
    have hC0 : 0 ≤ |Cu| + 2 * Real.log 2 + 2 * Real.log 4 + 2 * |Real.eulerMascheroniConstant| + 2 := by positivity
    have := mul_nonneg hC0 (pow_nonneg hP.le k)
    rw [add_mul]
    nlinarith

/-- **Unit-scale bounds of the array potential** away from the charges (distance `≥ 1/64`):
`|𝔥(Y)| ≤ C(1 + log(1+ρ_Y))`, `|D^k𝔥(Y)| ≤ C(1+ρ_Y)^{-k}` for `k = 1,2,3`. -/
theorem cfb_array_unit : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : Assembly.Potentials.E3,
    (∀ j : ℤ, 1 / 64 ≤ ‖Y - ((2 * j : ℝ)) • ez‖) →
    |arrayPot Y| ≤ C * (1 + Real.log (1 + rhoAx Y)) ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      ‖iteratedFDeriv ℝ k arrayPot Y‖ ≤ C * (1 + rhoAx Y)⁻¹ ^ k := by
  obtain ⟨Cf, hCf0, hCf⟩ := cfb_array_far
  choose M hM using cfb_array_near_bound
  refine ⟨Cf + ∑ k ∈ Finset.range 4, |M k| * (3 / 2) ^ k, add_nonneg hCf0 (Finset.sum_nonneg (fun k _ => by positivity)),
    fun Y hd => ?_⟩
  have hS : 0 ≤ ∑ k ∈ Finset.range 4, |M k| * (3 / 2) ^ k := Finset.sum_nonneg (fun k _ => by positivity)
  have hρ0 : 0 ≤ rhoAx Y := Real.sqrt_nonneg _
  by_cases hρ : 1 / 2 ≤ rhoAx Y
  · obtain ⟨h0, hk⟩ := hCf Y hρ
    refine ⟨?_, fun k hk1 hk3 => ?_⟩
    · have l0 : 0 ≤ Real.log (1 + rhoAx Y) := Real.log_nonneg (by linarith)
      have := mul_nonneg hS (by linarith : 0 ≤ 1 + Real.log (1 + rhoAx Y))
      nlinarith
    · have := mul_nonneg hS (pow_nonneg (inv_nonneg.2 (by linarith : 0 ≤ 1 + rhoAx Y)) k)
      have := hk k hk1 hk3
      nlinarith
  · push_neg at hρ
    have hρ' : rhoAx Y ≤ 1 / 2 := hρ.le
    have hP : (2 / 3 : ℝ) ≤ (1 + rhoAx Y)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hnear : ∀ k ∈ Finset.range 4, |M k| * (3 / 2) ^ k ≤ ∑ k ∈ Finset.range 4, |M k| * (3 / 2) ^ k :=
      fun k hk => Finset.single_le_sum (f := fun k => |M k| * (3 / 2) ^ k) (fun k _ => by positivity) hk
    refine ⟨?_, fun k hk1 hk3 => ?_⟩
    · have := hM 0 Y hρ' hd
      simp only [norm_iteratedFDeriv_zero] at this
      have l0 : 0 ≤ Real.log (1 + rhoAx Y) := Real.log_nonneg (by linarith)
      have h1 : |arrayPot Y| ≤ |M 0| := this.trans (le_abs_self _)
      have h2 := hnear 0 (by simp)
      simp at h2
      have := mul_nonneg hCf0 (by linarith : 0 ≤ 1 + Real.log (1 + rhoAx Y))
      have := mul_nonneg hS l0
      nlinarith
    · have h1 := hM k Y hρ' hd
      have h2 := hnear k (Finset.mem_range.2 (by omega))
      have h3 : (2 / 3 : ℝ) ^ k ≤ (1 + rhoAx Y)⁻¹ ^ k := pow_le_pow_left₀ (by norm_num) hP k
      have h4 : (3 / 2 : ℝ) ^ k * (2 / 3) ^ k = 1 := by rw [← mul_pow]; norm_num
      have h5 : ‖iteratedFDeriv ℝ k arrayPot Y‖ ≤ |M k| * (3 / 2) ^ k * (1 + rhoAx Y)⁻¹ ^ k := by
        calc _ ≤ |M k| := h1.trans (le_abs_self _)
          _ = |M k| * ((3 / 2) ^ k * (2 / 3) ^ k) := by rw [h4, mul_one]
          _ = |M k| * (3 / 2) ^ k * (2 / 3) ^ k := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
      have h6 := mul_le_mul_of_nonneg_right h2 (pow_nonneg (inv_nonneg.2 (by linarith : 0 ≤ 1 + rhoAx Y)) k)
      have := mul_nonneg hCf0 (pow_nonneg (inv_nonneg.2 (by linarith : 0 ≤ 1 + rhoAx Y)) k)
      nlinarith

end ArrayUnit

end EinsteinSmallDiameter.Approx.BulkTorsion
