import EinsteinSmallDiameter.Approx.CFBoundAux3

/-!
# Unit-scale analytic bounds for the base part and the cut-offs (helper of `CFBound.lean`)

* `cutN`, `cutN_bound`, `chiX_bound`: derivatives (orders `≤ 3`) of the cut-offs `χ(ρ_X/ρ₀)` are `≤ C ρ₀^{-k}`.
* `Ssum_bound` (`S = Σ_λ χ(8|x−λ|)`) and `greenR1_bound` (the regularised unit Green function): all derivatives of orders `≤ 3`
  are bounded on `ℝ²` (local finiteness, periodicity and compactness).
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials

section Cut

/-- `v ↦ χ(‖v‖)` on `ℝ²` (smooth, compactly supported). -/
noncomputable def cutN {E : Type*} [NormedAddCommGroup E] (v : E) : ℝ := cutoff ‖v‖

theorem contDiff_cutN {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiff ℝ ∞ (cutN (E := E)) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    have : (cutN (E := E)) =ᶠ[nhds 0] fun _ => (1 : ℝ) := by
      have : Metric.ball (0 : E) 1 ∈ nhds (0 : E) := Metric.ball_mem_nhds _ one_pos
      filter_upwards [this] with w hw
      simp only [cutN]
      have : ‖w‖ < 1 := by simpa using hw
      exact cutoff_of_le this.le
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact cutoff_contDiff.contDiffAt.comp v (contDiffAt_norm ℝ hv)

theorem hasCompactSupport_cutN {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] :
    HasCompactSupport (cutN (E := E)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 2) ?_
  intro v hv
  by_contra h
  apply hv
  simp only [cutN]
  rw [mem_closedBall_zero_iff] at h
  push_neg at h
  exact cutoff_of_ge h.le


theorem cutN_bound : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ k ≤ 3, ∀ v : EuclideanSpace ℝ (Fin 2),
    ‖iteratedFDeriv ℝ k (cutN (E := EuclideanSpace ℝ (Fin 2))) v‖ ≤ Cf :=
  hasCompactSupport_cutN.exists_bound_iteratedFDeriv contDiff_cutN 3

theorem cutN_comp_bound : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ (N : Assembly.Potentials.E3 →L[ℝ] EuclideanSpace ℝ (Fin 2)),
    ∀ k ≤ 3, ∀ x : Assembly.Potentials.E3, ‖iteratedFDeriv ℝ k (cutN ∘ N) x‖ ≤ Cf * ‖N‖ ^ k := by
  obtain ⟨Cf, hC0, hC⟩ := cutN_bound
  refine ⟨Cf, hC0, fun N k hk x => ?_⟩
  rw [N.iteratedFDeriv_comp_right contDiff_cutN x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hC k hk _) (by positivity)

/-- The cut-off in the transverse coordinates, `χ(ρ_X/ρ₀)`, as a composition `cutN ∘ (ρ₀⁻¹ • proj)`. -/
theorem chiX_eq (ρ0 : ℝ) (hρ0 : 0 < ρ0) :
    (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / ρ0)) =
      cutN ∘ ((ρ0⁻¹ : ℝ) • projE32 : Assembly.Potentials.E3 →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  funext X
  simp only [Function.comp_apply, cutN, ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hρ0), norm_projE32]
  rw [div_eq_inv_mul]

theorem contDiff_chiX (ρ0 : ℝ) (hρ0 : 0 < ρ0) :
    ContDiff ℝ ∞ (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / ρ0)) := by
  rw [chiX_eq ρ0 hρ0]
  exact contDiff_cutN.comp (((ρ0⁻¹ : ℝ) • projE32 : Assembly.Potentials.E3 →L[ℝ] EuclideanSpace ℝ (Fin 2)).contDiff)

theorem chiX_bound : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ ρ0 : ℝ, 0 < ρ0 → ∀ k ≤ 3, ∀ X : Assembly.Potentials.E3,
    ‖iteratedFDeriv ℝ k (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / ρ0)) X‖ ≤ Cf * ρ0⁻¹ ^ k := by
  obtain ⟨Cf, hC0, hC⟩ := cutN_comp_bound
  refine ⟨Cf, hC0, fun ρ0 hρ0 k hk X => ?_⟩
  rw [chiX_eq ρ0 hρ0]
  refine (hC _ k hk X).trans ?_
  have hN : ‖((ρ0⁻¹ : ℝ) • projE32 : Assembly.Potentials.E3 →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ ρ0⁻¹ := by
    refine (norm_smul_le (ρ0⁻¹ : ℝ) projE32).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ0)]
    calc ρ0⁻¹ * ‖projE32‖ ≤ ρ0⁻¹ * 1 := mul_le_mul_of_nonneg_left norm_projE32_le (by positivity)
      _ = ρ0⁻¹ := mul_one _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hN k) hC0


theorem cutN_comp_boundG {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (N : G →L[ℝ] EuclideanSpace ℝ (Fin 2)) : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ k ≤ 3, ∀ x : G,
    ‖iteratedFDeriv ℝ k (cutN ∘ N) x‖ ≤ Cf * ‖N‖ ^ k := by
  obtain ⟨Cf, hC0, hC⟩ := cutN_bound
  refine ⟨Cf, hC0, fun k hk x => ?_⟩
  rw [N.iteratedFDeriv_comp_right contDiff_cutN x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hC k hk _) (by positivity)

end Cut

section Lattice

/-- `S(x) = Σ_λ χ(8|x − λ|)`. -/
noncomputable def Ssum (x : E2) : ℝ := ∑' mn : ℤ × ℤ, cutoff (8 * ‖x - latPt mn‖)

theorem latPt_far (a b : ℤ × ℤ) (hab : b ≠ a) (x' : E2) :
    1 ≤ ‖x' - latPt b‖ + ‖x' - latPt a‖ := by
  have h1 := one_le_norm_latPt (a - b) (sub_ne_zero.2 hab.symm)
  have e : latPt a - latPt b = (x' - latPt b) - (x' - latPt a) := by abel
  rw [← latPt_sub, e] at h1
  exact h1.trans (norm_sub_le _ _)

theorem Ssum_single (a : ℤ × ℤ) (x' : E2) (h : ‖x' - latPt a‖ < 5 / 8) :
    Ssum x' = cutN ((8 : ℝ) • (x' - latPt a)) := by
  unfold Ssum
  rw [tsum_eq_single a]
  · simp only [cutN, norm_smul, Real.norm_eq_abs]; norm_num
  · intro b hb
    have := latPt_far a b hb x'
    exact cutoff_of_ge (by linarith)

theorem Ssum_zero (x' : E2) (h : ∀ a : ℤ × ℤ, 3 / 8 ≤ ‖x' - latPt a‖) : Ssum x' = 0 := by
  unfold Ssum
  rw [tsum_congr (fun a => cutoff_of_ge (by linarith [h a] : (2 : ℝ) ≤ 8 * ‖x' - latPt a‖))]
  simp

theorem Ssum_loc (x : E2) :
    (∃ a : ℤ × ℤ, ‖x - latPt a‖ < 1 / 2 ∧
      (fun x' : E2 => Ssum x') =ᶠ[nhds x] fun x' => cutN ((8 : ℝ) • (x' - latPt a))) ∨
    (∀ a : ℤ × ℤ, 1 / 2 ≤ ‖x - latPt a‖) ∧ (fun x' : E2 => Ssum x') =ᶠ[nhds x] fun _ => (0 : ℝ) := by
  by_cases h : ∃ a : ℤ × ℤ, ‖x - latPt a‖ < 1 / 2
  · left
    obtain ⟨a, ha⟩ := h
    refine ⟨a, ha, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 8)] with x' hx'
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    refine Ssum_single a x' ?_
    have := norm_add_le (x' - x) (x - latPt a)
    rw [show x' - x + (x - latPt a) = x' - latPt a by abel] at this
    linarith
  · right
    push_neg at h
    refine ⟨h, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 8)] with x' hx'
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    refine Ssum_zero x' (fun a => ?_)
    have := norm_sub_norm_le (x - latPt a) (x - x')
    have e : x - latPt a - (x - x') = x' - latPt a := by abel
    rw [e, norm_sub_rev x x'] at this
    linarith [h a]

theorem contDiffAt_Ssum (x : E2) : ContDiffAt ℝ ∞ Ssum x := by
  rcases Ssum_loc x with ⟨a, -, hev⟩ | ⟨-, hev⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact (contDiff_cutN.contDiffAt).comp x
      (((contDiff_id.sub contDiff_const).const_smul (8 : ℝ) : ContDiff ℝ ∞ fun x' : E2 => (8 : ℝ) • (x' - latPt a)).contDiffAt)
  · exact contDiffAt_const.congr_of_eventuallyEq hev

theorem Ssum_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ 3, ∀ x : E2, ‖iteratedFDeriv ℝ k Ssum x‖ ≤ C := by
  let N8 : E2 →L[ℝ] E2 := (8 : ℝ) • ContinuousLinearMap.id ℝ E2
  obtain ⟨Cf, hC0, hC⟩ := cutN_comp_boundG N8
  have hN8 : ‖N8‖ ≤ 8 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun w => ?_)
    simp [N8, norm_smul]
  refine ⟨Cf * (1 + 8 ^ 3), by positivity, fun k hk x => ?_⟩
  have hb : ∀ k ≤ 3, Cf * ‖N8‖ ^ k ≤ Cf * (1 + 8 ^ 3) := by
    intro k hk
    have h1 : ‖N8‖ ^ k ≤ 8 ^ k := pow_le_pow_left₀ (norm_nonneg _) hN8 k
    have h2 : (8 : ℝ) ^ k ≤ 8 ^ 3 := pow_le_pow_right₀ (by norm_num) hk
    exact mul_le_mul_of_nonneg_left (by linarith) hC0
  rcases Ssum_loc x with ⟨a, -, hev⟩ | ⟨-, hev⟩
  · have h1 := (hev.iteratedFDeriv ℝ k).self_of_nhds
    have e : (fun x' : E2 => cutN ((8 : ℝ) • (x' - latPt a))) = fun x' => (cutN ∘ N8) (x' - latPt a) := by
      funext x'; simp [N8]
    rw [h1, e, iteratedFDeriv_comp_sub]
    exact (hC k hk _).trans (hb k hk)
  · have h1 := (hev.iteratedFDeriv ℝ k).self_of_nhds
    rw [h1]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp; positivity
    · rw [iteratedFDeriv_const_of_ne (by omega)]; simp; positivity


/-- `green1` has bounded derivatives (orders `≤ 3`) at distance `≥ 1/16` from the lattice (periodicity and compactness). -/
theorem green1_far_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ 3, ∀ x : E2, (∀ a : ℤ × ℤ, 1 / 16 ≤ ‖x - latPt a‖) →
    ‖iteratedFDeriv ℝ k green1 x‖ ≤ C := by
  obtain ⟨C0, -, -, hG, -, -⟩ := green1_spec
  let K : Set E2 := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧
    ∀ a ∈ ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)), 1 / 16 ≤ ‖x - latPt a‖}
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have c0 : Continuous fun x : E2 => x 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
      have c1 : Continuous fun x : E2 => x 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
      have : K = {x | 0 ≤ x 0} ∩ {x | x 0 ≤ 1} ∩ {x | 0 ≤ x 1} ∩ {x | x 1 ≤ 1} ∩
          ⋂ a ∈ ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)), {x : E2 | 1 / 16 ≤ ‖x - latPt a‖} := by
        ext x; simp only [K, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]; tauto
      rw [this]
      refine ((((isClosed_le continuous_const c0).inter (isClosed_le c0 continuous_const)).inter
        (isClosed_le continuous_const c1)).inter (isClosed_le c1 continuous_const)).inter ?_
      exact isClosed_biInter (fun a _ => isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
    · refine (Metric.isBounded_closedBall (x := (0 : E2)) (r := 2)).subset ?_
      intro x hx
      obtain ⟨h0, h1, h2, h3, -⟩ := hx
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      apply Real.sqrt_le_iff.2
      refine ⟨by norm_num, ?_⟩
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
  have hKs : K ⊆ (rectLattice 1 1)ᶜ := by
    intro x hx hl
    obtain ⟨mn, rfl⟩ := (mem_rect_iff x).1 hl
    obtain ⟨h0, h1, h2, h3, h4⟩ := hx
    have e0 : (latPt mn) 0 = mn.1 := by simp [latPt]
    have e1 : (latPt mn) 1 = mn.2 := by simp [latPt]
    rw [e0] at h0 h1
    rw [e1] at h2 h3
    have a1 : mn.1 = 0 ∨ mn.1 = 1 := by
      have : (0 : ℤ) ≤ mn.1 := by exact_mod_cast h0
      have : mn.1 ≤ 1 := by exact_mod_cast h1
      omega
    have a2 : mn.2 = 0 ∨ mn.2 = 1 := by
      have : (0 : ℤ) ≤ mn.2 := by exact_mod_cast h2
      have : mn.2 ≤ 1 := by exact_mod_cast h3
      omega
    have hm : mn ∈ ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℤ × ℤ)) := by
      rcases a1 with a | a <;> rcases a2 with b | b <;> simp [Prod.ext_iff, a, b]
    have := h4 mn hm
    simp at this
    linarith
  have hopen : IsOpen (rectLattice 1 1 : Set E2)ᶜ := (FormsAuxGreen.isClosed_lat).isOpen_compl
  have hGk : ContDiffOn ℝ ∞ green1 (rectLattice 1 1)ᶜ := hG
  have hcK : ∀ k : ℕ, ContinuousOn (fun x => iteratedFDeriv ℝ k green1 x) (rectLattice 1 1)ᶜ := fun k => by
    have hc := hGk.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top) hopen.uniqueDiffOn
    exact hc.congr (fun w hw => (iteratedFDerivWithin_of_isOpen _ hopen hw).symm)
  have hb : ∀ k : ℕ, ∃ M : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ k green1 x‖ ≤ M := fun k =>
    hKc.exists_bound_of_continuousOn ((hcK k).mono hKs)
  choose M hM using hb
  refine ⟨∑ k ∈ Finset.range 4, |M k|, by positivity, fun k hk x hx => ?_⟩
  set m1 : ℤ := ⌊x 0⌋ with hm1
  set m2 : ℤ := ⌊x 1⌋ with hm2
  let x' : E2 := x - latPt (m1, m2)
  have hper : ∀ z : E2, green1 (z + latPt (m1, m2)) = green1 z := fun z => green1_latPt z (m1, m2)
  have e : (fun z => green1 (z + latPt (m1, m2))) = green1 := funext hper
  have hit : iteratedFDeriv ℝ k green1 x = iteratedFDeriv ℝ k green1 x' := by
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := green1) k (latPt (m1, m2)) x'
    rw [e] at h
    rw [h]; congr 1; simp [x']
  have hx'K : x' ∈ K := by
    have c0 : x' 0 = x 0 - m1 := by simp [x', latPt]
    have c1 : x' 1 = x 1 - m2 := by simp [x', latPt]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [c0]; linarith [Int.floor_le (x 0)]
    · rw [c0]; linarith [Int.lt_floor_add_one (x 0)]
    · rw [c1]; linarith [Int.floor_le (x 1)]
    · rw [c1]; linarith [Int.lt_floor_add_one (x 1)]
    · intro a _
      have := hx ((a.1 + m1, a.2 + m2))
      have e2 : x - latPt (a.1 + m1, a.2 + m2) = x' - latPt a := by
        simp only [x']; ext i; fin_cases i <;> simp [latPt] <;> ring
      rw [e2] at this; exact this
  rw [hit]
  refine (hM k x' hx'K).trans ?_
  exact Finset.single_le_sum (f := fun k => |M k|) (fun k _ => abs_nonneg _) (Finset.mem_range.2 (by omega)) |> (le_abs_self _).trans

/-- `h(v) = χ(8|v|) log|v|`. -/
noncomputable def hlog (v : E2) : ℝ := cutoff (8 * ‖v‖) * Real.log ‖v‖

theorem contDiffOn_hlog : ContDiffOn ℝ ∞ hlog {v : E2 | v ≠ 0} := by
  intro v hv
  have hv' : v ≠ 0 := hv
  refine ContDiffAt.contDiffWithinAt ?_
  unfold hlog
  have hn : ContDiffAt ℝ ∞ (fun w : E2 => ‖w‖) v := contDiffAt_norm ℝ hv'
  exact (cutoff_contDiff.contDiffAt.comp v (contDiffAt_const.mul hn)).mul
    ((Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hv')).comp v hn)

theorem hlog_bound : ∃ C : ℝ, ∀ k ≤ 3, ∀ v : E2, 1 / 8 ≤ ‖v‖ → ‖v‖ ≤ 1 / 2 → ‖iteratedFDeriv ℝ k hlog v‖ ≤ C := by
  have hS : IsOpen {v : E2 | v ≠ 0} := isOpen_ne
  have hcK : ∀ k : ℕ, ContinuousOn (fun x => iteratedFDeriv ℝ k hlog x) {v : E2 | v ≠ 0} := fun k => by
    have hc := contDiffOn_hlog.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top) hS.uniqueDiffOn
    exact hc.congr (fun w hw => (iteratedFDerivWithin_of_isOpen _ hS hw).symm)
  let A : Set E2 := {v | 1 / 8 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 / 2}
  have hA : IsCompact A := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    · exact (Metric.isBounded_closedBall (x := (0 : E2)) (r := 1 / 2)).subset (fun v hv => by
        simpa using hv.2)
  have hAs : A ⊆ {v : E2 | v ≠ 0} := fun v hv h0 => by
    have := hv.1; rw [h0, norm_zero] at this; linarith
  have hb : ∀ k : ℕ, ∃ M : ℝ, ∀ x ∈ A, ‖iteratedFDeriv ℝ k hlog x‖ ≤ M := fun k =>
    hA.exists_bound_of_continuousOn ((hcK k).mono hAs)
  choose M hM using hb
  refine ⟨∑ k ∈ Finset.range 4, |M k|, fun k hk v h1 h2 => ?_⟩
  refine (hM k v ⟨h1, h2⟩).trans ?_
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |M k|) (fun k _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega)))

/-- `Σ_λ χ(8|x−λ|) log|x−λ|`. -/
noncomputable def Slog (x : E2) : ℝ := ∑' mn : ℤ × ℤ, cutoff (8 * ‖x - latPt mn‖) * Real.log ‖x - latPt mn‖

theorem Slog_single (a : ℤ × ℤ) (x' : E2) (h : ‖x' - latPt a‖ < 5 / 8) :
    Slog x' = hlog (x' - latPt a) := by
  unfold Slog
  rw [tsum_eq_single a]
  · rfl
  · intro b hb
    have := latPt_far a b hb x'
    rw [cutoff_of_ge (by linarith), zero_mul]

theorem Slog_zero (x' : E2) (h : ∀ a : ℤ × ℤ, 3 / 8 ≤ ‖x' - latPt a‖) : Slog x' = 0 := by
  unfold Slog
  rw [tsum_congr (fun a => by rw [cutoff_of_ge (by linarith [h a] : (2 : ℝ) ≤ 8 * ‖x' - latPt a‖), zero_mul])]
  simp

theorem greenR1_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ 3, ∀ x : E2, ‖iteratedFDeriv ℝ k greenR1 x‖ ≤ C := by
  obtain ⟨Cg1, hCg1, hg1⟩ := green1_far_bound
  obtain ⟨Ch, hCh⟩ := hlog_bound
  obtain ⟨C0, -, -, hG, hg, hgg⟩ := green1_spec
  obtain ⟨C0', -, -, -, -, -, -, h7'⟩ := Classical.choose_spec (Classical.choose_spec exists_green_unit)
  have hgb : ∀ k ≤ 6, ∀ x ∈ Metric.ball (0 : E2) (1 / 2), ‖iteratedFDeriv ℝ k greenG1 x‖ ≤ C0' := h7'
  refine ⟨|C0'| + Cg1 + |Ch|, by positivity, fun k hk x => ?_⟩
  by_cases hN : ∃ a : ℤ × ℤ, ‖x - latPt a‖ < 1 / 8
  · obtain ⟨a, ha⟩ := hN
    have hball : Metric.ball (latPt a) (1/8) ∈ nhds x := Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_eq_norm]; exact ha)
    have heq : greenR1 =ᶠ[nhds x] fun x' => greenG1 (x' - latPt a) := by
      filter_upwards [hball] with x' hx'
      rw [Metric.mem_ball, dist_eq_norm] at hx'
      unfold greenR1
      split_ifs with hl
      · obtain ⟨mn', hmn'⟩ := (mem_rect_iff x').mp hl
        have : mn' = a := by
          by_contra hne
          have := norm_sub_latPt_ge x' a mn' (Ne.symm hne) hx'
          rw [hmn', sub_self, norm_zero] at this
          linarith
        subst this; subst hmn'; simp
      · have hne : x' ≠ latPt a := fun h => hl ((mem_rect_iff x').mpr ⟨a, h⟩)
        have hsum : ∑' mn : ℤ × ℤ, cutoff (8 * ‖x' - latPt mn‖) * Real.log ‖x' - latPt mn‖ =
            Real.log ‖x' - latPt a‖ := by
          rw [tsum_eq_single a]
          · rw [cutoff_of_le (by linarith), one_mul]
          · intro b hb
            have := norm_sub_latPt_ge x' a b (Ne.symm hb) hx'
            rw [cutoff_of_ge (by linarith), zero_mul]
        rw [hsum]
        have hu : ‖x' - latPt a‖ < 1/2 := by linarith
        have := hgg (x' - latPt a) (by simpa using hu) (sub_ne_zero.mpr hne)
        have hper : green1 x' = green1 (x' - latPt a) := by
          have := green1_latPt (x' - latPt a) a
          simpa using this
        rw [hper, this]; ring
    rw [(heq.iteratedFDeriv ℝ k).self_of_nhds]
    have e : (fun x' : E2 => greenG1 (x' - latPt a)) = fun x' => greenG1 (x' - latPt a) := rfl
    rw [iteratedFDeriv_comp_sub]
    have := hgb k (by omega) (x - latPt a) (by simpa using (ha.trans (by norm_num) : ‖x - latPt a‖ < 1 / 2))
    exact this.trans ((le_abs_self _).trans (by linarith [abs_nonneg C0', abs_nonneg Ch, hCg1]))
  · push_neg at hN
    have hfar : ∀ a : ℤ × ℤ, 1 / 16 ≤ ‖x - latPt a‖ := fun a => by linarith [hN a]
    have hnl : ∀ x' ∈ Metric.ball x (1 / 16), x' ∉ rectLattice 1 1 := by
      intro x' hx' hl
      obtain ⟨mn, hmn⟩ := (mem_rect_iff x').1 hl
      rw [Metric.mem_ball, dist_eq_norm] at hx'
      have h1 := hN mn
      have h2 : ‖x - latPt mn‖ = ‖x' - x‖ := by rw [← hmn, norm_sub_rev]
      linarith
    have heq : greenR1 =ᶠ[nhds x] fun x' => green1 x' - Slog x' := by
      filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 16)] with x' hx'
      unfold greenR1 Slog
      rw [if_neg (hnl x' hx')]
    have hxl : x ∉ rectLattice 1 1 := hnl x (Metric.mem_ball_self (by norm_num))
    have hg1d : ContDiffAt ℝ ∞ green1 x := hG.contDiffAt ((FormsAuxGreen.isClosed_lat).isOpen_compl.mem_nhds hxl)
    have hSl : ContDiffAt ℝ ∞ Slog x ∧ ‖iteratedFDeriv ℝ k Slog x‖ ≤ |Ch| := by
      by_cases hA : ∃ a : ℤ × ℤ, ‖x - latPt a‖ < 1 / 2
      · obtain ⟨a, ha⟩ := hA
        have hev : Slog =ᶠ[nhds x] fun x' => hlog (x' - latPt a) := by
          filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 16)] with x' hx'
          rw [Metric.mem_ball, dist_eq_norm] at hx'
          refine Slog_single a x' ?_
          have := norm_add_le (x' - x) (x - latPt a)
          rw [show x' - x + (x - latPt a) = x' - latPt a by abel] at this
          linarith
        have hne : x - latPt a ≠ 0 := by
          intro h; have := hN a; rw [h, norm_zero] at this; linarith
        refine ⟨?_, ?_⟩
        · refine ContDiffAt.congr_of_eventuallyEq ?_ hev
          have h1 : ContDiffAt ℝ ∞ hlog ((fun w : E2 => w - latPt a) x) :=
            contDiffOn_hlog.contDiffAt (isOpen_ne.mem_nhds hne)
          have h2 : ContDiffAt ℝ ∞ (fun w : E2 => w - latPt a) x :=
            (contDiff_id.sub contDiff_const).contDiffAt
          exact ContDiffAt.comp (g := hlog) (f := fun w : E2 => w - latPt a) x h1 h2
        · rw [(hev.iteratedFDeriv ℝ k).self_of_nhds, iteratedFDeriv_comp_sub]
          exact (hCh k hk _ (hN a) ha.le).trans (le_abs_self _)
      · push_neg at hA
        have hev : Slog =ᶠ[nhds x] fun _ => (0 : ℝ) := by
          filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 16)] with x' hx'
          rw [Metric.mem_ball, dist_eq_norm] at hx'
          refine Slog_zero x' (fun a => ?_)
          have := norm_sub_norm_le (x - latPt a) (x - x')
          rw [show x - latPt a - (x - x') = x' - latPt a by abel, norm_sub_rev x x'] at this
          linarith [hA a]
        refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, ?_⟩
        rw [(hev.iteratedFDeriv ℝ k).self_of_nhds]
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp
        · rw [iteratedFDeriv_const_of_ne (by omega)]; simp
    rw [(heq.iteratedFDeriv ℝ k).self_of_nhds]
    have hsub : iteratedFDeriv ℝ k (fun x' => green1 x' - Slog x') x =
        iteratedFDeriv ℝ k green1 x - iteratedFDeriv ℝ k Slog x := by
      have := iteratedFDeriv_sub_apply (i := k) (hg1d.of_le (by exact_mod_cast le_top))
        (hSl.1.of_le (by exact_mod_cast le_top))
      exact this
    rw [hsub]
    refine (norm_sub_le _ _).trans ?_
    have := hg1 k hk x hfar
    linarith [hSl.2, abs_nonneg C0']

end Lattice

end EinsteinSmallDiameter.Approx.BulkTorsion
