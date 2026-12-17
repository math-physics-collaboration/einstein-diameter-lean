import EinsteinSmallDiameter.Existence.BlowupReadingsK
import EinsteinSmallDiameter.Existence.BlowupEgSteps
import EinsteinSmallDiameter.Existence.BlowupFlatAuxD2
import EinsteinSmallDiameter.Existence.BlowupFlatAuxD3
import EinsteinSmallDiameter.Existence.BlowupFlatAuxD4

/-!
# Pair-specific steps of the uniform estimate for the gauge pairs `(V,u)` (flat helpers, rescaling of core kernel pairs)

Proved here: `pair_limit_props`, `pair_limit_invariant'`, `pair_mean_value` (flat case, used by
`lem_passing_flat_pair'` in `BlowupPairFlat.lean`). Lemma: `core_pair_rescale` (used by
`lem_passing_core_pair''` in `BlowupPairCore.lean`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology RealInnerProductSpace
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The vector of a 1-form on `ℝ⁷` for the Euclidean metric (`φ₀`): `∑ⱼ ω(eⱼ) eⱼ`. -/
noncomputable def vecOfAlt1 (f : Alt 1) : E7 := ∑ j, f ![E7.e j] • E7.e j

/-- The value of a 0-form. -/
noncomputable def funOfAlt0 (f : Alt 0) : ℝ := f ![]

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- Coordinates of `vecOfAlt1`. -/
theorem bfD_coord_vecOfAlt1 (f : Alt 1) (i : Fin 7) : E7.coord i (vecOfAlt1 f) = f ![E7.e i] := by
  unfold vecOfAlt1
  simp [map_sum, E7.coord_e]

/-- A 1-form on `ℝ⁷` is the inner product with its vector. -/
theorem bfD_alt1_apply (f : Alt 1) (v : E7) : f ![v] = ⟪vecOfAlt1 f, v⟫ := by
  set ℓ : E7 →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)).symm f with hℓ
  have hf : ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) ℓ = f :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)).apply_symm_apply f
  have h1 : ∀ w : E7, f ![w] = ℓ w := fun w => by
    rw [← hf]
    simp [ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  rw [h1, E7.inner_eq]
  conv_lhs => rw [E7.eq_sum_e v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, bfD_coord_vecOfAlt1, ← h1]
  ring

/-- Pull-back of a 1-form by an isometry acts on its vector by `A⁻¹`. -/
theorem bfD_vecOfAlt1_pullAlt (A : E7 ≃ₗᵢ[ℝ] E7) (f : Alt 1) :
    vecOfAlt1 (pullAlt (A.toContinuousLinearEquiv : E7 →L[ℝ] E7) f) = A.symm (vecOfAlt1 f) := by
  refine ext_inner_right ℝ fun v => ?_
  rw [← bfD_alt1_apply, pullAlt_apply]
  have : (fun i : Fin 1 => (A.toContinuousLinearEquiv : E7 →L[ℝ] E7) (![v] i)) = ![A v] := by
    funext i; fin_cases i; rfl
  rw [this, bfD_alt1_apply]
  conv_lhs => rw [← A.apply_symm_apply (vecOfAlt1 f)]
  exact A.inner_map_map _ _ |>.trans rfl

/-- `funOfAlt0` is invariant under pull-back. -/
theorem bfD_funOfAlt0_pullAlt (B : E7 →L[ℝ] E7) (f : Alt 0) : funOfAlt0 (pullAlt B f) = funOfAlt0 f := by
  unfold funOfAlt0
  rw [pullAlt_apply]
  congr 1
  funext i; exact i.elim0


-- The `dhatTable` system for the unscaled limit pair holds only if Lean's normalisation of `𝔻̂`
-- reproduces the table exactly; the limit equation is instead
-- `pf_limit_dhat_zero` + `pf_table` (`BlowupPairFlat.lean`).

/-- `|f()| ≤ ‖f‖` for a `0`-form. -/
theorem bfD_alt0_abs_le (f : Alt 0) : |funOfAlt0 f| ≤ ‖f‖ := by
  unfold funOfAlt0
  have := f.le_opNorm ![]
  simpa using this

/-- A `0`-form with value `0` is `0`. -/
theorem bfD_alt0_eq_zero (f : Alt 0) (h : funOfAlt0 f = 0) : f = 0 := by
  ext v
  have : v = ![] := Subsingleton.elim _ _
  rw [this]
  exact h

/-- A `1`-form with vanishing vector is `0`. -/
theorem bfD_alt1_eq_zero (f : Alt 1) (h : vecOfAlt1 f = 0) : f = 0 := by
  ext v
  have : v = ![v 0] := by funext i; fin_cases i; rfl
  rw [this, bfD_alt1_apply, h]
  simp

/-- `‖vecOfAlt1 f‖ ≤ ‖f‖`. -/
theorem bfD_vec_norm_le (f : Alt 1) : ‖vecOfAlt1 f‖ ≤ ‖f‖ := by
  set v := vecOfAlt1 f with hv
  have h := f.le_opNorm ![v]
  rw [bfD_alt1_apply f v, ← hv, real_inner_self_eq_norm_sq] at h
  simp only [Fin.prod_univ_one, Matrix.cons_val_fin_one, Real.norm_eq_abs] at h
  rw [abs_of_nonneg (sq_nonneg _)] at h
  by_cases h0 : ‖v‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- A coordinate is bounded by the norm. -/
theorem bfD_coord_le (i : Fin 7) (v : E7) : |E7.coord i v| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le (show EuclideanSpace ℝ (Fin 7) from v) i
  simp only [Real.norm_eq_abs] at this
  exact this

/-- `‖pairCoef‖ ≤ 3 (‖V‖ + |u|)`. -/
theorem bfD_pairCoef_norm_le (V : E7 → E7) (u : E7 → ℝ) (p : E7) :
    ‖pairCoef V u p‖ ≤ 3 * (‖V p‖ + |u p|) := by
  have hk : ∀ k : Fin 8, ‖(pairCoef V u p) k‖ ≤ ‖V p‖ + |u p| := fun k => by
    by_cases h : k.val < 7
    · simp only [pairCoef, h, dite_true, Real.norm_eq_abs]
      exact (bfD_coord_le _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
    · simp only [pairCoef, h, dite_false, Real.norm_eq_abs]
      exact le_add_of_nonneg_left (norm_nonneg _)
  have h2 : ‖pairCoef V u p‖ ^ 2 ≤ 8 * (‖V p‖ + |u p|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ k, ‖(pairCoef V u p) k‖ ^ 2 ≤ ∑ _k : Fin 8, (‖V p‖ + |u p|) ^ 2 :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hk k) 2
      _ = 8 * (‖V p‖ + |u p|) ^ 2 := by simp
  have h3 : 0 ≤ ‖V p‖ + |u p| := by positivity
  nlinarith [norm_nonneg (pairCoef V u p), sq_nonneg (‖pairCoef V u p‖ - 3 * (‖V p‖ + |u p|))]


/-- **Lemma (bound and non-vanishing for pairs).** `0 ∉ L`, the pair is non-zero at `0`, and
`|pair| ≤ C dist(·, L)^δ` off `L`. Proof: as `flat_limit_props`, with `P.bound` (both parts `≤ 1`),
`P.hx` at the base point, `formNorm` of a 1-form at `φ₀` equal (up to a constant) to `‖vecOfAlt1‖`.
-/
theorem pair_limit_props (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (P : ContraPairs H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {L : Set E7} (hL : IsClosed L) {Vf : E7 → Alt 1} {uf : E7 → Alt 0}
    (hV : FlatReadConvK S (fun n => flatφ (D (i n)).φ (P.V n)) φs L Vf)
    (hU : FlatReadConvK S (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n)) φs L uf)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop) :
    (0 : E7) ∉ L ∧ pairCoef (fun p => vecOfAlt1 (Vf p)) (fun p => funOfAlt0 (uf p)) 0 ≠ 0 ∧
      ∃ C : ℝ, ∀ p ∉ L,
        ‖pairCoef (fun p => vecOfAlt1 (Vf p)) (fun p => funOfAlt0 (uf p)) p‖ ≤
          C * infDist p L ^ δ := by
  have hR := S.hR.comp hφs.tendsto_atTop
  have he := S.he.comp hφs.tendsto_atTop
  have hd0 := bfA_tendsto_at hdist 0
  have hge : ∀ᶠ n in atTop, 1 - S.e (φs n) ≤ infDist (0 : E7) (S.m (φs n)).L := by
    filter_upwards [hR.eventually_gt_atTop 0] with n hRn
    obtain ⟨-, h2, ⟨h0, h00⟩, -⟩ := S.charts (φs n)
    have hinf : 1 / S.R (φs n) ≤ infDist (0 : E7) (S.m (φs n)).L := h0.2
    have hrad : 0 < (S.m (φs n)).rad 0 := by
      unfold FlatModel.rad
      have : 0 < 1 / S.R (φs n) := one_div_pos.2 hRn
      exact lt_min one_pos (by linarith)
    have hb := (h2 0 h0).2 0 (mem_ball_self hrad)
    rw [h00, div_self ((D (i (φs n))).ρ_pos (x (φs n))).ne'] at hb
    have h1 : 1 - S.e (φs n) ≤ (S.m (φs n)).dInf 0 := by linarith [(abs_le.1 hb).2]
    have hdi : (S.m (φs n)).dInf 0 ≤ infDist (0 : E7) (S.m (φs n)).L := by
      unfold FlatModel.dInf
      split <;> simp
    linarith
  have h1 : 1 ≤ infDist (0 : E7) L :=
    le_of_tendsto_of_tendsto (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub he) hd0 hge
  have hLne : L.Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    rw [hE, Metric.infDist_empty] at h1
    linarith
  have h0L : (0 : E7) ∉ L := fun h => by
    rw [Metric.infDist_zero_of_mem h] at h1
    linarith
  have hposd : ∀ p ∈ Lᶜ, 0 < infDist p L := fun p hp =>
    (hL.notMem_iff_infDist_pos hLne).1 hp
  have hbV : ∀ n, (H.G.atlas (i (φs n))).weightedNorm 1 δ 0 (flatφ (D (i (φs n))).φ (P.V (φs n))) ≤ 1 :=
    fun n => le_trans le_self_add (P.bound (φs n))
  have hbU : ∀ n, (H.G.atlas (i (φs n))).weightedNorm 1 δ 0
      (TauCeti.RoughForm.ofFunction 𝓘₇ (P.u (φs n))) ≤ 1 :=
    fun n => le_trans le_add_self (P.bound (φs n))
  refine ⟨h0L, ?_, ?_⟩
  · have hlV := bfD_limit_K H S (fun n => flatφ (D (i n)).φ (P.V n)) hφs hV hdist (p := 0)
      (hposd 0 h0L)
    have hlU := bfD_limit_K H S (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n)) hφs hU hdist
      (p := 0) (hposd 0 h0L)
    have hc : P.c ≤ formNorm stdPhi (Vf 0) + formNorm stdPhi (uf 0) := by
      refine ge_of_tendsto (hlV.add hlU) (Eventually.of_forall fun n => ?_)
      have hx := P.hx (φs n)
      have h00 := (S.charts (φs n)).2.2.1.2
      rw [h00]
      erw [bfD_formNorm_ofFunction]
      rw [← mul_add]
      exact hx
    intro hz
    have hk : ∀ k : Fin 8, (pairCoef (fun p => vecOfAlt1 (Vf p)) (fun p => funOfAlt0 (uf p)) 0) k = 0 :=
      fun k => by rw [hz]; rfl
    have hV0 : vecOfAlt1 (Vf 0) = 0 := by
      refine E7.ext fun j => ?_
      have := hk ⟨j.val, by omega⟩
      simpa [pairCoef, j.isLt] using this
    have hU0 : funOfAlt0 (uf 0) = 0 := by
      have := hk 7
      simpa [pairCoef] using this
    rw [bfD_alt1_eq_zero _ hV0, bfD_alt0_eq_zero _ hU0, bfA_formNorm_std, bfA_formNorm_std,
      norm_zero, norm_zero] at hc
    linarith [P.c_pos]
  · refine ⟨3 * (H.G.C₀ ^ (((1 : ℕ) : ℝ) / 2) * (max 1 (S.Dm ^ (-δ)) / 2 ^ δ) +
      H.G.C₀ ^ (((0 : ℕ) : ℝ) / 2) * (max 1 (S.Dm ^ (-δ)) / 2 ^ δ)), fun p hp => ?_⟩
    have hd := hposd p hp
    have hdδ : 0 < infDist p L ^ δ := Real.rpow_pos_of_pos hd _
    have h1V := bfD_weight_bound H S (fun n => flatφ (D (i n)).φ (P.V n)) hφs hbV hV hdist hd
    have h1U := bfD_weight_bound H S (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n)) hφs hbU hU
      hdist hd
    rw [bfA_formNorm_std] at h1V h1U
    refine (bfD_pairCoef_norm_le _ _ p).trans ?_
    have e1 := bfD_vec_norm_le (Vf p)
    have e2 := bfD_alt0_abs_le (uf p)
    calc 3 * (‖vecOfAlt1 (Vf p)‖ + |funOfAlt0 (uf p)|) ≤ 3 * (‖Vf p‖ + ‖uf p‖) := by linarith
      _ ≤ 3 * (H.G.C₀ ^ (((1 : ℕ) : ℝ) / 2) * (max 1 (S.Dm ^ (-δ)) / 2 ^ δ) * infDist p L ^ δ +
          H.G.C₀ ^ (((0 : ℕ) : ℝ) / 2) * (max 1 (S.Dm ^ (-δ)) / 2 ^ δ) * infDist p L ^ δ) := by
        linarith
      _ = _ := by ring

/-- **Invariance for pairs** (with the hypothesis `L.Nonempty`: for `L = ∅` the statement cannot be
proved, an admissible centre near `p` needs `infDist p L > 0`); `DeletedFamily`/`deleted_set_subseq`
supply `L.Nonempty` at the caller.
Proof: `flat_limit_continuousOn_K` (continuity of the limits), `flat_limit_invariant_K` for `V♭`
(`k = 1`) and `u` (`k = 0`), then `bfD_vecOfAlt1_pullAlt`, `bfD_funOfAlt0_pullAlt`. -/
theorem pair_limit_invariant' (H : L2Hyps D α δ) {i : ℕ → ℕ}
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (P : ContraPairs H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {L : Set E7} (hL : IsClosed L) (hLne : L.Nonempty)
    {Vf : E7 → Alt 1} {uf : E7 → Alt 0}
    (hV : FlatReadConvK S (fun n => flatφ (D (i n)).φ (P.V n)) φs L Vf)
    (hU : FlatReadConvK S (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n)) φs L uf)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop)
    (A : E7 ≃ₗᵢ[ℝ] E7) (g : ℕ → AllowedMap) (hg : ∀ n, g n ∈ (S.m (φs n)).allowed)
    (hgA : ∀ n, (g n).A = A) (b : E7) (hb : Tendsto (fun n => (g n).b) atTop (𝓝 b)) :
    ∀ p ∉ L, A p + b ∉ L ∧ vecOfAlt1 (Vf (A p + b)) = A (vecOfAlt1 (Vf p)) ∧
      funOfAlt0 (uf (A p + b)) = funOfAlt0 (uf p) := by
  intro p hp
  have hV' := flat_limit_continuousOn_K H S (fun n => flatφ (D (i n)).φ (P.V n)) P.smoothV hφs hL
    hLne hV hdist
  have hU' := flat_limit_continuousOn_K H S (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n))
    (fun n => TauCeti.isSmoothForm_ofFunction_iff.2 (P.smoothu n)) hφs hL hLne hU hdist
  obtain ⟨h1, h2⟩ := flat_limit_invariant_K H S _ hφs hL hLne hV hV' hdist A g hg hgA b hb p hp
  obtain ⟨-, h3⟩ := flat_limit_invariant_K H S _ hφs hL hLne hU hU' hdist A g hg hgA b hb p hp
  refine ⟨h1, ?_, ?_⟩
  · have := congrArg vecOfAlt1 h2
    rw [bfD_vecOfAlt1_pullAlt] at this
    rw [← this]
    simp
  · have := congrArg funOfAlt0 h3
    rw [bfD_funOfAlt0_pullAlt] at this
    exact this

-- (`pair_limit_invariant'` above requires `L.Nonempty`.)

/-- **Lemma (mean value of `u`).** Capped sequences: if `u∞ ≡ u₀` off `L`, then
`w(x_n)⁻¹ ∫ u_n dμ → u₀`. Proof: as `flat_kernel_projection'` (`BlowupKernelAsm.lean`) with the
integrand `w(x)⁻¹ u_n` in place of `w(x)⁻¹⟨η, κ_a⟩`: `integral_tendsto_of_split`, domination
`|w(x)⁻¹u| ≤ C w` (`P.bound`), `flat_kernel_small`, uniform convergence on `{ρ ≥ σL_b}` by (K) and
`FlatReadConvK` (`k = 0`; no weight on functions). -/
theorem pair_mean_value (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (P : ContraPairs H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {L : Set E7} (hL : IsClosed L) {uf : E7 → Alt 0}
    (hU : FlatReadConvK S (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n)) φs L uf)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop)
    (hcap : ∀ n, (S.m n).cap.isSome) (u₀ : ℝ) (hu : ∀ p ∉ L, funOfAlt0 (uf p) = u₀) :
    Tendsto (fun n => ((D (i (φs n))).w δ (x (φs n)))⁻¹ * (D (i (φs n))).intU (P.u (φs n)))
      atTop (𝓝 u₀) := by
  exact pair_mean_assembly H S P hφs hU hdist hcap u₀ hu

-- The core pair lemmas are `core_pair_C1'`, `core_pair_smooth'` (`BlowupPairCore.lean`, with
-- `LocC1HolderPair`) and `lem_passing_core_pair''` (`BlowupPairCore.lean`).

end Existence
end EinsteinSmallDiameter
