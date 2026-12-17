import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN5f

/-!
# `arrN_theta`, part m: jets of the monopole coefficient `n5Mono`

`n5_mono_jets`: `‖Dᵏ n5Mono(X)‖ ≤ C |X|^{−2−k}` for `k ≤ 3`, `X ≠ 0`, `m̃|X| ≤ 1`, uniformly in `P, Fm, a, b`.
`n5Mono a b X = Σ_i (X_i/|X|³)·c_i(m̃X)` with `c_i` a fixed polynomial (cross product of the `X`-parts of the dual frame,
which depend on `X` only through `m̃X`); `X_i/|X|³` is homogeneous of degree `−2` (`n5_homog_jets`: compactness of the
unit sphere + scaling), `c_i` has bounded jets on the unit ball (compactness); Leibniz.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN5

open Construction Construction.PrequantumCert Existence Nil Curv RminLip BulkTorsion ChartNorm EndDefs GaugeExtX
open GaugeExtX.JFAux GaugeExtX.CoefAux2a

/-- Jets of `z ↦ f(c • z)` (generic domain; copy of `ArrNear.iter_affine` with `a = 0`). -/
theorem n5_iter_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → F) {c : ℝ} (hc : c ≠ 0) (i : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ i (fun z => f (c • z)) y‖ ≤ ‖iteratedFDeriv ℝ i f (c • y)‖ * |c| ^ i := by
  set g : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse (c • ContinuousLinearMap.id ℝ E)
    (c⁻¹ • ContinuousLinearMap.id ℝ E) (fun x => by simp [smul_smul, inv_mul_cancel₀ hc, mul_inv_cancel₀ hc])
    (fun x => by simp [smul_smul, mul_inv_cancel₀ hc, inv_mul_cancel₀ hc]) with hg
  have hga : ∀ x, g x = c • x := fun x => rfl
  have e1 : (fun z => f (c • z)) = f ∘ g := by funext z; simp [hga]
  have e2 := ContinuousLinearEquiv.iteratedFDerivWithin_comp_right g f uniqueDiffOn_univ (mem_univ (g y)) i
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at e2
  rw [e1, e2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hgn : ‖(g : E →L[ℝ] E)‖ ≤ |c| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun x => ?_
    show ‖g x‖ ≤ |c| * ‖x‖
    rw [hga, norm_smul, Real.norm_eq_abs]
  have hprod : ∏ _j : Fin i, ‖(g : E →L[ℝ] E)‖ ≤ |c| ^ i := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) hgn i
  rw [hga]
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

/-- **Jets of a function homogeneous of degree `−2`**: `‖Dᵏf(X)‖ ≤ C |X|^{−2−k}`. -/
theorem n5_homog_jets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E3 → F)
    (hf : ContDiffOn ℝ ∞ f {X | X ≠ 0}) (hhom : ∀ t : ℝ, 0 < t → ∀ X, f (t • X) = (t ^ 2)⁻¹ • f X) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : E3, X ≠ 0 → ‖iteratedFDeriv ℝ k f X‖ ≤ C * (‖X‖ ^ (k + 2))⁻¹ := by
  have hU : IsOpen {X : E3 | X ≠ 0} := isOpen_ne
  have hcont : ContinuousOn (iteratedFDeriv ℝ k f) {X : E3 | X ≠ 0} := by
    have h := hf.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top) hU.uniqueDiffOn
    exact h.congr (fun X hX => (iteratedFDerivWithin_of_isOpen k hU hX).symm)
  have hsub : sphere (0 : E3) 1 ⊆ {X : E3 | X ≠ 0} := by
    intro X hX
    have : ‖X‖ = 1 := by simpa using hX
    intro h0; rw [h0, norm_zero] at this; norm_num at this
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E3) 1).exists_bound_of_continuousOn (hcont.mono hsub)
  refine ⟨max C 0, le_max_right _ _, fun X hX => ?_⟩
  set t := ‖X‖ with ht
  have ht0 : 0 < t := norm_pos_iff.2 hX
  set Y := t⁻¹ • X with hY
  have hY1 : Y ∈ sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm, hY, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht0), ← ht,
      inv_mul_cancel₀ ht0.ne']
  have hfun : f = fun z => (t ^ 2)⁻¹ • f (t⁻¹ • z) := by
    funext z
    have := hhom t ht0 (t⁻¹ • z)
    rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul] at this
    exact this
  have hYne : Y ≠ 0 := hsub hY1
  have hcd : ContDiffAt ℝ k (fun z => f (t⁻¹ • z)) X := by
    have h1 : ContDiffAt ℝ ∞ f (t⁻¹ • X) := hf.contDiffAt (hU.mem_nhds hYne)
    exact (h1.comp X (contDiff_const_smul t⁻¹).contDiffAt).of_le (by exact_mod_cast le_top)
  have e : iteratedFDeriv ℝ k f X = (t ^ 2)⁻¹ • iteratedFDeriv ℝ k (fun z => f (t⁻¹ • z)) X := by
    conv_lhs => rw [hfun]
    exact iteratedFDeriv_const_smul_apply' hcd
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h2 := n5_iter_smul f (inv_ne_zero ht0.ne') k X
  rw [abs_of_pos (inv_pos.2 ht0)] at h2
  have h3 : ‖iteratedFDeriv ℝ k f (t⁻¹ • X)‖ ≤ max C 0 := (hC Y hY1).trans (le_max_left _ _)
  calc (t ^ 2)⁻¹ * ‖iteratedFDeriv ℝ k (fun z => f (t⁻¹ • z)) X‖
      ≤ (t ^ 2)⁻¹ * (‖iteratedFDeriv ℝ k f (t⁻¹ • X)‖ * t⁻¹ ^ k) := by gcongr
    _ ≤ (t ^ 2)⁻¹ * (max C 0 * t⁻¹ ^ k) := by gcongr
    _ = max C 0 * (t ^ (k + 2))⁻¹ := by rw [pow_add, inv_pow]; field_simp

/-- Combining finitely many bounds. -/
theorem n5_fin_bound {ι : Type*} [Fintype ι] (Q : ι → ℝ → Prop) (hmono : ∀ i C C', C ≤ C' → Q i C → Q i C')
    (h : ∀ i, ∃ C, 0 ≤ C ∧ Q i C) : ∃ C, 0 ≤ C ∧ ∀ i, Q i C := by
  choose c hc0 hc using h
  refine ⟨∑ i, c i, Finset.sum_nonneg fun i _ => hc0 i, fun i => hmono i _ _ ?_ (hc i)⟩
  exact Finset.single_le_sum (fun j _ => hc0 j) (Finset.mem_univ i)

/-- The `X`-part of the dual frame `v0` as a function of `Z = m̃X`. -/
noncomputable def n5v0Z (k : Fin 6) (Z : E3) : E3 :=
  match k with
  | 0 => 0
  | 1 => ((-2 : ℝ) * (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) Z) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  | 2 => ((-2 : ℝ) * (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ) Z) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  | 3 => EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  | 4 => EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  | 5 => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- The `X`-part of `vD` as a function of `Z = m̃X`. -/
noncomputable def n5wZ (Fm : Fam) (a : Fin 6) (Z : E3) : E3 :=
  BulkTorsion.psiSign Fm a • n5v0Z (BulkTorsion.psiPerm Fm a) Z

theorem n5_vD_snd_eq (P : Params) (Fm : Fam) (X : E3) (a : Fin 6) :
    (DJet.vD P Fm ((0 : E3), X) a).2 = n5wZ Fm a (Scales.mt P • X) := by
  unfold DJet.vD n5wZ
  rw [Prod.smul_snd]
  congr 1
  generalize BulkTorsion.psiPerm Fm a = k
  fin_cases k <;> simp [DJet.v0, n5v0Z] <;> ring_nf

theorem n5_v0Z_contDiff (k : Fin 6) : ContDiff ℝ ∞ (n5v0Z k) := by
  fin_cases k
  · exact contDiff_const
  · exact (contDiff_const.mul (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff).smul contDiff_const
  · exact (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff).smul contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

theorem n5_wZ_contDiff (Fm : Fam) (a : Fin 6) (j : Fin 3) : ContDiff ℝ ∞ (fun Z => n5wZ Fm a Z j) := by
  have h : ContDiff ℝ ∞ (fun Z => BulkTorsion.psiSign Fm a • n5v0Z (BulkTorsion.psiPerm Fm a) Z) :=
    (n5_v0Z_contDiff (BulkTorsion.psiPerm Fm a)).const_smul (BulkTorsion.psiSign Fm a)
  exact (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff.comp h

/-- The polynomial factor `c_i(Z)`: the `i`-th coordinate of the cross product of the `X`-parts of `vD a`, `vD b`. -/
noncomputable def n5cZ (Fm : Fam) (a b : Fin 6) (i : Fin 3) (Z : E3) : ℝ :=
  crossProduct (fun j => n5wZ Fm a Z j) (fun j => n5wZ Fm b Z j) i

theorem n5_cZ_contDiff (Fm : Fam) (a b : Fin 6) (i : Fin 3) : ContDiff ℝ ∞ (n5cZ Fm a b i) := by
  have ha := n5_wZ_contDiff Fm a
  have hb := n5_wZ_contDiff Fm b
  unfold n5cZ
  fin_cases i <;> simp only [cross_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · exact ((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1))
  · exact ((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2))
  · exact ((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))

/-- The homogeneous factor `X_i/|X|³`. -/
noncomputable def n5hX (i : Fin 3) (X : E3) : ℝ := X i * (‖X‖ ^ 3)⁻¹

theorem n5_hX_contDiffOn (i : Fin 3) : ContDiffOn ℝ ∞ (n5hX i) {X | X ≠ 0} := by
  intro X hX
  have hn : ContDiffAt ℝ ∞ (fun X : E3 => ‖X‖) X := contDiffAt_norm ℝ hX
  have hpos : ‖X‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.2 hX)
  exact ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt.mul ((hn.pow 3).inv hpos)).contDiffWithinAt

theorem n5_hX_hom (i : Fin 3) (t : ℝ) (ht : 0 < t) (X : E3) : n5hX i (t • X) = (t ^ 2)⁻¹ • n5hX i X := by
  unfold n5hX
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_eq_mul]
  simp only [PiLp.smul_apply, smul_eq_mul]
  by_cases hX : ‖X‖ = 0
  · rw [hX]; simp
  · field_simp

theorem n5_mono_sum (P : Params) (Fm : Fam) (a b : Fin 6) (X : E3) :
    n5Mono P Fm a b X = ∑ i : Fin 3, n5hX i X * n5cZ Fm a b i (Scales.mt P • X) := by
  unfold n5Mono solidAngleT n5hX n5cZ
  rw [n5_vD_snd_eq, n5_vD_snd_eq]
  simp only [dotProduct, Fin.sum_univ_three]
  ring

set_option maxHeartbeats 800000 in
/-- **Jets of the monopole coefficient.** -/
theorem n5_mono_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (Fm : Fam) (a b : Fin 6) (k : ℕ), k ≤ 3 → ∀ X : E3,
    X ≠ 0 → Scales.mt P * ‖X‖ ≤ 1 → 0 ≤ Scales.mt P →
    ‖iteratedFDeriv ℝ k (n5Mono P Fm a b) X‖ ≤ C * (‖X‖ ^ (k + 2))⁻¹ := by
  -- bounds of the homogeneous factors
  obtain ⟨Ch, hCh0, hCh⟩ := n5_fin_bound (ι := Fin 3 × Fin 4)
    (fun il C => ∀ X : E3, X ≠ 0 → ‖iteratedFDeriv ℝ il.2 (n5hX il.1) X‖ ≤ C * (‖X‖ ^ (il.2.1 + 2))⁻¹)
    (fun il C C' hle h X hX => (h X hX).trans (by gcongr))
    (fun il => n5_homog_jets (n5hX il.1) (n5_hX_contDiffOn il.1) (n5_hX_hom il.1) il.2)
  -- bounds of the polynomial factors on the closed unit ball
  have hcb : ∀ x : Fin 4 × Fin 6 × Fin 6 × Fin 3 × Fin 4, ∃ C, 0 ≤ C ∧ ∀ Z ∈ closedBall (0 : E3) 1,
      ‖iteratedFDeriv ℝ x.2.2.2.2 (n5cZ (BulkTorsion.famOf x.1) x.2.1 x.2.2.1 x.2.2.2.1) Z‖ ≤ C := by
    intro x
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) 1).exists_bound_of_continuousOn
      ((n5_cZ_contDiff (BulkTorsion.famOf x.1) x.2.1 x.2.2.1 x.2.2.2.1).continuous_iteratedFDeriv
        (by exact_mod_cast le_top)).continuousOn
    exact ⟨max C 0, le_max_right _ _, fun Z hZ => (hC Z hZ).trans (le_max_left _ _)⟩
  obtain ⟨Cc, hCc0, hCc⟩ := n5_fin_bound _ (fun x C C' hle h Z hZ => (h Z hZ).trans hle) hcb
  refine ⟨3 * 8 * Ch * Cc, by positivity, fun P Fm a b k hk X hX hmX hm0 => ?_⟩
  have hFm : BulkTorsion.famOf (DJet.fidx Fm) = Fm := by cases Fm <;> rfl
  set m := Scales.mt P with hm
  have hU : IsOpen {X : E3 | X ≠ 0} := isOpen_ne
  have hXn : 0 < ‖X‖ := norm_pos_iff.2 hX
  -- the polynomial factor along `X ↦ m X`
  have hg : ∀ (i : Fin 3) (l : ℕ), l ≤ 3 →
      ‖iteratedFDeriv ℝ l (fun Y => n5cZ Fm a b i (m • Y)) X‖ ≤ Cc * m ^ l := by
    intro i l hl
    by_cases hm' : m = 0
    · have e : (fun Y => n5cZ Fm a b i (m • Y)) = fun _ => n5cZ Fm a b i 0 := by
        funext Y; rw [hm', zero_smul]
      rw [e]
      rcases Nat.eq_zero_or_pos l with h0 | h0
      · subst h0
        rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
        have := hCc (DJet.fidx Fm, a, b, i, ⟨0, by omega⟩) 0 (by simp)
        rw [hFm] at this
        simpa using this
      · rw [iteratedFDeriv_const_of_ne (by omega)]
        simp only [Pi.zero_apply, norm_zero]
        positivity
    · have h1 := n5_iter_smul (n5cZ Fm a b i) hm' l X
      have hZ : m • X ∈ closedBall (0 : E3) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hm0]; exact hmX
      have h2 := hCc (DJet.fidx Fm, a, b, i, ⟨l, by omega⟩) (m • X) hZ
      rw [hFm] at h2
      rw [abs_of_nonneg hm0] at h1
      refine h1.trans ?_
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
  -- Leibniz for each term
  have hterm : ∀ i : Fin 3, ‖iteratedFDeriv ℝ k (fun Y => n5hX i Y * n5cZ Fm a b i (m • Y)) X‖ ≤
      8 * Ch * Cc * (‖X‖ ^ (k + 2))⁻¹ := by
    intro i
    have hfc : ContDiffOn ℝ ∞ (n5hX i) {X | X ≠ 0} := n5_hX_contDiffOn i
    have hgc : ContDiffOn ℝ ∞ (fun Y => n5cZ Fm a b i (m • Y)) {X | X ≠ 0} :=
      ((n5_cZ_contDiff Fm a b i).comp (contDiff_const_smul m)).contDiffOn
    have hL := norm_iteratedFDerivWithin_mul_le hfc hgc hU.uniqueDiffOn (show X ∈ {X : E3 | X ≠ 0} from hX)
      (n := k) (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen k hU hX] at hL
    refine hL.trans ?_
    have hbd : ∀ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * ‖iteratedFDerivWithin ℝ l (n5hX i) {X | X ≠ 0} X‖ *
        ‖iteratedFDerivWithin ℝ (k - l) (fun Y => n5cZ Fm a b i (m • Y)) {X | X ≠ 0} X‖ ≤
        (k.choose l : ℝ) * (Ch * Cc * (‖X‖ ^ (k + 2))⁻¹) := by
      intro l hl
      have hlk : l ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      rw [iteratedFDerivWithin_of_isOpen l hU hX, iteratedFDerivWithin_of_isOpen (k - l) hU hX]
      have h1 := hCh (i, ⟨l, by omega⟩) X hX
      have h2 := hg i (k - l) (by omega)
      simp only at h1
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hmi : m ≤ ‖X‖⁻¹ := by
        rw [← one_div, le_div_iff₀ hXn]; linarith
      have hmk : m ^ (k - l) ≤ (‖X‖⁻¹) ^ (k - l) := pow_le_pow_left₀ hm0 hmi _
      have e : (‖X‖ ^ (l + 2))⁻¹ * (‖X‖⁻¹) ^ (k - l) = (‖X‖ ^ (k + 2))⁻¹ := by
        rw [inv_pow, ← mul_inv, ← pow_add]
        congr 2; omega
      calc ‖iteratedFDeriv ℝ l (n5hX i) X‖ * ‖iteratedFDeriv ℝ (k - l) (fun Y => n5cZ Fm a b i (m • Y)) X‖
          ≤ (Ch * (‖X‖ ^ (l + 2))⁻¹) * (Cc * m ^ (k - l)) := by gcongr
        _ = Ch * Cc * ((‖X‖ ^ (l + 2))⁻¹ * m ^ (k - l)) := by ring
        _ ≤ Ch * Cc * ((‖X‖ ^ (l + 2))⁻¹ * (‖X‖⁻¹) ^ (k - l)) := by gcongr
        _ = Ch * Cc * (‖X‖ ^ (k + 2))⁻¹ := by rw [e]
    refine (Finset.sum_le_sum hbd).trans ?_
    rw [← Finset.sum_mul]
    have hsum : ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) = 2 ^ k := by
      rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
    rw [hsum]
    have h2k : (2 : ℝ) ^ k ≤ 8 := by
      calc (2 : ℝ) ^ k ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hk
        _ = 8 := by norm_num
    have : 0 ≤ Ch * Cc * (‖X‖ ^ (k + 2))⁻¹ := by positivity
    nlinarith
  -- sum over `i`
  have hfun : n5Mono P Fm a b = fun Y => ∑ i : Fin 3, n5hX i Y * n5cZ Fm a b i (m • Y) := by
    funext Y; exact n5_mono_sum P Fm a b Y
  rw [hfun]
  have hsm : ∀ i : Fin 3, ContDiffAt ℝ k (fun Y => n5hX i Y * n5cZ Fm a b i (m • Y)) X := fun i =>
    (((n5_hX_contDiffOn i).contDiffAt (hU.mem_nhds hX)).mul
      ((n5_cZ_contDiff Fm a b i).comp (contDiff_const_smul m)).contDiffAt).of_le (by exact_mod_cast le_top)
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => hsm i)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin 3, ‖iteratedFDeriv ℝ k (fun Y => n5hX i Y * n5cZ Fm a b i (m • Y)) X‖
      ≤ ∑ _i : Fin 3, 8 * Ch * Cc * (‖X‖ ^ (k + 2))⁻¹ := Finset.sum_le_sum fun i _ => hterm i
    _ = 3 * 8 * Ch * Cc * (‖X‖ ^ (k + 2))⁻¹ := by simp; ring

end ArrNearN5
end Approx
end EinsteinSmallDiameter
