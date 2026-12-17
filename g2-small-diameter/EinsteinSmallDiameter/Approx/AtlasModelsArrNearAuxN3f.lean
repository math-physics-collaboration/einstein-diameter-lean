import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN3e
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux1
import EinsteinSmallDiameter.Approx.ShellReduceAux4

/-!
# Near-plane coframe, file f: the source coframe `M = s⁻¹ cofrMap traPhi` has jets `≤ B r^{-j}` and a lower bound (generic form)

`n3_src_gen`: from the `θ`-error jets (`traErr`, the content of `arrN_theta`) and smallness of `m̃ s`, on `B(0, 13/10 r)`:
`M` is `C³`, `‖D^j M‖ ≤ B r^{-j}` (`j ≤ 3`), and `‖M w‖ ≥ ‖w‖/B`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear
namespace N3

open Construction Existence Nil Models BulkTorsion ShellReduceAux CoreReadingA1

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem n3_mat_smul (c : ℝ) (R : Fin 7 → Alt 1) : n3_mat (fun k => c • R k) = c • n3_mat R := by
  ext w : 1
  refine E7.ext fun k => ?_
  rw [n3_mat_coord]
  simp [n3_mat_coord]

theorem n3_coord_norm_le (j : Fin 7) : ‖(E7.coord j : E7 →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  have h := E7.norm_sq_eq w
  have h1 : (E7.coord j w) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [h]
    have : (E7.coord j w) * (E7.coord j w) ≤ ∑ i, E7.coord i w * E7.coord i w :=
      Finset.single_le_sum (f := fun i => E7.coord i w * E7.coord i w) (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
    nlinarith
  have := abs_le_of_sq_le_sq' h1 (norm_nonneg _)
  rw [one_mul, Real.norm_eq_abs]
  exact abs_le.2 this

theorem n3_clm_jb {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : E7 →L[ℝ] V) {R : ℝ} (hR : 0 ≤ R) :
    JB 3 (ball (0 : E7) R) A (‖A‖ * (R + 1)) := by
  have hc : JB 2 (ball (0 : E7) R) (fderiv ℝ A) ‖A‖ := by
    have : fderiv ℝ A = fun _ => A := funext fun _ => A.fderiv
    rw [this]; exact JB.const _ A
  have h := JB.of_fderiv (n := 2) isOpen_ball (f := A) (c₀ := ‖A‖ * R) (c := ‖A‖)
    (A.contDiff.contDiffOn) (fun x hx => by
      calc ‖A x‖ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
        _ ≤ ‖A‖ * R := by
          have : ‖x‖ < R := by simpa using hx
          exact mul_le_mul_of_nonneg_left this.le (norm_nonneg _)) hc
  refine h.mono le_rfl ?_
  have := norm_nonneg A
  rcases max_cases ‖A‖ (‖A‖ * R) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> nlinarith

theorem n3_traAfL_norm_le (F : Fam) : ‖traAfL F‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [one_mul, tra_afL_apply, tra_afVec_norm]


set_option maxHeartbeats 1600000 in
theorem n3_src_gen (I : ConstructionInput) (p₀ : BulkCover I.D) (fr : ArrFrame) {s r Kb : ℝ} (v : E7)
    (hs : 0 < s) (hr : 0 < r) (hr1 : r ≤ 1) (hKb : 0 ≤ Kb)
    (hdom : ∀ u : E7, ‖u‖ < 13 / 10 * r → ((1 : ℝ), arrCentre I p₀ fr s v) ∈
      TauCeti.flowDomain (hVec I (s • v16 (afVec fr.F u))))
    (hθc : ContDiffOn ℝ 3 (traErr I (traPhi I p₀ fr s v) s) (ball 0 (13 / 10 * r)))
    (hθj : ∀ y ∈ ball (0 : E7) (13 / 10 * r), ∀ j ≤ 3,
      ‖iteratedFDeriv ℝ j (traErr I (traPhi I p₀ fr s v) s) y‖ ≤ Kb * r⁻¹ ^ j)
    (hm : 26 / 5 * (Scales.mt I.P * s) ≤ 1 / (12 * (Kb + 1))) :
    ContDiffOn ℝ 3 (fun y => s⁻¹ • cofrMap I (traPhi I p₀ fr s v) y) (ball 0 (13 / 10 * r)) ∧
    (∀ y ∈ ball (0 : E7) (13 / 10 * r), ∀ j ≤ 3,
      ‖iteratedFDeriv ℝ j (fun y => s⁻¹ • cofrMap I (traPhi I p₀ fr s v) y) y‖ ≤ 4 * (Kb + 13) * r⁻¹ ^ j) ∧
    ∀ y ∈ ball (0 : E7) (13 / 10 * r), ∀ w : E7,
      (4 * (Kb + 13))⁻¹ * ‖w‖ ≤ ‖(s⁻¹ • cofrMap I (traPhi I p₀ fr s v) y) w‖ := by
  set Φ := traPhi I p₀ fr s v with hΦ
  set L := traAfL fr.F with hL
  have hmt0 : 0 ≤ Scales.mt I.P := abx_mt_nonneg I.P
  have hms : Scales.mt I.P * s ≤ 1 / 62 := by
    have h12 : 0 < 12 * (Kb + 1) := by positivity
    have h1 : 1 / (12 * (Kb + 1)) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ h12 (by norm_num)]; nlinarith
    linarith
  have hms0 : 0 ≤ Scales.mt I.P * s := by positivity
  have hLn : ‖L‖ ≤ 1 := n3_traAfL_norm_le fr.F
  have hpt := fun (y : E7) (hy : ‖y‖ < 13 / 10 * r) => n3_src_point I p₀ fr hs v hdom y hy
  have herow := fun (y : E7) (hy : ‖y‖ < 13 / 10 * r) => n3_src_erow I p₀ fr hs v hdom y hy
  have hballr : ∀ z ∈ ball (0 : E7) (13 / 10), ‖r • z‖ < 13 / 10 * r := by
    intro z hz
    have : ‖z‖ < 13 / 10 := by simpa using hz
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
    exact mul_lt_mul_of_pos_right this hr
  have hr0 : ‖(0 : E7)‖ < 13 / 10 * r := by simp; positivity
  have hsmr : ContDiff ℝ 3 (fun z : E7 => r • z) := contDiff_const_smul r
  have hsmri : ContDiff ℝ 3 (fun z : E7 => r⁻¹ • z) := contDiff_const_smul r⁻¹
  -- rescaled rows
  set R' : Fin 7 → E7 → Alt 1 := fun k z => s⁻¹ • chartReading Φ (n3_row I k) (r • z) with hR'
  -- row 0
  have hJt : JB 3 (ball (0 : E7) (13 / 10)) (fun z => traErr I Φ s (r • z)) Kb := by
    refine ⟨hθc.comp hsmr.contDiffOn
      (fun z hz => by simpa [mem_ball_zero_iff] using hballr z hz), fun i hi z hz => ?_⟩
    have h1 := iter_affine (traErr I Φ s) (0 : E7) hr.ne' i z
    simp only [zero_add] at h1
    refine h1.trans ?_
    have h2 := hθj (r • z) (by simpa [mem_ball_zero_iff] using hballr z hz) i hi
    rw [abs_of_pos hr]
    calc ‖iteratedFDeriv ℝ i (traErr I Φ s) (r • z)‖ * r ^ i ≤ Kb * r⁻¹ ^ i * r ^ i :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = Kb := by rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, mul_one]
  have hnorm0 : ‖abxJ (E7.coord 0)‖ ≤ 1 := by rw [abxJ_norm]; exact n3_coord_norm_le 0
  have hrow0 : JB 3 (ball (0 : E7) (13 / 10)) (R' 0) (1 + Kb) := by
    have h := (JB.const (n := 3) (ball (0 : E7) (13 / 10)) (abxJ (E7.coord 0))).add isOpen_ball hJt
    have h2 := h.congr (g := R' 0) isOpen_ball (fun z hz => by
      show abxJ (E7.coord 0) + traErr I Φ s (r • z) = s⁻¹ • chartReading Φ (n3_row I 0) (r • z)
      have h0 : n3_row I 0 = (thetaCover I.D).val := by simp [n3_row]
      rw [h0]; unfold traErr; abel)
    exact h2.mono le_rfl (by linarith)
  -- rows `j + 1`
  set A : Fin 6 → E7 →L[ℝ] Alt 1 := fun j => abxJ.comp (abxTE I.P s⁻¹ s j) with hA
  set g : Fin 6 → E7 →L[ℝ] Alt 1 := fun j => (pullCLM L : Alt 1 →L[ℝ] Alt 1).comp ((A j).comp (r • L)) with hg
  have hAn : ∀ j, ‖A j‖ ≤ 4 * (Scales.mt I.P * s) := fun j => (herow 0 hr0).2.1 j
  have hgn : ∀ j, ‖g j‖ ≤ 4 * (Scales.mt I.P * s) := by
    intro j
    have h1 : ‖(pullCLM L : Alt 1 →L[ℝ] Alt 1)‖ ≤ 1 := by
      have := pullCLM_norm (k := 1) L
      rw [pow_one] at this; exact this.trans hLn
    have h2 : ‖(r • L : E7 →L[ℝ] E7)‖ ≤ 1 := by
      calc ‖(r • L : E7 →L[ℝ] E7)‖ ≤ ‖r‖ * ‖L‖ := ContinuousLinearMap.opNorm_smul_le _ _
        _ ≤ 1 * 1 := by rw [Real.norm_of_nonneg hr.le]; gcongr
        _ = 1 := one_mul 1
    calc ‖g j‖ ≤ ‖(pullCLM L : Alt 1 →L[ℝ] Alt 1)‖ * ‖(A j).comp (r • L)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖A j‖ * ‖(r • L : E7 →L[ℝ] E7)‖) := by
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (4 * (Scales.mt I.P * s) * 1) := by gcongr; exact hAn j
      _ = 4 * (Scales.mt I.P * s) := by ring
  have hKc : ∀ j : Fin 6, ‖pullAlt L (abxJ (E7.coord j.succ))‖ ≤ 1 := by
    intro j
    have := coRA_pull_norm (k := 1) L (abxJ (E7.coord j.succ))
    rw [pow_one, abxJ_norm] at this
    calc _ ≤ ‖L‖ * ‖E7.coord j.succ‖ := this
      _ ≤ 1 * 1 := by gcongr; exact n3_coord_norm_le _
      _ = 1 := one_mul 1
  have hrowj : ∀ j : Fin 6, JB 3 (ball (0 : E7) (13 / 10)) (R' j.succ) 2 := by
    intro j
    have h := (JB.const (n := 3) (ball (0 : E7) (13 / 10)) (pullAlt L (abxJ (E7.coord j.succ)))).add isOpen_ball
      (n3_clm_jb (g j) (R := 13 / 10) (by norm_num))
    have h2 := h.congr (g := R' j.succ) isOpen_ball (fun z hz => by
      show pullAlt L (abxJ (E7.coord j.succ)) + g j z = s⁻¹ • chartReading Φ (n3_row I j.succ) (r • z)
      have h0 : n3_row I j.succ = coframeCover I.D j := by simp [n3_row]
      rw [h0, (herow (r • z) (hballr z hz)).1 j]
      simp only [hg, hA, ContinuousLinearMap.comp_apply]
      have hafv : afVec fr.F (r • z) = (r • L) z := by
        rw [← tra_afL_apply, map_smul]
        rfl
      rw [hafv]
      show _ = pullAlt L (abxJ (E7.coord j.succ) + (abxJ.comp (abxTE I.P s⁻¹ s j)) ((r • L) z))
      rw [← pullCLM_apply, ← pullCLM_apply, map_add]
      rfl)
    refine h2.mono le_rfl ?_
    have h3 : ‖g j‖ * (13 / 10 + 1) ≤ 4 * (Scales.mt I.P * s) * (13 / 10 + 1) :=
      mul_le_mul_of_nonneg_right (hgn j) (by norm_num)
    have h4 := hKc j
    nlinarith
  -- all rows
  set b : Fin 7 → ℝ := Fin.cases (1 + Kb) (fun _ => 2) with hb
  have hb0 : ∀ k, 0 ≤ b k := fun k => by
    refine Fin.cases ?_ (fun j => ?_) k <;> simp [hb] <;> linarith
  have hrows : ∀ k, JB 3 (ball (0 : E7) (13 / 10)) (R' k) (b k) := by
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa [hb] using hrow0
    · simpa [hb] using hrowj j
  have hJN := n3_mat_jb (isOpen_ball) hb0 hrows
  have hsum : ∑ k, b k = Kb + 13 := by
    simp [hb, Fin.sum_univ_succ]; ring
  rw [hsum] at hJN
  set N : E7 → E7 →L[ℝ] E7 := fun z => s⁻¹ • cofrMap I Φ (r • z) with hN
  have hNeq : ∀ z, N z = n3_mat (fun k => R' k z) := by
    intro z
    simp only [hN, hR']
    rw [n3_mat_smul, n3_cofrMap_rows]
  have hMN : (fun y => s⁻¹ • cofrMap I Φ y) = fun y => N (0 + r⁻¹ • y) := by
    funext y
    simp only [hN, zero_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hJN' : JB 3 (ball (0 : E7) (13 / 10)) N (Kb + 13) := hJN.congr isOpen_ball (fun z _ => (hNeq z).symm)
  have hmapsN : ∀ y ∈ ball (0 : E7) (13 / 10 * r), r⁻¹ • y ∈ ball (0 : E7) (13 / 10) := by
    intro y hy
    have : ‖y‖ < 13 / 10 * r := by simpa using hy
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
    rw [inv_mul_lt_iff₀ hr]; linarith
  refine ⟨?_, fun y hy j hj => ?_, fun y hy w => ?_⟩
  · rw [hMN]
    have hsmri' : ContDiff ℝ ((3 : ℕ) : WithTop ℕ∞) (fun z : E7 => 0 + r⁻¹ • z) :=
      contDiff_const.add (contDiff_const_smul r⁻¹)
    refine hJN'.1.comp hsmri'.contDiffOn fun y hy => ?_
    simpa [zero_add] using hmapsN y hy
  · rw [hMN]
    have h1 := iter_affine N (0 : E7) (inv_ne_zero hr.ne') j y
    refine h1.trans ?_
    have h2 := hJN'.2 j hj (0 + r⁻¹ • y) (by simpa [zero_add] using hmapsN y hy)
    rw [abs_of_pos (inv_pos.2 hr)]
    have h3 : 0 ≤ r⁻¹ ^ j := by positivity
    calc ‖iteratedFDeriv ℝ j N (0 + r⁻¹ • y)‖ * r⁻¹ ^ j ≤ (Kb + 13) * r⁻¹ ^ j := mul_le_mul_of_nonneg_right h2 h3
      _ ≤ 4 * (Kb + 13) * r⁻¹ ^ j := by nlinarith
  · have hy' : ‖y‖ < 13 / 10 * r := by simpa using hy
    obtain ⟨hc0, hce, hae, hAn'⟩ := hpt y hy'
    have hKa : ‖n3_altL (traErr I Φ s y)‖ ≤ Kb := by
      refine (n3_altL_norm_le _).trans ?_
      have := hθj y hy 0 (by norm_num)
      rwa [norm_iteratedFDeriv_zero, pow_zero, mul_one] at this
    have hε : (26 / 5) * (Scales.mt I.P * s) ≤ 1 / (12 * (Kb + 1)) := hm
    have hlow := n3_lower_alg (K := Kb) (ε := 26 / 5 * (Scales.mt I.P * s)) hKb (by positivity) hε L
      (s⁻¹ • cofrMap I Φ y) (n3_altL (traErr I Φ s y))
      (fun w => by rw [hL, tra_afL_apply]; exact tra_afVec_coord0 _ _)
      (fun w => by rw [hL, tra_afL_apply, tra_afVec_norm])
      hKa hae hc0 (fun w j => by
        have hh : E7.coord j.succ ((s⁻¹ • cofrMap I Φ y) w) - E7.coord j.succ (L w) =
            ((abxJ.comp (abxTE I.P s⁻¹ s j)) (afVec fr.F y)) ![L w] := by
          rw [hce w j]; ring
        rw [hh]
        have h1 : |((abxJ.comp (abxTE I.P s⁻¹ s j)) (afVec fr.F y)) ![L w]| ≤
            ‖(abxJ.comp (abxTE I.P s⁻¹ s j)) (afVec fr.F y)‖ * ‖L w‖ := by
          have := ContinuousAlternatingMap.le_opNorm ((abxJ.comp (abxTE I.P s⁻¹ s j)) (afVec fr.F y)) ![L w]
          simpa [Fin.prod_univ_one, Real.norm_eq_abs] using this
        refine h1.trans ?_
        have h2 := hAn' j
        have h3 : ‖L w‖ = ‖w‖ := by rw [hL, tra_afL_apply, tra_afVec_norm]
        rw [h3]
        have h4 : 4 * (Scales.mt I.P * s) * ‖y‖ ≤ 26 / 5 * (Scales.mt I.P * s) := by
          have : ‖y‖ ≤ 13 / 10 := by nlinarith
          nlinarith [mul_nonneg hms0 (norm_nonneg y)]
        calc ‖(abxJ.comp (abxTE I.P s⁻¹ s j)) (afVec fr.F y)‖ * ‖w‖ ≤ 4 * (Scales.mt I.P * s) * ‖y‖ * ‖w‖ :=
              mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          _ ≤ 26 / 5 * (Scales.mt I.P * s) * ‖w‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
      w
    refine le_trans ?_ hlow
    have h5 : 1 / (4 * (Kb + 1)) ≥ (4 * (Kb + 13))⁻¹ := by
      rw [ge_iff_le, one_div, inv_le_inv₀ (by positivity) (by positivity)]; linarith
    exact mul_le_mul_of_nonneg_right h5 (norm_nonneg _)

end N3
end ArrNear
end Approx
end EinsteinSmallDiameter
