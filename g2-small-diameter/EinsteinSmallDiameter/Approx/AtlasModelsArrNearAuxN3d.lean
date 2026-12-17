import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN3b
import EinsteinSmallDiameter.Approx.ShellReduceAux2
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrAlg
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxB4
import EinsteinSmallDiameter.Approx.DiamBulkAux4
import EinsteinSmallDiameter.Approx.AtlasBulkThetaAux5

/-!
# Near-plane coframe, file d: tools for the source coframe bound

* `n3_mat`: the matrix with seven given rows (`Alt 1`), `n3_cofrMap_rows` (`cofrMap Φ y = n3_mat (readings of θ̃, e¹…e⁶)`),
  `n3_mat_jb` (jets of the matrix from jets of the rows);
* `n3_lower_alg`: lower bound `‖M w‖ ≥ ‖w‖/(4(K+1))` for `M = L + (θ-row error `a` with `a(e₀) = 0`, `‖a‖ ≤ K`) + (small e-row errors)`;
* `n3_theta_e0`: for a chart with `Φ(y + t e₀) = rotB(s t/g_s)(Φ y)` the `θ̃`-reading of `e₀` is `s` (so the error `𝔞` of
  `s⁻¹Φ^*θ̃ = dv⁰ + 𝔞` kills `e₀`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear
namespace N3

open Construction Existence Nil Models BulkTorsion ShellReduceAux

local notation "𝓘₇" => 𝓘(ℝ, E7)


/-- `Alt 1 → (E7 →L ℝ)`, an isometry. -/
noncomputable def n3_altL : Alt 1 →L[ℝ] (E7 →L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E7) (F := ℝ) (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap

theorem n3_altL_apply (a : Alt 1) (w : E7) : n3_altL a w = a ![w] := altToCov_apply a w

theorem n3_altL_norm_le (a : Alt 1) : ‖n3_altL a‖ ≤ ‖a‖ := by
  have : ‖n3_altL a‖ = ‖a‖ := LinearIsometryEquiv.norm_map _ a
  exact this.le

theorem n3_norm_e (j : Fin 7) : ‖E7.e j‖ = 1 := by
  have h := E7.norm_sq_eq (E7.e j)
  have : ∑ i : Fin 7, E7.coord i (E7.e j) * E7.coord i (E7.e j) = 1 := by
    simp only [E7.coord_e]
    simp [Finset.sum_ite_eq']
  rw [this] at h
  have h0 : 0 ≤ ‖E7.e j‖ := norm_nonneg _
  nlinarith

/-- the operator with the single row `u` in position `j` -/
noncomputable def n3_rowOpL (j : Fin 7) : (E7 →L[ℝ] ℝ) →L[ℝ] (E7 →L[ℝ] E7) :=
  LinearMap.mkContinuous
    { toFun := fun u => u.smulRight (E7.e j)
      map_add' := fun u v => by ext w; simp [add_smul]
      map_smul' := fun c u => by ext w; simp [smul_smul] } 1 (fun u => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    show ‖u w • E7.e j‖ ≤ 1 * ‖u‖ * ‖w‖
    rw [norm_smul, n3_norm_e, mul_one, one_mul]
    exact u.le_opNorm w)

theorem n3_rowOpL_apply (j : Fin 7) (u : E7 →L[ℝ] ℝ) (w : E7) : n3_rowOpL j u w = u w • E7.e j := rfl

theorem n3_rowOpL_norm_le (j : Fin 7) : ‖n3_rowOpL j‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- the matrix with rows `R j` -/
noncomputable def n3_mat (R : Fin 7 → Alt 1) : E7 →L[ℝ] E7 := ∑ j, n3_rowOpL j (n3_altL (R j))

theorem n3_mat_coord (R : Fin 7 → Alt 1) (k : Fin 7) (w : E7) : E7.coord k (n3_mat R w) = R k ![w] := by
  simp only [n3_mat, ContinuousLinearMap.sum_apply, map_sum, n3_rowOpL_apply, n3_altL_apply, map_smul,
    E7.coord_e, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq]

/-- Jets of a matrix-valued function from the jets of its rows. -/
theorem n3_altL_norm : ‖n3_altL‖ ≤ 1 :=
  LinearIsometry.norm_toContinuousLinearMap_le _

theorem n3_mat_jb {n : ℕ} {S : Set E7} (hS : IsOpen S) {R : Fin 7 → E7 → Alt 1} {b : Fin 7 → ℝ}
    (hb0 : ∀ j, 0 ≤ b j) (hb : ∀ j, JB n S (R j) (b j)) : JB n S (fun y => n3_mat (fun j => R j y)) (∑ j, b j) := by
  have h := JB.sum hS Finset.univ (f := fun j y => n3_rowOpL j (n3_altL (R j y))) (c := b) (fun j _ => by
    have h1 := (hb j).clm hS (n3_altL)
    have h2 := h1.clm hS (n3_rowOpL j)
    refine h2.mono le_rfl ?_
    have : ‖n3_rowOpL j‖ * (‖n3_altL‖ * b j) ≤ b j := by
      have h3 := n3_rowOpL_norm_le j
      have h4 := n3_altL_norm
      have h5 := hb0 j
      calc ‖n3_rowOpL j‖ * (‖n3_altL‖ * b j) ≤ 1 * (1 * b j) := by gcongr
        _ = b j := by ring
    exact this)
  exact h

/-- the seven coframe forms `θ̃, e⁰, …, e⁵` as rough forms -/
noncomputable def n3_row (I : ConstructionInput) (j : Fin 7) : TauCeti.RoughForm 𝓘₇ (BulkCover I.D) ℝ 1 :=
  Fin.cases (thetaCover I.D).val (fun i => coframeCover I.D i) j

theorem n3_row_at (I : ConstructionInput) (j : Fin 7) (p : BulkCover I.D) :
    (n3_row I j p : Alt 1) = covAlt I p j := by
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩ <;> simp [n3_row, covAlt] <;> rfl

theorem n3_cofrMap_rows (I : ConstructionInput) (Φ : E7 → BulkCover I.D) (y : E7) :
    cofrMap I Φ y = n3_mat (fun j => chartReading Φ (n3_row I j) y) := by
  ext w : 1
  refine E7.ext fun k => ?_
  rw [n3_mat_coord]
  have h1 := coord_cofr I (Φ y) k ((show E7 →L[ℝ] E7 from mfderiv 𝓘₇ 𝓘₇ Φ y) w)
  have h2 : (n3_row I k (Φ y) : Alt 1) = covAlt I (Φ y) k := n3_row_at I k _
  refine h1.trans ?_
  unfold chartReading
  erw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [h2]
  exact congrArg _ (funext fun j => by fin_cases j; rfl)


theorem n3_split (u : E7) : ‖u‖ ^ 2 = (E7.coord 0 u) ^ 2 + ‖u - E7.coord 0 u • E7.e 0‖ ^ 2 := by
  have h1 := E7.norm_sq_eq u
  have h2 := E7.norm_sq_eq (u - E7.coord 0 u • E7.e 0)
  rw [Fin.sum_univ_succ (fun i => E7.coord i u * E7.coord i u)] at h1
  rw [Fin.sum_univ_succ (fun i => E7.coord i (u - E7.coord 0 u • E7.e 0) * E7.coord i (u - E7.coord 0 u • E7.e 0))] at h2
  have h3 : ∀ j : Fin 6, E7.coord j.succ (u - E7.coord 0 u • E7.e 0) = E7.coord j.succ u := by
    intro j; simp [E7.coord_e]
  simp only [h3] at h2
  have h4 : E7.coord 0 (u - E7.coord 0 u • E7.e 0) = 0 := by simp [E7.coord_e]
  rw [h4] at h2
  rw [h1, h2]
  ring

theorem n3_split_coord (u : E7) (j : Fin 6) :
    E7.coord j.succ (u - E7.coord 0 u • E7.e 0) = E7.coord j.succ u := by
  simp [E7.coord_e, Fin.succ_ne_zero]

theorem n3_lower_alg {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (hε0 : ε ≤ 1 / (12 * (K + 1)))
    (L M : E7 →L[ℝ] E7) (a : E7 →L[ℝ] ℝ) (hL0 : ∀ w, E7.coord 0 (L w) = E7.coord 0 w)
    (hLn : ∀ w, ‖L w‖ = ‖w‖) (haK : ‖a‖ ≤ K) (ha0 : a (E7.e 0) = 0)
    (hM0 : ∀ w, E7.coord 0 (M w) = E7.coord 0 w + a w)
    (hMe : ∀ w (j : Fin 6), |E7.coord j.succ (M w) - E7.coord j.succ (L w)| ≤ ε * ‖w‖) :
    ∀ w, 1 / (4 * (K + 1)) * ‖w‖ ≤ ‖M w‖ := by
  intro w
  set X := ‖w‖ with hX
  set w0 := E7.coord 0 w with hw0
  set w' := w - w0 • E7.e 0 with hw'
  set ρ := ‖w'‖ with hρ
  have hX2 : X ^ 2 = w0 ^ 2 + ρ ^ 2 := n3_split w
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hX0 : 0 ≤ X := norm_nonneg _
  have haw : |a w| ≤ K * ρ := by
    have h1 : a w = a w' := by
      simp only [hw', map_sub, map_smul, ha0, smul_zero, sub_zero]
    rw [h1]
    calc |a w'| = ‖a w'‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖a‖ * ‖w'‖ := a.le_opNorm _
      _ ≤ K * ρ := by gcongr
  -- the e-part
  have hFn : ‖L w - E7.coord 0 (L w) • E7.e 0‖ = ρ := by
    have h1 : X ^ 2 = w0 ^ 2 + ‖L w - E7.coord 0 (L w) • E7.e 0‖ ^ 2 := by
      have h0 : (E7.coord 0 (L w)) ^ 2 = w0 ^ 2 := by rw [hL0 w]
      have h5 : ‖L w‖ ^ 2 = X ^ 2 := by rw [hLn]
      have h6 := n3_split (L w)
      linarith
    have h1' : ‖L w - E7.coord 0 (L w) • E7.e 0‖ ^ 2 = ρ ^ 2 := by nlinarith
    exact (sq_eq_sq₀ (norm_nonneg _) hρ0).1 h1'
  have hEF : ‖(M w - E7.coord 0 (M w) • E7.e 0) - (L w - E7.coord 0 (L w) • E7.e 0)‖ ≤ 3 * ε * X := by
    set D := (M w - E7.coord 0 (M w) • E7.e 0) - (L w - E7.coord 0 (L w) • E7.e 0) with hD
    have hc0 : E7.coord 0 D = 0 := by simp [hD, E7.coord_e]
    have h1 := n3_split D
    rw [hc0] at h1
    have hcj : ∀ j : Fin 6, E7.coord j.succ D = E7.coord j.succ (M w) - E7.coord j.succ (L w) := by
      intro j; simp [hD, E7.coord_e]
    have h2 : ‖D‖ ^ 2 = ∑ j : Fin 6, (E7.coord j.succ D) ^ 2 := by
      rw [E7.norm_sq_eq, Fin.sum_univ_succ]
      simp [hc0, sq]
    have h3 : ∀ j : Fin 6, (E7.coord j.succ D) ^ 2 ≤ (ε * X) ^ 2 := by
      intro j; rw [hcj]
      have := hMe w j
      calc _ = |E7.coord j.succ (M w) - E7.coord j.succ (L w)| ^ 2 := (sq_abs _).symm
        _ ≤ (ε * X) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
    have h4 : ‖D‖ ^ 2 ≤ 6 * (ε * X) ^ 2 := by
      rw [h2]
      calc ∑ j : Fin 6, (E7.coord j.succ D) ^ 2 ≤ ∑ _j : Fin 6, (ε * X) ^ 2 := Finset.sum_le_sum fun j _ => h3 j
        _ = 6 * (ε * X) ^ 2 := by simp
    have h5 : ‖D‖ ^ 2 ≤ (3 * ε * X) ^ 2 := by nlinarith [sq_nonneg (ε * X)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h5
  have hEn : ρ - 3 * ε * X ≤ ‖M w - E7.coord 0 (M w) • E7.e 0‖ := by
    have h2 := norm_sub_norm_le (L w - E7.coord 0 (L w) • E7.e 0) (M w - E7.coord 0 (M w) • E7.e 0)
    have h3 := norm_sub_rev (L w - E7.coord 0 (L w) • E7.e 0) (M w - E7.coord 0 (M w) • E7.e 0)
    linarith
  have hMn : ‖M w‖ ^ 2 = (w0 + a w) ^ 2 + ‖M w - E7.coord 0 (M w) • E7.e 0‖ ^ 2 := by
    have h1 : ‖M w‖ ^ 2 = (E7.coord 0 (M w)) ^ 2 + ‖M w - E7.coord 0 (M w) • E7.e 0‖ ^ 2 := n3_split (M w)
    rw [h1, hM0 w]
  -- case analysis
  set δ := 1 / (2 * K + 2) with hδ
  have hKp : 0 < K + 1 := by linarith
  have hδ0 : 0 < δ := by positivity
  have hδ12 : δ ≤ 1 / 2 := by rw [hδ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hc : 1 / (4 * (K + 1)) = δ / 2 := by rw [hδ]; field_simp; ring
  rw [hc]
  have hεδ : 3 * ε ≤ δ / 2 := by
    rw [← hc]
    calc 3 * ε ≤ 3 * (1 / (12 * (K + 1))) := by gcongr
      _ = 1 / (4 * (K + 1)) := by field_simp; ring
  have hMge : |w0 + a w| ≤ ‖M w‖ := by
    have : (w0 + a w) ^ 2 ≤ ‖M w‖ ^ 2 := by rw [hMn]; nlinarith [sq_nonneg ‖M w - E7.coord 0 (M w) • E7.e 0‖]
    exact abs_le.2 (abs_le_of_sq_le_sq' this (norm_nonneg _))
  by_cases hcase : δ * X ≤ ρ
  · have h1 : ρ - 3 * ε * X ≥ δ / 2 * X := by nlinarith
    have h2 : ‖M w - E7.coord 0 (M w) • E7.e 0‖ ≤ ‖M w‖ := by
      have := hMn
      have h3 : ‖M w - E7.coord 0 (M w) • E7.e 0‖ ^ 2 ≤ ‖M w‖ ^ 2 := by nlinarith [sq_nonneg (w0 + a w)]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3
    linarith
  · simp only [not_le] at hcase
    have hw0sq : w0 ^ 2 ≥ (3 / 4) * X ^ 2 := by
      have : ρ < δ * X := hcase
      have hρ2 : ρ ^ 2 ≤ (δ * X) ^ 2 := pow_le_pow_left₀ hρ0 this.le 2
      have : (δ * X) ^ 2 ≤ (1 / 4) * X ^ 2 := by
        rw [mul_pow]; have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ0.le hδ12 2) (sq_nonneg X)
        nlinarith
      nlinarith
    have hw0 : (4 / 5) * X ≤ |w0| := by
      refine (sq_le_sq₀ (by positivity) (abs_nonneg _)).1 ?_
      rw [sq_abs]; nlinarith [sq_nonneg X]
    have hKρ : K * ρ ≤ K * (δ * X) := mul_le_mul_of_nonneg_left hcase.le hK
    have hKδ : K * δ ≤ 1 / 2 := by
      rw [hδ, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h1 : |w0| - |a w| ≤ |w0 + a w| := by
      have := abs_sub_abs_le_abs_sub w0 (-(a w))
      simpa [abs_neg, sub_neg_eq_add] using this
    have h2 : K * (δ * X) ≤ 1 / 2 * X := by
      calc K * (δ * X) = (K * δ) * X := by ring
        _ ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right hKδ hX0
    have h3 : δ / 2 * X ≤ 1 / 4 * X := mul_le_mul_of_nonneg_right (by linarith) hX0
    have h4 : |a w| ≤ K * (δ * X) := haw.trans hKρ
    linarith



/-- **`θ̃` on the circle direction**: if `Φ(y + t e₀) = rotB(s t / g_s)(Φ y)` then `Φ^*θ̃ (e₀) = s`. -/
theorem n3_theta_e0 (I : ConstructionInput) (Φ : E7 → BulkCover I.D) (s : ℝ)
    (hrot : ∀ (y : E7) (t : ℝ), Φ (y + t • E7.e 0) = rotB I (s * t / I.P.gs) (Φ y)) (y : E7)
    (hΦd : MDifferentiableAt 𝓘₇ 𝓘₇ Φ y) :
    chartReading Φ (thetaCover I.D).val y ![E7.e 0] = s := by
  have hgs := I.P.gs_pos
  set p := Φ y with hp
  set τ : ℝ := s / I.P.gs with hτ
  -- the line
  set ℓ : ℝ → E7 := fun t => y + t • E7.e 0 with hℓ
  have hℓd : HasDerivAt ℓ (E7.e 0) 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).smul_const (E7.e 0)).const_add y
    simpa [hℓ] using this
  have hℓm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘₇ ℓ 0 := hℓd.differentiableAt.mdifferentiableAt
  have hℓv : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ ℓ 0 1 = E7.e 0 := by
    rw [mfderiv_eq_fderiv, hℓd.hasFDerivAt.fderiv]
    change (1 : ℝ) • E7.e 0 = E7.e 0
    exact one_smul _ _
  have hy0 : ℓ 0 = y := by simp [hℓ]
  have hΦd' : MDifferentiableAt 𝓘₇ 𝓘₇ Φ (ℓ 0) := by rw [hy0]; exact hΦd
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun t : ℝ => Φ (ℓ t)) 0 1 = mfderiv 𝓘₇ 𝓘₇ Φ y (E7.e 0) := by
    have := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘₇) (I'' := 𝓘₇) (0 : ℝ) hΦd' hℓm)
    refine this.trans ?_
    show mfderiv 𝓘₇ 𝓘₇ Φ (ℓ 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ ℓ 0 1) = _
    rw [hℓv]
    have key2 : ∀ z : E7, z = y → (mfderiv 𝓘₇ 𝓘₇ Φ z (E7.e 0) : E7) = mfderiv 𝓘₇ 𝓘₇ Φ y (E7.e 0) := by
      rintro z rfl; rfl
    exact key2 _ hy0
  -- the line is a rotation orbit
  have hline : (fun t : ℝ => Φ (ℓ t)) = fun t : ℝ => rotB I (τ * t) p := by
    funext t
    show Φ (y + t • E7.e 0) = _
    rw [hrot y t, hτ]
    congr 1
    field_simp
  -- the velocity of the orbit
  set g : ℝ → BulkCover I.D := fun t => rotB I (τ * t) p with hg
  have hrs := dbm_rot_smooth1 I.D p.1
  set γP : ℝ → I.D.P := fun t => I.D.rot (τ * t) p.1 with hγP
  have hmul : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => τ * t) := (contMDiff_const.mul contMDiff_id (n := ∞))
  have hmulv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => τ * t) 0 1 = τ := by
    have hd : HasDerivAt (fun t : ℝ => τ * t) τ 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul τ
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    exact one_mul τ
  have hγv : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ γP 0 1 = τ • mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun r : ℝ => I.D.rot r p.1) (τ * 0) 1 := by
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘₇) (0 : ℝ)
      ((hrs.mdifferentiableAt (by simp)) : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘₇ (fun r : ℝ => I.D.rot r p.1) (τ * 0))
      ((hmul.mdifferentiableAt (by simp)) : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => τ * t) 0)
    have h2 := congrArg (fun L => L (1 : ℝ)) hcomp
    refine h2.trans ?_
    show mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun r : ℝ => I.D.rot r p.1) ((fun t : ℝ => τ * t) 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => τ * t) 0 1) = _
    rw [hmulv]
    have hL := (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun r : ℝ => I.D.rot r p.1) (τ * 0)).map_smul τ (1 : ℝ)
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun r : ℝ => I.D.rot r p.1) (τ * 0)) (show (τ : ℝ) = τ • (1 : ℝ) by simp)).trans hL
  have hgv : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ g 0 1 = mfderiv 𝓘(ℝ, ℝ) 𝓘₇ γP 0 1 :=
    (TauCeti.Manifold.mfderiv_subtype_val_comp_apply (J := 𝓘(ℝ, ℝ)) (I := 𝓘₇)
      (U := bulkCoverOpens I.D) (f := g) (x := (0 : ℝ)) (1 : ℝ)).symm
  have hθv : (thetaCover I.D).val (g 0) ![mfderiv 𝓘(ℝ, ℝ) 𝓘₇ g 0 1] = I.P.gs * τ := by
    refine (bt_theta_apply I.D (g 0) _).trans ?_
    rw [hgv, hγv]
    show I.D.θ.val (I.D.rot (τ * 0) p.1) ![τ • mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun r : ℝ => I.D.rot r p.1) (τ * 0) 1] = _
    erw [bt_alt1_smul, dbm_rotVel I.D p.1 (τ * 0)]
    ring
  -- assemble
  have hΦy : Φ y = g 0 := by
    have := congrFun hline 0
    rw [show Φ y = Φ (ℓ 0) by rw [hy0]]
    exact this
  have hcr : chartReading Φ (thetaCover I.D).val y ![E7.e 0] =
      (thetaCover I.D).val (Φ y) ![mfderiv 𝓘₇ 𝓘₇ Φ y (E7.e 0)] := by
    unfold chartReading
    erw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    exact congrArg _ (funext fun j => by fin_cases j; rfl)
  have key : ∀ (a b : BulkCover I.D) (u v : E7), a = b → u = v →
      (thetaCover I.D).val a ![u] = (thetaCover I.D).val b ![v] := by
    rintro a b u v rfl rfl; rfl
  have h1' : (mfderiv 𝓘₇ 𝓘₇ Φ y (E7.e 0) : E7) = (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ g 0 1 : E7) := by
    rw [← h1, hline]
    rfl
  rw [hcr]
  refine (key _ _ _ _ hΦy h1').trans ?_
  rw [hθv, hτ]; field_simp

end N3
end ArrNear
end Approx
end EinsteinSmallDiameter
