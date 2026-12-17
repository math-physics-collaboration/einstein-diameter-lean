import EinsteinSmallDiameter.Approx.AtlasFamilyDefs
import EinsteinSmallDiameter.Approx.RminLip7
import EinsteinSmallDiameter.Approx.AtlasCptAux1
/-!
# Bulk atlas, auxiliary 4: a priori estimates for horizontal base curves

`abx_rmin_step` (one forward step of the `r_min` Lipschitz estimate along a horizontal base curve in the chart), `abx_gronwall`
(coordinate bound), `abx_compact` (compactness of `{r ≥ c, |toE6 π p| ≤ ρ}`).
-/

open scoped ContDiff Manifold
open Set
namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil Curv BulkTorsion RminLip

/-- The vector field of the horizontal base curve in the chart `toE6`. -/
noncomputable def abxF (P : Params) (w : E6) (z : E6) : E6 :=
  ∑ a : Fin 6, w a • frameVec P (toE6.symm z) a

theorem abx_eLin_abxF (P : Params) (w : E6) (z : E6) (a : Fin 6) :
    eLin P (toE6.symm z) a (abxF P w z) = w a := by
  unfold abxF
  rw [map_sum]
  simp [eLin_frameVec]

theorem abx_rmlSpeed (P : Params) (w : E6) (z : E6) (lam : ℝ) (hl : 0 ≤ lam) :
    rmlSpeed P z (lam • abxF P w z) = lam * ‖w‖ := by
  unfold rmlSpeed
  have : ∀ a : Fin 6, eLin P (toE6.symm z) a (lam • abxF P w z) = lam * w a := by
    intro a; rw [map_smul, abx_eLin_abxF]; rfl
  simp only [this]
  rw [EuclideanSpace.norm_eq]
  have : ∑ a : Fin 6, (lam * w a) ^ 2 = lam ^ 2 * ∑ a : Fin 6, ‖w a‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.norm_eq_abs, sq_abs]; ring
  rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl]

/-- **One forward step of the `r_min` estimate along a horizontal base curve.** -/
theorem abx_rmin_step (P : Params) (w : E6) (u : ℝ → E6) (x lam : ℝ) (hlam : 0 < lam)
    (hsm : ∀ t ∈ Icc (x - lam / 4) (x + 5 / 4 * lam), ContDiffAt ℝ ∞ u t)
    (hd : ∀ t ∈ Icc (x - lam / 4) (x + 5 / 4 * lam), HasDerivAt u (abxF P w (u t)) t)
    (hmt : Scales.mt P * (lam * ‖w‖) ≤ 1 / 10) :
    |rmin P.L2 P.L3 P.LT (toE6.symm (u (x + lam))) - rmin P.L2 P.L3 P.LT (toE6.symm (u x))|
      ≤ 2 * (lam * ‖w‖) := by
  set ψ : ℝ → ℝ := sqIcc 0 1 with hψ
  have hψs : ContDiff ℝ ∞ ψ := acpt_sqIcc_contDiff 0 1
  have hψid : ∀ s ∈ Icc (0 : ℝ) 1, ψ s = s := fun s hs => acpt_sqIcc_eq zero_lt_one hs
  have hψb : ∀ s, -1 / 4 ≤ ψ s ∧ ψ s ≤ 5 / 4 := by
    intro s
    have := acpt_sqIcc_bounds (a := 0) (b := 1) zero_lt_one s
    constructor <;> linarith [this.1, this.2]
  have hrange : ∀ s, x + lam * ψ s ∈ Icc (x - lam / 4) (x + 5 / 4 * lam) := by
    intro s
    obtain ⟨h1, h2⟩ := hψb s
    constructor <;> nlinarith
  set g : ℝ → E6 := fun s => u (x + lam * ψ s) with hg
  have hgs : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro s
    exact (hsm _ (hrange s)).comp s ((contDiff_const.add (contDiff_const.mul hψs)).contDiffAt)
  have hL : 0 ≤ lam * ‖w‖ := by positivity
  have hsp : ∀ t ∈ Icc (0 : ℝ) 1, rmlSpeed P (g t) (deriv g t) ≤ lam * ‖w‖ := by
    intro t ht
    have hψd : HasDerivWithinAt ψ 1 (Icc (0 : ℝ) 1) t :=
      (hasDerivWithinAt_id t _).congr (fun z hz => hψid z hz) (hψid t ht)
    have hψd' : deriv ψ t = 1 :=
      ((uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
        (hψs.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt hψd)
    have hlin : HasDerivAt (fun s => x + lam * ψ s) (lam * deriv ψ t) t :=
      ((hψs.differentiable (by simp) t).hasDerivAt.const_mul lam).const_add x
    have hdu := (hd _ (hrange t)).scomp t hlin
    have hgd : deriv g t = (lam * deriv ψ t) • abxF P w (u (x + lam * ψ t)) := hdu.deriv
    rw [hgd, hψd', mul_one]
    have : g t = u (x + lam * ψ t) := rfl
    rw [this, abx_rmlSpeed P w _ lam hlam.le]
  have key := rml_rmin_lip_free P g hgs (lam * ‖w‖) hL hsp hmt
  have g1 : g 1 = u (x + lam) := by simp only [hg, hψid 1 ⟨zero_le_one, le_rfl⟩, mul_one]
  have g0 : g 0 = u x := by simp only [hg, hψid 0 ⟨le_rfl, zero_le_one⟩, mul_zero, add_zero]
  rwa [g1, g0] at key

theorem abx_frame_bound (P : Params) (y : H) (a : Fin 6) :
    ‖frameVec P y a‖ ≤ (P.LT⁻¹ + P.L2⁻¹ + P.L3⁻¹) * (1 + 2 * ‖toE6 y‖) := by
  have hT : 0 < P.LT⁻¹ := inv_pos.2 P.LT_pos
  have h2 : 0 < P.L2⁻¹ := inv_pos.2 P.L2_pos
  have h3 : 0 < P.L3⁻¹ := inv_pos.2 P.L3_pos
  have b : ∀ i : Fin 6, |toE6 y i| ≤ ‖toE6 y‖ := fun i => by simpa using PiLp.norm_apply_le (toE6 y) i
  have n0 := norm_nonneg (toE6 y)
  have y2 : |y.y2| ≤ ‖toE6 y‖ := by simpa using b 1
  have y3 : |y.y3| ≤ ‖toE6 y‖ := by simpa using b 2
  have y4 : |y.y4| ≤ ‖toE6 y‖ := by simpa using b 3
  have key1 : ∀ (c : ℝ) (i : Fin 6), ‖c • (EuclideanSpace.single i (1 : ℝ) : E6)‖ = |c| := by
    intro c i; rw [norm_smul]; simp
  have key2 : ∀ (c t : ℝ) (i j : Fin 6),
      ‖c • ((EuclideanSpace.single i (1 : ℝ) : E6) + t • EuclideanSpace.single j 1)‖ ≤ |c| * (1 + |t|) := by
    intro c t i j
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    refine (norm_add_le _ _).trans ?_
    simp [norm_smul]
  have key3 : ∀ (c t s : ℝ) (i j k : Fin 6),
      ‖c • ((EuclideanSpace.single i (1 : ℝ) : E6) + t • EuclideanSpace.single j 1 + s • EuclideanSpace.single k 1)‖
        ≤ |c| * (1 + |t| + |s|) := by
    intro c t s i j k
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans ?_) ?_ <;> simp [norm_smul]
  have a1 := abs_of_pos hT
  have a2 := abs_of_pos h2
  have a3 := abs_of_pos h3
  fin_cases a
  · have := key1 P.LT⁻¹ 0
    show ‖P.LT⁻¹ • (EuclideanSpace.single 0 (1:ℝ) : E6)‖ ≤ _
    rw [this, a1]; nlinarith
  · have := key1 P.L2⁻¹ 1
    show ‖P.L2⁻¹ • (EuclideanSpace.single 1 (1:ℝ) : E6)‖ ≤ _
    rw [this, a2]; nlinarith
  · have := key2 P.L3⁻¹ y.y2 2 0
    show ‖P.L3⁻¹ • ((EuclideanSpace.single 2 (1:ℝ) : E6) + y.y2 • EuclideanSpace.single 0 1)‖ ≤ _
    rw [a3] at this
    nlinarith [mul_le_mul_of_nonneg_left y2 h3.le]
  · have := key2 P.L2⁻¹ y.y3 3 5
    show ‖P.L2⁻¹ • ((EuclideanSpace.single 3 (1:ℝ) : E6) + y.y3 • EuclideanSpace.single 5 1)‖ ≤ _
    rw [a2] at this
    nlinarith [mul_le_mul_of_nonneg_left y3 h2.le]
  · have := key3 P.L3⁻¹ y.y4 y.y2 4 0 5
    show ‖P.L3⁻¹ • ((EuclideanSpace.single 4 (1:ℝ) : E6) + y.y4 • EuclideanSpace.single 0 1 +
      y.y2 • EuclideanSpace.single 5 1)‖ ≤ _
    rw [a3] at this
    nlinarith [mul_le_mul_of_nonneg_left y2 h3.le, mul_le_mul_of_nonneg_left y4 h3.le]
  · have := key1 P.LT⁻¹ 5
    show ‖P.LT⁻¹ • (EuclideanSpace.single 5 (1:ℝ) : E6)‖ ≤ _
    rw [this, a1]; nlinarith

theorem abx_abxF_bound (P : Params) (w : E6) (z : E6) :
    ‖abxF P w z‖ ≤ 6 * ‖w‖ * (P.LT⁻¹ + P.L2⁻¹ + P.L3⁻¹) * (1 + 2 * ‖z‖) := by
  unfold abxF
  refine (norm_sum_le _ _).trans ?_
  have hC : 0 ≤ P.LT⁻¹ + P.L2⁻¹ + P.L3⁻¹ := by
    have := P.LT_pos; have := P.L2_pos; have := P.L3_pos; positivity
  have : ∀ a ∈ (Finset.univ : Finset (Fin 6)), ‖w a • frameVec P (toE6.symm z) a‖ ≤
      ‖w‖ * ((P.LT⁻¹ + P.L2⁻¹ + P.L3⁻¹) * (1 + 2 * ‖z‖)) := by
    intro a _
    rw [norm_smul]
    have h1 : ‖w a‖ ≤ ‖w‖ := by simpa using PiLp.norm_apply_le w a
    have h2 := abx_frame_bound P (toE6.symm z) a
    simp only [Equiv.apply_symm_apply] at h2
    exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum this).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith

theorem abx_gronwall (P : Params) (w : E6) (u : ℝ → E6) (t1 : ℝ) (ht1 : 0 ≤ t1) (ht1' : t1 ≤ 1)
    (hd : ∀ t ∈ Icc (0 : ℝ) t1, HasDerivAt u (abxF P w (u t)) t) :
    ∀ t ∈ Icc (0 : ℝ) t1, ‖u t‖ ≤
      (‖u 0‖ + 1) * Real.exp (12 * ‖w‖ * (P.LT⁻¹ + P.L2⁻¹ + P.L3⁻¹) + 1) := by
  set Cf := P.LT⁻¹ + P.L2⁻¹ + P.L3⁻¹ with hCf
  have hC : 0 ≤ Cf := by
    have := P.LT_pos; have := P.L2_pos; have := P.L3_pos; positivity
  set K : ℝ := 12 * ‖w‖ * Cf + 1 with hK
  set ε : ℝ := 6 * ‖w‖ * Cf with hε
  have hw := norm_nonneg w
  have hK0 : 0 < K := by positivity
  have hεK : ε ≤ K := by nlinarith
  have hε0 : 0 ≤ ε := by positivity
  have hcont : ContinuousOn u (Icc 0 t1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hder : ∀ x ∈ Ico (0 : ℝ) t1, HasDerivWithinAt u (abxF P w (u x)) (Ici x) x :=
    fun x hx => (hd x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt
  have hb : ∀ x ∈ Ico (0 : ℝ) t1, ‖abxF P w (u x)‖ ≤ K * ‖u x‖ + ε := by
    intro x _
    have := abx_abxF_bound P w (u x)
    nlinarith [norm_nonneg (u x), mul_nonneg hw hC]
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le hcont hder (le_refl ‖u 0‖) hb
  intro t ht
  refine (hG t ht).trans ?_
  rw [gronwallBound_of_K_ne_0 hK0.ne']
  simp only [sub_zero]
  have he1 : Real.exp (K * t) ≤ Real.exp K := Real.exp_le_exp.2 (by nlinarith [ht.1, ht.2])
  have he0 : 1 ≤ Real.exp (K * t) := Real.one_le_exp (by nlinarith [ht.1])
  have hr : ε / K ≤ 1 := (div_le_one hK0).2 hεK
  have hr0 : 0 ≤ ε / K := div_nonneg hε0 hK0.le
  have : ε / K * (Real.exp (K * t) - 1) ≤ Real.exp K := by
    calc ε / K * (Real.exp (K * t) - 1) ≤ 1 * (Real.exp (K * t) - 1) :=
          mul_le_mul_of_nonneg_right hr (by linarith)
      _ ≤ Real.exp K := by linarith
  nlinarith [norm_nonneg (u 0), Real.exp_pos K]

/-- The sets `{r ≥ c, ‖toE6 π p‖ ≤ ρ}` of the bulk cover are compact for `c > R`. -/
theorem abx_compact (I : ConstructionInput) {c : ℝ} (hc : I.P.R < c) (ρ : ℝ) :
    IsCompact {p : BulkCover I.D | c ≤ rTot I.D p ∧ ‖toE6 (bulkProj I.D p)‖ ≤ ρ} := by
  have : T2Space H := isOpenEmbedding_toE6.isEmbedding.t2Space
  have hrc := continuous_rmin I.P.L2_pos I.P.L3_pos I.P.LT_pos
  set K : Set H := toE6.symm '' Metric.closedBall (0 : E6) ρ with hKdef
  have hK : IsCompact K := (isCompact_closedBall _ _).image continuous_toE6_symm
  have hKmem : ∀ y : H, y ∈ K ↔ ‖toE6 y‖ ≤ ρ := by
    intro y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro h
      exact ⟨toE6 y, by simpa using h, by simp⟩
  set K'' : Set H := K ∩ {y | c ≤ rmin I.P.L2 I.P.L3 I.P.LT y} with hK''
  have hK''c : IsCompact K'' := hK.inter_right (isClosed_le continuous_const hrc)
  set K0 : Set HcircOpens := (Subtype.val : HcircOpens → H) ⁻¹' K'' with hK0
  have hK0c : IsCompact K0 := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert hK''c using 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy
      refine ⟨⟨y, ?_⟩, hy, rfl⟩
      exact (rmin_pos_iff I.P.L2_pos I.P.L3_pos I.P.LT_pos y).1 (lt_of_lt_of_le (lt_trans I.P.R_pos hc) hy.2)
  have hcomp := isCompact_proj_preimage I.D hK0c
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  convert hcomp using 1
  ext p
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    exact ⟨(hKmem _).2 h2, h1⟩
  · intro hp
    have hp1 : ((I.D.proj p : HcircOpens) : H) ∈ K := hp.1
    have hp2 : c ≤ rTot I.D p := hp.2
    exact ⟨⟨p, lt_of_lt_of_le hc hp2⟩, ⟨hp2, (hKmem _).1 hp1⟩, rfl⟩

end Approx
end EinsteinSmallDiameter
