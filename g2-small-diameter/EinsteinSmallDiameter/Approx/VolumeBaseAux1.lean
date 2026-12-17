import EinsteinSmallDiameter.Construction.Tubes
import EinsteinSmallDiameter.Construction.Complement
import EinsteinSmallDiameter.Construction.Stabiliser
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Helpers for `VolumeBase`

Fundamental boxes and the tube estimate:
* The box `[0,2]⁶` (`volBox`) is not a cover: `Γ` has covolume `512`, `Π̂/Γ` has order `8`, so a fundamental domain of
  `Π̂` has volume `64 =` volume of `[0,2]⁶`, and `[0,2]⁶` is not a fundamental domain.
  `Γ` is NOT "all coordinates even": it has the congruences `u ≡ v, m ≡ n, p ≡ r (mod 2)`.
  The `Γ`-fundamental box is `volBoxG = [0,4]×[0,2]×[0,2]×[0,4]×[0,4]×[0,2]` (volume `512`);
  `vb_box_cover'` covers it already by `Γ`-translates (`L γ`, `γ ∈ Γ`).
* The box `[0,2]³` (`volBox3`) is not a cover: `Γ ∩ N_σ = {(4a,4b,4c)}` (parity conditions with `v = n = r = 0`) and
  `coreGroup/Γ_N` has order `4`, so a fundamental domain has volume `16 > 8`. The box `volBox3G = [0,4]×[0,4]×[0,2]`
  (volume `32`) is covered by `vb_box3_cover'`; it uses only `L γ` and `L γ ∘ θ₁`, `γ = (4a,4b,4c,0,0,0)`.
* `vb_tube_meas'` is for `volBoxG` with constant `18432` (each plane pins two coordinates;
  `volume {x ∈ [0,ℓ] : dist(x-δ,2ℤ) ≤ s} ≤ 8s` for `ℓ ≤ 4`).
The consumers (`VolumeBulk`, `VolumeFamily`, `AtlasFamilyLeaves`) use `volBoxG`, `volBox3G` and the primed lemmas;
`volume volBox3G = 32`, `volume volBoxG = 512`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

namespace EinsteinSmallDiameter
namespace Approx

open Construction Nil

/-- The `Γ`-fundamental box `[0,4]×[0,2]×[0,2]×[0,4]×[0,4]×[0,2]` of `H`. -/
def volBoxG : Set H :=
  {y | 0 ≤ y.y1 ∧ y.y1 ≤ 4 ∧ 0 ≤ y.y2 ∧ y.y2 ≤ 2 ∧ 0 ≤ y.y3 ∧ y.y3 ≤ 2 ∧
    0 ≤ y.y4 ∧ y.y4 ≤ 4 ∧ 0 ≤ y.y5 ∧ y.y5 ≤ 4 ∧ 0 ≤ y.y6 ∧ y.y6 ≤ 2}

/-- Window of length 2 for the `2ℤ`-translates. -/
theorem vbx_round1 (x : ℝ) : ∃ m : ℤ, 0 ≤ x + 2 * m ∧ x + 2 * m ≤ 2 := by
  refine ⟨-⌊x / 2⌋, ?_, ?_⟩ <;> push_cast <;>
    nlinarith [Int.floor_le (x / 2), Int.lt_floor_add_one (x / 2)]

/-- Window of length 4 with a prescribed parity of the translation. -/
theorem vbx_round4 (x : ℝ) (q : ℤ) : ∃ n : ℤ, (n - q) % 2 = 0 ∧ 0 ≤ x + 2 * n ∧ x + 2 * n ≤ 4 := by
  obtain ⟨m, h1, h2⟩ := vbx_round1 x
  by_cases h : (m - q) % 2 = 0
  · exact ⟨m, h, by linarith, by linarith⟩
  · refine ⟨m + 1, by omega, ?_, ?_⟩ <;> push_cast <;> linarith

/-- `Γ`-translates cover `H` by the box `volBoxG`. -/
theorem vb_box_cover' (y : H) : ∃ π ∈ Pihat, (π : H → H) y ∈ volBoxG := by
  obtain ⟨m, hm1, hm2⟩ := vbx_round1 y.y2
  obtain ⟨p, hp1, hp2⟩ := vbx_round1 y.y3
  obtain ⟨n, hn, hn1, hn2⟩ := vbx_round4 y.y4 m
  obtain ⟨r, hr, hr1, hr2⟩ := vbx_round4 y.y5 p
  obtain ⟨v, hv1, hv2⟩ := vbx_round1 (y.y6 + 2 * m * y.y5 + 2 * p * y.y4)
  obtain ⟨u, hu, hu1, hu2⟩ := vbx_round4 (y.y1 + 2 * m * y.y3 + 2 * n * y.y5) v
  have hγ : gam u v m n p r ∈ Gamma := gam_mem (by omega) (by omega) (by omega)
  refine ⟨L (gam u v m n p r), Pi_le_Pihat (GammaP_le_Pi (L_mem_GammaP hγ)), ?_⟩
  simp only [L_apply, volBoxG, Set.mem_setOf_eq, H.mul_y1, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5,
    H.mul_y6, gam]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The box `[0,4]×[0,4]×[0,2]` of `ℝ³`. -/
def volBox3G : Set E3 := {n | 0 ≤ n 0 ∧ n 0 ≤ 4 ∧ 0 ≤ n 1 ∧ n 1 ≤ 4 ∧ 0 ≤ n 2 ∧ n 2 ≤ 2}

/-- Membership in `coreGroup` from two coordinate-wise plane conditions. -/
lemma vbx_mem_core_aux {π : Equiv.Perm H} (hπ : π ∈ Pi)
    (h1 : ∀ y : H, y.y4 = 0 → y.y5 = 0 → y.y6 = 0 →
      (π y).y4 = 0 ∧ (π y).y5 = 0 ∧ (π y).y6 = 0)
    (h2 : ∀ y : H, y.y4 = 0 → y.y5 = 0 → y.y6 = 0 →
      (π⁻¹ y).y4 = 0 ∧ (π⁻¹ y).y5 = 0 ∧ (π⁻¹ y).y6 = 0) : π ∈ coreGroup := by
  refine ⟨hπ, ?_⟩
  show π • plane Fam.F0 0 0 0 = plane Fam.F0 0 0 0
  ext y
  simp only [plane, Int.cast_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h1 x hx.1 hx.2.1 hx.2.2
  · intro hy
    exact ⟨π⁻¹ y, h2 y hy.1 hy.2.1 hy.2.2, by simp⟩

/-- `coreGroup`-translates of `volBox3G` cover `ℝ³`. -/
theorem vb_box3_cover' (n : E3) : ∃ g : coreGroup, coreN g.1 n ∈ volBox3G := by
  obtain ⟨c0, hc0⟩ : ∃ c : ℤ, 0 ≤ n 2 + 4 * c ∧ n 2 + 4 * c < 4 :=
    ⟨-⌊n 2 / 4⌋, by push_cast; nlinarith [Int.floor_le (n 2 / 4)],
      by push_cast; nlinarith [Int.lt_floor_add_one (n 2 / 4)]⟩
  by_cases hc : n 2 + 4 * c0 ≤ 2
  · obtain ⟨b, hb⟩ : ∃ b : ℤ, 0 ≤ n 1 + 4 * b ∧ n 1 + 4 * b ≤ 4 :=
      ⟨-⌊n 1 / 4⌋, by push_cast; nlinarith [Int.floor_le (n 1 / 4)],
        by push_cast; nlinarith [Int.lt_floor_add_one (n 1 / 4)]⟩
    obtain ⟨a, ha⟩ : ∃ a : ℤ, 0 ≤ n 0 + 4 * b * n 2 + 4 * a ∧ n 0 + 4 * b * n 2 + 4 * a ≤ 4 :=
      ⟨-⌊(n 0 + 4 * b * n 2) / 4⌋, by push_cast; nlinarith [Int.floor_le ((n 0 + 4 * b * n 2) / 4)],
        by push_cast; nlinarith [Int.lt_floor_add_one ((n 0 + 4 * b * n 2) / 4)]⟩
    have hγ : gam (2 * a) 0 (2 * b) 0 (2 * c0) 0 ∈ Gamma := gam_mem (by omega) (by omega) (by omega)
    have hmem : L (gam (2 * a) 0 (2 * b) 0 (2 * c0) 0) ∈ coreGroup := by
      refine vbx_mem_core_aux (GammaP_le_Pi (L_mem_GammaP hγ)) ?_ ?_
      · intro y h4 h5 h6; simp [gam, h4, h5, h6]
      · intro y h4 h5 h6
        rw [← L_inv]
        simp [gam, h4, h5, h6]
    refine ⟨⟨_, hmem⟩, ?_⟩
    simp [coreN, nPoint, prodChart, volBox3G, gam]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [hb.1, hb.2, ha.1, ha.2, hc0.1, hc0.2]
  · obtain ⟨b, hb⟩ : ∃ b : ℤ, 0 ≤ -n 1 + 4 * b ∧ -n 1 + 4 * b ≤ 4 :=
      ⟨-⌊-n 1 / 4⌋, by push_cast; nlinarith [Int.floor_le (-n 1 / 4)],
        by push_cast; nlinarith [Int.lt_floor_add_one (-n 1 / 4)]⟩
    obtain ⟨a, ha⟩ : ∃ a : ℤ, 0 ≤ -n 0 + 4 * b * (n 2 + 2) + 4 * a ∧
        -n 0 + 4 * b * (n 2 + 2) + 4 * a ≤ 4 :=
      ⟨-⌊(-n 0 + 4 * b * (n 2 + 2)) / 4⌋, by push_cast; nlinarith [Int.floor_le ((-n 0 + 4 * b * (n 2 + 2)) / 4)],
        by push_cast; nlinarith [Int.lt_floor_add_one ((-n 0 + 4 * b * (n 2 + 2)) / 4)]⟩
    have hγ : gam (2 * a) 0 (2 * b) 0 (2 * (c0 - 1)) 0 ∈ Gamma :=
      gam_mem (by omega) (by omega) (by omega)
    have hmem : L (gam (2 * a) 0 (2 * b) 0 (2 * (c0 - 1)) 0) * theta1 ∈ coreGroup := by
      refine vbx_mem_core_aux (mul_mem (GammaP_le_Pi (L_mem_GammaP hγ)) theta1_mem_Pi) ?_ ?_
      · intro y h4 h5 h6; simp [theta1_apply, gam, h4, h5, h6]
      · intro y h4 h5 h6
        rw [mul_inv_rev, theta1_inv, ← L_inv]
        simp [theta1_apply, gam, h4, h5, h6]
    refine ⟨⟨_, hmem⟩, ?_⟩
    simp [coreN, nPoint, prodChart, volBox3G, gam, theta1_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [hb.1, hb.2, ha.1, ha.2, hc0.1, hc0.2]

/-- Measure of the `2ℤ+δ`-neighbourhood inside `[0,ℓ]`, `ℓ ≤ 4`. -/
theorem vbx_C_meas (δ s ℓ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s) (hℓ : ℓ ≤ 4) :
    volume ({x : ℝ | ∃ a : ℤ, |x - (2 * a + δ)| ≤ s} ∩ Icc 0 ℓ) ≤ ENNReal.ofReal (8 * s) := by
  by_cases hs1 : s ≤ 1
  · have hsub : {x : ℝ | ∃ a : ℤ, |x - (2 * a + δ)| ≤ s} ∩ Icc 0 ℓ ⊆
        ⋃ a ∈ Finset.Icc (-1 : ℤ) 2, Icc (2 * (a : ℝ) + δ - s) (2 * a + δ + s) := by
      rintro x ⟨⟨a, ha⟩, hx0, hxℓ⟩
      rw [abs_le] at ha
      simp only [mem_iUnion]
      refine ⟨a, ?_, by constructor <;> linarith⟩
      have h1 : (-2 : ℝ) ≤ 2 * a := by linarith
      have h2 : (2 * (a : ℝ)) ≤ 5 := by linarith
      have h1' : (-2 : ℤ) ≤ 2 * a := by exact_mod_cast h1
      have h2' : 2 * a ≤ (5 : ℤ) := by exact_mod_cast h2
      simp only [Finset.mem_Icc]; omega
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have : ∀ a ∈ Finset.Icc (-1 : ℤ) 2,
        volume (Icc (2 * (a : ℝ) + δ - s) (2 * a + δ + s)) = ENNReal.ofReal (2 * s) := by
      intro a _
      rw [Real.volume_Icc]; congr 1; ring
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_const, Int.card_Icc]
    have h8 : ENNReal.ofReal (8 * s) = 4 * ENNReal.ofReal (2 * s) := by
      rw [show 8 * s = 4 * (2 * s) by ring, ENNReal.ofReal_mul (by norm_num)]; norm_num
    rw [h8, nsmul_eq_mul]
    apply le_of_eq; norm_num
  · push Not at hs1
    refine (measure_mono inter_subset_right).trans ?_
    rw [Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    linarith

/-- Measure of a box with two pinned coordinates. -/
theorem vbx_pin_meas (ℓ : Fin 6 → ℝ) (i j : Fin 6) (hij : i ≠ j) (A B : Set ℝ) (a b : ℝ)
    (hA : volume (A ∩ Icc 0 (ℓ i)) ≤ ENNReal.ofReal a)
    (hB : volume (B ∩ Icc 0 (ℓ j)) ≤ ENNReal.ofReal b) :
    volume {z : EuclideanSpace ℝ (Fin 6) | (∀ k, z k ∈ Icc 0 (ℓ k)) ∧ z i ∈ A ∧ z j ∈ B} ≤
      ENNReal.ofReal a * ENNReal.ofReal b *
        ∏ k, (if k = i ∨ k = j then 1 else ENNReal.ofReal (ℓ k)) := by
  let A' : Fin 6 → Set ℝ := fun k => if k = i then A ∩ Icc 0 (ℓ i) else if k = j then B ∩ Icc 0 (ℓ j)
    else Icc 0 (ℓ k)
  have hsub : {z : EuclideanSpace ℝ (Fin 6) | (∀ k, z k ∈ Icc 0 (ℓ k)) ∧ z i ∈ A ∧ z j ∈ B} ⊆
      ((MeasurableEquiv.toLp 2 (Fin 6 → ℝ)).symm) ⁻¹' (Set.pi univ A') := by
    rintro z ⟨h, hi, hj⟩
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies]
    intro k
    show z k ∈ A' k
    simp only [A']
    split_ifs with h1 h2
    · rw [h1]; exact ⟨hi, h i⟩
    · rw [h2]; exact ⟨hj, h j⟩
    · exact h k
  refine (measure_mono hsub).trans ?_
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 6)).measure_preimage_equiv, volume_pi_pi]
  have key : ∀ k, volume (A' k) ≤ (if k = i then ENNReal.ofReal a else if k = j then ENNReal.ofReal b
      else ENNReal.ofReal (ℓ k)) := by
    intro k
    simp only [A']
    split_ifs with h1 h2
    · exact hA
    · exact hB
    · rw [Real.volume_Icc]; simp
  refine (Finset.prod_le_prod' fun k _ => key k).trans (le_of_eq ?_)
  have hpt : ∀ k : Fin 6, (if k = i then ENNReal.ofReal a else if k = j then ENNReal.ofReal b
      else ENNReal.ofReal (ℓ k)) = ((if k = i then ENNReal.ofReal a else 1) *
        (if k = j then ENNReal.ofReal b else 1)) * (if k = i ∨ k = j then 1 else ENNReal.ofReal (ℓ k)) := by
    intro k
    by_cases h1 : k = i
    · have : k ≠ j := fun h => hij (h1.symm.trans h)
      simp [h1, hij]
    · by_cases h2 : k = j
      · have hji : j ≠ i := h2 ▸ h1
        simp [h1, h2, hji]
      · simp [h1, h2]
  rw [Finset.prod_congr rfl fun k _ => hpt k, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_ite_eq', Finset.prod_ite_eq']
  simp


/-- side lengths of `volBoxG` -/
def vbxL : Fin 6 → ℝ := ![4, 2, 2, 4, 4, 2]

/-- `vbx_pin_meas` for the box `volBoxG`. -/
theorem vbx_pin_meas' (i j : Fin 6) (hij : i ≠ j) (δ1 δ2 s1 s2 : ℝ) (h1 : 0 ≤ δ1) (h1' : δ1 ≤ 1)
    (h2 : 0 ≤ δ2) (h2' : δ2 ≤ 1) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) :
    volume {z : EuclideanSpace ℝ (Fin 6) | (∀ k, z k ∈ Icc 0 (vbxL k)) ∧
        z i ∈ {x : ℝ | ∃ a : ℤ, |x - (2 * a + δ1)| ≤ s1} ∧
        z j ∈ {x : ℝ | ∃ a : ℤ, |x - (2 * a + δ2)| ≤ s2}} ≤
      ENNReal.ofReal (8 * s1 * (8 * s2) * ∏ k, (if k = i ∨ k = j then 1 else vbxL k)) := by
  have hL : ∀ k, vbxL k ≤ 4 := by intro k; fin_cases k <;> simp [vbxL] <;> norm_num
  have hL0 : ∀ k, 0 ≤ vbxL k := by intro k; fin_cases k <;> simp [vbxL] <;> norm_num
  refine (vbx_pin_meas vbxL i j hij _ _ _ _ (vbx_C_meas δ1 s1 _ h1 h1' hs1 (hL i))
    (vbx_C_meas δ2 s2 _ h2 h2' hs2 (hL j))).trans (le_of_eq ?_)
  have hprod : ∏ k : Fin 6, (if k = i ∨ k = j then (1 : ℝ≥0∞) else ENNReal.ofReal (vbxL k)) =
      ENNReal.ofReal (∏ k : Fin 6, (if k = i ∨ k = j then (1 : ℝ) else vbxL k)) := by
    rw [ENNReal.ofReal_prod_of_nonneg]
    · refine Finset.prod_congr rfl fun k _ => ?_
      split_ifs <;> simp
    · intro k _; split_ifs
      · exact zero_le_one
      · exact hL0 k
  rw [hprod, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- `rmin ≤ t` gives a plane with both pinned coordinates within `(t+ε)/L` of `2ℤ`. -/
theorem vbx_rmin_near {L2 L3 LT : ℝ} (h2 : 0 < L2) (h3 : 0 < L3) (y : H) {t ε : ℝ} (hε : 0 < ε)
    (hr : rmin L2 L3 LT y ≤ t) :
    ∃ (F : Fam) (a b : ℤ), |((Phi F)⁻¹ y).y4 - 2 * a| ≤ (t + ε) / L2 ∧
      |((Phi F)⁻¹ y).y5 - 2 * b| ≤ (t + ε) / L3 := by
  have hlt : rmin L2 L3 LT y < t + ε := by linarith
  obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt hlt
  obtain ⟨a, ha⟩ : ∃ a : ℤ, p.a = 2 * a := ⟨p.a / 2, by have := p.par.1; omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, p.b = 2 * b := ⟨p.b / 2, by have := p.par.2.1; omega⟩
  refine ⟨p.F, a, b, ?_, ?_⟩
  · have h1 : |(Xpl L2 L3 LT p y).1| ≤ rPlane L2 L3 LT p y :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg (Xpl L2 L3 LT p y).2.1, sq_nonneg (Xpl L2 L3 LT p y).2.2])
    rw [Xpl_fst, ha] at h1
    have : L2 * ((Phi p.F)⁻¹ y).y4 - L2 * ((2 * a : ℤ) : ℝ) = L2 * (((Phi p.F)⁻¹ y).y4 - 2 * a) := by
      push_cast; ring
    rw [this, abs_mul, abs_of_pos h2] at h1
    rw [le_div_iff₀ h2]; nlinarith
  · have h1 : |(Xpl L2 L3 LT p y).2.1| ≤ rPlane L2 L3 LT p y :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg (Xpl L2 L3 LT p y).1, sq_nonneg (Xpl L2 L3 LT p y).2.2])
    rw [Xpl_snd, hb] at h1
    have : L3 * ((Phi p.F)⁻¹ y).y5 - L3 * ((2 * b : ℤ) : ℝ) = L3 * (((Phi p.F)⁻¹ y).y5 - 2 * b) := by
      push_cast; ring
    rw [this, abs_mul, abs_of_pos h3] at h1
    rw [le_div_iff₀ h3]; nlinarith

/-- `vb_tube_meas'` with `t+ε`. -/
theorem vbx_tube_eps {L2 L3 LT : ℝ} (h2 : 0 < L2) (h3 : 0 < L3) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    volume {z : E6 | toE6.symm z ∈ volBoxG ∧ rmin L2 L3 LT (toE6.symm z) ≤ t} ≤
      ENNReal.ofReal (18432 * ((t + ε) / L2) * ((t + ε) / L3)) := by
  set s2 := (t + ε) / L2 with hs2
  set s3 := (t + ε) / L3 with hs3
  have hs2' : 0 ≤ s2 := by positivity
  have hs3' : 0 ≤ s3 := by positivity
  let T : Fin 6 → Fin 6 → ℝ → ℝ → Set E6 := fun i j δ1 δ2 =>
    {z : E6 | (∀ k, z k ∈ Icc 0 (vbxL k)) ∧
        z i ∈ {x : ℝ | ∃ a : ℤ, |x - (2 * a + δ1)| ≤ s2} ∧
        z j ∈ {x : ℝ | ∃ a : ℤ, |x - (2 * a + δ2)| ≤ s3}}
  have hsub : {z : E6 | toE6.symm z ∈ volBoxG ∧ rmin L2 L3 LT (toE6.symm z) ≤ t} ⊆
      ((T 3 4 0 0 ∪ T 1 2 1 1) ∪ T 1 4 0 1) ∪ T 3 2 1 0 := by
    rintro z ⟨hz, hr⟩
    obtain ⟨F, a, b, ha, hb⟩ := vbx_rmin_near h2 h3 (toE6.symm z) hε hr
    have hbox : ∀ k, z k ∈ Icc 0 (vbxL k) := by
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hz
      intro k; fin_cases k <;> simp [vbxL, toE6] <;> constructor <;> assumption
    have e1 : (toE6.symm z).y1 = z 0 := rfl
    have e2 : (toE6.symm z).y2 = z 1 := rfl
    have e3 : (toE6.symm z).y3 = z 2 := rfl
    have e4 : (toE6.symm z).y4 = z 3 := rfl
    have e5 : (toE6.symm z).y5 = z 4 := rfl
    cases F
    · left; left; left
      rw [Phi_inv_F0, e4] at ha
      rw [Phi_inv_F0, e5] at hb
      exact ⟨hbox, ⟨a, by simpa using ha⟩, ⟨b, by simpa using hb⟩⟩
    · left; left; right
      rw [Phi_inv_F3] at ha hb
      simp only [Phi3inv, e2, e3] at ha hb
      exact ⟨hbox, ⟨a, by convert ha using 2; ring⟩, ⟨b, by convert hb using 2; ring⟩⟩
    · left; right
      rw [Phi_inv_F1] at ha hb
      simp only [Phi1inv, e2, e5] at ha hb
      refine ⟨hbox, ⟨a, by convert ha using 2; ring⟩, ⟨-b, ?_⟩⟩
      rw [← abs_neg]; convert hb using 2; push_cast; ring
    · right
      rw [Phi_inv_F2] at ha hb
      simp only [Phi2inv, e3, e4] at ha hb
      exact ⟨hbox, ⟨a, by convert ha using 2; ring⟩, ⟨b, by convert hb using 2; ring⟩⟩
  have hfin : ∀ i j : Fin 6, i ≠ j → ∀ δ1 δ2 : ℝ, 0 ≤ δ1 → δ1 ≤ 1 → 0 ≤ δ2 → δ2 ≤ 1 →
      volume (T i j δ1 δ2) ≤ ENNReal.ofReal (8 * s2 * (8 * s3) * ∏ k, (if k = i ∨ k = j then 1 else vbxL k)) :=
    fun i j hij δ1 δ2 a b c d => vbx_pin_meas' i j hij δ1 δ2 s2 s3 a b c d hs2' hs3'
  have P0 : ∏ k : Fin 6, (if k = 3 ∨ k = 4 then (1 : ℝ) else vbxL k) = 32 := by
    simp [Fin.prod_univ_six, vbxL]; norm_num
  have P3 : ∏ k : Fin 6, (if k = 1 ∨ k = 2 then (1 : ℝ) else vbxL k) = 128 := by
    simp [Fin.prod_univ_six, vbxL]; norm_num
  have P1 : ∏ k : Fin 6, (if k = 1 ∨ k = 4 then (1 : ℝ) else vbxL k) = 64 := by
    simp [Fin.prod_univ_six, vbxL]; norm_num
  have P2 : ∏ k : Fin 6, (if k = 3 ∨ k = 2 then (1 : ℝ) else vbxL k) = 64 := by
    simp [Fin.prod_univ_six, vbxL]; norm_num
  have b0 := hfin 3 4 (by decide) 0 0 le_rfl zero_le_one le_rfl zero_le_one
  have b3 := hfin 1 2 (by decide) 1 1 zero_le_one le_rfl zero_le_one le_rfl
  have b1 := hfin 1 4 (by decide) 0 1 le_rfl zero_le_one zero_le_one le_rfl
  have b2 := hfin 3 2 (by decide) 1 0 zero_le_one le_rfl le_rfl zero_le_one
  rw [P0] at b0; rw [P3] at b3; rw [P1] at b1; rw [P2] at b2
  refine (measure_mono hsub).trans ?_
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add b0 b3)) b1)) b2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq; congr 1; ring

/-- The tube estimate for `volBoxG` (constant `18432`). -/
theorem vb_tube_meas' (L2 L3 LT t : ℝ) (h2 : 0 < L2) (h3 : 0 < L3) (hT : 0 < LT) (ht : 0 ≤ t) :
    volume {z : E6 | toE6.symm z ∈ volBoxG ∧ rmin L2 L3 LT (toE6.symm z) ≤ t} ≤
      ENNReal.ofReal (18432 * (t / L2) * (t / L3)) := by
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (18432 * ((t + ε) / L2) * ((t + ε) / L3)))
      (nhdsWithin 0 (Ioi 0)) (nhds (ENNReal.ofReal (18432 * (t / L2) * (t / L3)))) := by
    have hc : Continuous (fun ε : ℝ => 18432 * ((t + ε) / L2) * ((t + ε) / L3)) := by fun_prop
    have := (ENNReal.continuous_ofReal.comp hc).tendsto 0
    simp only [Function.comp, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact vbx_tube_eps (LT := LT) h2 h3 ht hε

/-- near the point `y₀ = (1,1,3/2,1,1/2,3/2)` -/
def vbxNear (y : H) : Prop :=
  |y.y1 - 1| < 1/8 ∧ |y.y2 - 1| < 1/8 ∧ |y.y3 - 3/2| < 1/8 ∧ |y.y4 - 1| < 1/8 ∧
    |y.y5 - 1/2| < 1/8 ∧ |y.y6 - 3/2| < 1/8

/-- An integer within `1/2` of an integer `c` equals `c`. -/
theorem vbx_int_eq (p c : ℤ) (h1 : (c : ℝ) - 1/2 < p) (h2 : (p : ℝ) < c + 1/2) : p = c := by
  have a1 : c - 1 < p := by exact_mod_cast (by linarith : (c : ℝ) - 1 < p)
  have a2 : p < c + 1 := by exact_mod_cast (by linarith : (p : ℝ) < c + 1)
  omega

/-- No integer lies strictly between `c` and `c+1`. -/
theorem vbx_int_none (p c : ℤ) (h1 : (c : ℝ) < p) (h2 : (p : ℝ) < c + 1) : False := by
  have a1 : c < p := by exact_mod_cast h1
  have a2 : p < c + 1 := by exact_mod_cast h2
  omega

/-- If `y` and `(L γ ∘ Q k) y` are both near `y₀`, then `L γ ∘ Q k = 1` (`γ ∈ Γ`). -/
theorem vbx_wander_key {γ : H} (hγ : γ ∈ Gamma) (k : Ix) (y : H) (hy : vbxNear y)
    (hy' : vbxNear ((L γ * Q k) y)) : L γ * Q k = 1 := by
  obtain ⟨u, v, m, n, p, r, rfl, hu, hv, hw⟩ := hγ
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hy
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hy'
  rw [abs_lt] at a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
  cases k
  · -- k = i0
    simp only [Q, sv, gA, gam, L_apply, Equiv.Perm.mul_apply, ofAut_apply, H.refl_apply, H.mul_y1, H.mul_y2,
      H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6, H.one_y1, H.one_y2, H.one_y3, H.one_y4, H.one_y5,
      H.one_y6] at b1 b2 b3 b4 b5 b6
    have hm : m = 0 := vbx_int_eq m 0 (by push_cast; linarith) (by push_cast; linarith)
    have hn : n = 0 := vbx_int_eq n 0 (by push_cast; linarith) (by push_cast; linarith)
    have hp : p = 0 := vbx_int_eq p 0 (by push_cast; linarith) (by push_cast; linarith)
    have hr : r = 0 := vbx_int_eq r 0 (by push_cast; linarith) (by push_cast; linarith)
    subst hm hn hp hr
    have hu0 : u = 0 := vbx_int_eq u 0 (by push_cast at b1 ⊢; linarith) (by push_cast at b1 ⊢; linarith)
    have hv0 : v = 0 := vbx_int_eq v 0 (by push_cast at b6 ⊢; linarith) (by push_cast at b6 ⊢; linarith)
    subst hu0 hv0
    ext y <;> simp [Q, sv, gA, gam]
  · -- k = i1
    simp only [Q, sv, gA, gam, sv1, L_apply, Equiv.Perm.mul_apply, ofAut_apply, H.g1_apply, H.mul_y1, H.mul_y2,
      H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6] at b1 b2 b3 b4 b5 b6
    have hp : p = -1 := vbx_int_eq p (-1) (by push_cast; linarith) (by push_cast; linarith)
    have hr : r = 0 := vbx_int_eq r 0 (by push_cast; linarith) (by push_cast; linarith)
    subst hp hr
    omega
  all_goals first
    | (exfalso
       simp only [Q, sv, gA, gam, sv1, sv2, sv3, L_apply, Equiv.Perm.mul_apply, ofAut_apply, H.gσ_apply, H.g2_apply,
         H.g3_apply, H.gσ1_apply, H.gσ2_apply, H.gσ3_apply, H.mul_y1, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5,
         H.mul_y6, H.one_y1, H.one_y2, H.one_y3, H.one_y4, H.one_y5, H.one_y6] at b3 b5
       first
         | exact vbx_int_none p 1 (by push_cast; linarith) (by push_cast; linarith)
         | exact vbx_int_none p 0 (by push_cast; linarith) (by push_cast; linarith)
         | exact vbx_int_none r 0 (by push_cast; linarith) (by push_cast; linarith))


/-- A coordinate near `c` stays at distance `≥ 1/4` from `2ℤ` if `c` is at distance `≥ 1/2`. -/
theorem vbx_far_coord (c w : ℝ) (hc : ∀ a : ℤ, 1/2 ≤ |c - 2 * a|) (hw : |w - c| < 1/8) (a : ℤ) :
    1/4 ≤ |w - 2 * a| := by
  have h1 := abs_sub_abs_le_abs_sub (c - 2 * a) (c - w)
  have h2 : (c - 2 * a) - (c - w) = w - 2 * a := by ring
  rw [h2, abs_sub_comm c w] at h1
  have := hc a
  linarith

/-- `c ∈ [1/2, 3/2]` is at distance `≥ 1/2` from `2ℤ`. -/
theorem vbx_hc (c : ℝ) (h1 : 1/2 ≤ c) (h2 : c ≤ 3/2) (a : ℤ) : 1/2 ≤ |c - 2 * a| := by
  rcases le_or_gt a 0 with ha | ha
  · have : (a : ℝ) ≤ 0 := by exact_mod_cast ha
    exact le_trans (by linarith) (le_abs_self _)
  · have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    exact le_trans (by linarith) (neg_le_abs (c - 2 * a))

/-- Near `y₀`, every plane is at transverse distance `≥ min(L₂,L₃)/4`. -/
theorem vbx_rPlane_far {L2 L3 LT : ℝ} (h2 : 0 < L2) (h3 : 0 < L3) (p : PlaneIdx) (y : H)
    (hy : vbxNear y) : min L2 L3 / 4 ≤ rPlane L2 L3 LT p y := by
  obtain ⟨a, ha⟩ : ∃ a : ℤ, p.a = 2 * a := ⟨p.a / 2, by have := p.par.1; omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, p.b = 2 * b := ⟨p.b / 2, by have := p.par.2.1; omega⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hy
  have hX1 : |(Xpl L2 L3 LT p y).1| ≤ rPlane L2 L3 LT p y :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (Xpl L2 L3 LT p y).2.1, sq_nonneg (Xpl L2 L3 LT p y).2.2])
  have hX2 : |(Xpl L2 L3 LT p y).2.1| ≤ rPlane L2 L3 LT p y :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (Xpl L2 L3 LT p y).1, sq_nonneg (Xpl L2 L3 LT p y).2.2])
  rw [Xpl_fst, ha] at hX1
  rw [Xpl_snd, hb] at hX2
  have e1 : L2 * ((Phi p.F)⁻¹ y).y4 - L2 * ((2 * a : ℤ) : ℝ) = L2 * (((Phi p.F)⁻¹ y).y4 - 2 * a) := by
    push_cast; ring
  have e2 : L3 * ((Phi p.F)⁻¹ y).y5 - L3 * ((2 * b : ℤ) : ℝ) = L3 * (((Phi p.F)⁻¹ y).y5 - 2 * b) := by
    push_cast; ring
  rw [e1, abs_mul, abs_of_pos h2] at hX1
  rw [e2, abs_mul, abs_of_pos h3] at hX2
  have m2 : min L2 L3 ≤ L2 := min_le_left _ _
  have m3 : min L2 L3 ≤ L3 := min_le_right _ _
  have m0 : 0 < min L2 L3 := lt_min h2 h3
  cases hF : p.F
  · have := vbx_far_coord 1 y.y4 (vbx_hc 1 (by norm_num) (by norm_num)) (by rw [abs_lt] at a4 ⊢; constructor <;> linarith) a
    rw [hF, Phi_inv_F0] at hX1
    nlinarith
  · have := vbx_far_coord (1/2) (y.y3 - 1) (vbx_hc (1/2) (by norm_num) (by norm_num))
      (by rw [abs_lt] at a3 ⊢; constructor <;> linarith) b
    rw [hF, Phi_inv_F3] at hX2
    simp only [Phi3inv] at hX2
    nlinarith
  · have := vbx_far_coord 1 y.y2 (vbx_hc 1 (by norm_num) (by norm_num)) (by rw [abs_lt] at a2 ⊢; constructor <;> linarith) a
    rw [hF, Phi_inv_F1] at hX1
    simp only [Phi1inv] at hX1
    nlinarith
  · have := vbx_far_coord (3/2) y.y3 (vbx_hc (3/2) (by norm_num) (by norm_num))
      (by rw [abs_lt] at a3 ⊢; constructor <;> linarith) b
    rw [hF, Phi_inv_F2] at hX2
    simp only [Phi2inv] at hX2
    nlinarith

/-- the centre `y₀ = (1,1,3/2,1,1/2,3/2)` of the wandering ball -/
noncomputable def vbxY0 : H := ⟨1, 1, 3/2, 1, 1/2, 3/2⟩

/-- Points of the ball of radius `1/8` around `y₀` are `vbxNear`. -/
theorem vbx_near_of_mem {z : E6} (h : z ∈ Metric.ball (toE6 vbxY0) (1/8)) :
    vbxNear (toE6.symm z) := by
  have key : ∀ i, |z i - (toE6 vbxY0) i| < 1/8 := by
    intro i
    have h1 := PiLp.norm_apply_le (z - toE6 vbxY0) i
    rw [Real.norm_eq_abs] at h1
    have h' : ‖z - toE6 vbxY0‖ < 1/8 := by rw [← dist_eq_norm]; exact h
    simp only [PiLp.sub_apply] at h1
    linarith
  have c0 : (toE6 vbxY0) 0 = 1 := rfl
  have c1 : (toE6 vbxY0) 1 = 1 := rfl
  have c2 : (toE6 vbxY0) 2 = 3/2 := rfl
  have c3 : (toE6 vbxY0) 3 = 1 := rfl
  have c4 : (toE6 vbxY0) 4 = 1/2 := rfl
  have c5 : (toE6 vbxY0) 5 = 3/2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := key 0; rw [c0] at this; exact this
  · have := key 1; rw [c1] at this; exact this
  · have := key 2; rw [c2] at this; exact this
  · have := key 3; rw [c3] at this; exact this
  · have := key 4; rw [c4] at this; exact this
  · have := key 5; rw [c5] at this; exact this


end Approx
end EinsteinSmallDiameter
