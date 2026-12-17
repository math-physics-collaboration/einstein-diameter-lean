import EinsteinSmallDiameter.Approx.AtlasModelsTransHi
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiShift
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiBounds
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiGroup
import EinsteinSmallDiameter.Approx.AtlasCptAux1
import EinsteinSmallDiameter.Approx.ShellReduceAux7
import EinsteinSmallDiameter.Approx.VolumeBulk

/-!
# K3 `trh_realize_gen'`: helper lemmas and the proof of (B4′) for a general model
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

namespace K3Aux

theorem abs_coord_le (z : E7) (i : Fin 7) : |E7.coord i z| ≤ ‖z‖ := by
  have h := E7.norm_sq_eq z
  have h1 : E7.coord i z * E7.coord i z ≤ ∑ j, E7.coord j z * E7.coord j z :=
    Finset.single_le_sum (f := fun j => E7.coord j z * E7.coord j z) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  by_contra hc
  push_neg at hc
  nlinarith [abs_nonneg (E7.coord i z), norm_nonneg z, sq_abs (E7.coord i z)]

/-- A vector with only the coordinates `1` and `6` non-zero. -/
theorem norm_le_16 (z : E7) (h : ∀ i : Fin 7, i ≠ 1 → i ≠ 6 → E7.coord i z = 0) :
    ‖z‖ ≤ |E7.coord 1 z| + |E7.coord 6 z| := by
  have h1 := E7.norm_sq_eq z
  have e : ∑ i, E7.coord i z * E7.coord i z = E7.coord 1 z * E7.coord 1 z + E7.coord 6 z * E7.coord 6 z := by
    rw [Fin.sum_univ_seven]
    rw [h 0 (by decide) (by decide), h 2 (by decide) (by decide), h 3 (by decide) (by decide),
      h 4 (by decide) (by decide), h 5 (by decide) (by decide)]
    ring
  by_contra hc
  push_neg at hc
  nlinarith [abs_nonneg (E7.coord 1 z), abs_nonneg (E7.coord 6 z), norm_nonneg z, sq_abs (E7.coord 1 z),
    sq_abs (E7.coord 6 z), mul_nonneg (abs_nonneg (E7.coord 1 z)) (abs_nonneg (E7.coord 6 z))]

/-- A vector with only the circle coordinate non-zero. -/
theorem norm_le_0 (z : E7) (h : ∀ i : Fin 7, i ≠ 0 → E7.coord i z = 0) : ‖z‖ ≤ |E7.coord 0 z| := by
  have h1 := E7.norm_sq_eq z
  have e : ∑ i, E7.coord i z * E7.coord i z = E7.coord 0 z * E7.coord 0 z := by
    rw [Fin.sum_univ_seven]
    rw [h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide)]
    ring
  by_contra hc
  push_neg at hc
  nlinarith [abs_nonneg (E7.coord 0 z), norm_nonneg z, sq_abs (E7.coord 0 z)]

theorem norm_e0 : ‖E7.e 0‖ = 1 := by
  have h2 : ‖E7.e 0‖ ^ 2 = 1 := by rw [E7.norm_sq_eq]; simp [Fin.sum_univ_seven]
  nlinarith [norm_nonneg (E7.e 0)]

end K3Aux

set_option maxHeartbeats 1600000 in
/-- **K3 (B4′ for a general model)**, proved from `mdl_transition_shift` with the circle offset `κ = b⁰`. -/
theorem trh_realize_gen' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ (m : FlatModel) (R : ℝ),
        TrhModel (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) m R →
        2 ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cd * hiErr Sf k ≤ ε →
        ∀ v ∈ m.Adm R, ∀ g ∈ m.allowed, g.toFun v ∈ m.Adm R → ‖g.toFun v - v‖ ≤ R →
          ∃ τ : E7 → E7, (∀ p' ∈ ball v (m.rad v / 2), hiPsi hI Sf k p₀ m R (g.toFun v) (τ p') = hiPsi hI Sf k p₀ m R v p') ∧
            holderENormOn 2 0 (ball v (m.rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε ∧
            ContDiffOn ℝ 2 τ (ball v (m.rad v / 2)) := by
  obtain ⟨N₁, Ct, hCt, hmain⟩ := mdl_transition_shift hI hF
  obtain ⟨N₁', htail⟩ := trh_tail hI (16 * (Ct + 60))
  refine ⟨max N₁ N₁', 5 * (Ct + 60), ?_⟩
  intro Sf hN k p₀ hreg m R hm hR2 hRX ε hε v hv g hg hgv hgR
  have hN1 : N₁ ≤ Sf.N₀ := (le_max_left _ _).trans hN
  obtain ⟨hsc, ht1, ht2, ht3, ht4, ht5⟩ := htail Sf ((le_max_right _ _).trans hN) k p₀ hreg R hR2 hRX
  set P := (Is (k + Sf.N₀)).P with hP
  set s := hiS hI Sf k p₀ with hsdef
  set E := hiErr Sf k with hEdef
  set y₀ := bulkProj (Is (k + Sf.N₀)).D p₀ with hy₀
  have hs : 0 < s := hsc.pos
  have hR0 : (0 : ℝ) < R := by linarith
  have hE0 : 0 < E := lt_of_lt_of_le (div_pos P.LT_pos hs) ht3
  have hCt60 : 0 < Ct + 60 := by linarith
  set q : ℝ := 1 / (2 * R) with hqdef
  have hq : 0 < q := by positivity
  have hKEq : (Ct + 60) * E ≤ q / 128 := by
    have h1 : 16 * (Ct + 60) * E ≤ 1 / (16 * R) := ht5
    have e : q / 128 = 1 / (16 * R) / 16 := by rw [hqdef]; field_simp; ring
    rw [e]; linarith
  have hqle : q ≤ 1 / 4 := by
    rw [hqdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hE60 : 60 * E ≤ q / 128 := by nlinarith
  have hE1 : E ≤ 1 / 100 := by nlinarith
  have hmt : 0 ≤ Scales.mt P := abx_mt_nonneg P
  have hM : Scales.mt P * s * (2 * R + 4) ^ 2 ≤ E := ht2
  have hv0 : ‖v‖ ≤ R := hv.1
  have hw0 : ‖g.toFun v‖ ≤ R := hgv.1
  -- radius
  have hiso : Isometry g.toFun := Isometry.of_dist_eq fun p q => by
    simp [AllowedMap.toFun, dist_add_right]
  have hrad : m.rad (g.toFun v) = m.rad v := by
    unfold FlatModel.rad
    have h1 := Metric.infDist_image hiso (x := v) (t := m.L)
    have h2 : g.toFun '' m.L = m.L := m.allowed_L g hg
    rw [h2] at h1
    rw [h1]
  have hrq : q ≤ m.rad v := by
    unfold FlatModel.rad
    apply le_min
    · exact hqle.trans (by norm_num)
    · have := hv.2
      have e : q = (1 / R) / 2 := by rw [hqdef]; field_simp
      rw [e]; linarith
  obtain ⟨hrp, hr1⟩ := trh_rad_pos hR0 hv
  obtain ⟨h, σ, hh, hA, hb, h1', h6'⟩ := trh_realize_exists P y₀ hs g (hm.allowed_sub hg)
  set δ₀ : E7 := trhDelta P s h (toE6 y₀) with hδ₀
  set w : E7 := g.toFun v with hwdef
  set κ : ℝ := E7.coord 0 g.b with hκ
  have hgx : ∀ x, g.toFun x = signIso σ x + g.b := fun x => by simp [AllowedMap.toFun, hA]
  have hbn : ‖g.b‖ ≤ 2 * R := by
    have : g.b = w - signIso σ v := by rw [hwdef, hgx]; abel
    rw [this]
    calc _ ≤ ‖w‖ + ‖signIso σ v‖ := norm_sub_le _ _
      _ ≤ R + R := by rw [LinearIsometryEquiv.norm_map]; linarith
      _ = 2 * R := by ring
  have hκle : |κ| ≤ ‖g.b‖ := K3Aux.abs_coord_le _ _
  have hu : ‖δ₀ + κ • E7.e 0 - g.b‖ ≤ 4 * E := by
    have hz := K3Aux.norm_le_16 (δ₀ + κ • E7.e 0 - g.b) (by
      intro i hi1 hi6
      fin_cases i
      · simp [hδ₀, trh_delta_coord0, hκ]
      · exact absurd rfl hi1
      · have := hb 0
        simp [bIdx] at this
        simp [this]
      · have := hb 1
        simp [bIdx] at this
        simp [this]
      · have := hb 2
        simp [bIdx] at this
        simp [this]
      · have := hb 3
        simp [bIdx] at this
        simp [this]
      · exact absurd rfl hi6)
    have e1 : |E7.coord 1 (δ₀ + κ • E7.e 0 - g.b)| ≤ 2 * P.LT / s := by
      simpa using h1'
    have e6 : |E7.coord 6 (δ₀ + κ • E7.e 0 - g.b)| ≤ 2 * P.LT / s := by
      simpa using h6'
    have e : 4 * P.LT / s = 2 * (2 * P.LT / s) := by ring
    have : P.LT / s * 4 ≤ 4 * E := by linarith
    calc _ ≤ _ := hz
      _ ≤ 2 * P.LT / s + 2 * P.LT / s := add_le_add e1 e6
      _ = P.LT / s * 4 := by ring
      _ ≤ 4 * E := this
  have hδn : ‖δ₀‖ ≤ 4 * R + 1 := by
    have e : δ₀ = (δ₀ + κ • E7.e 0 - g.b) - κ • E7.e 0 + g.b := by abel
    have h1 : ‖κ • E7.e 0‖ ≤ ‖g.b‖ := by
      rw [norm_smul, K3Aux.norm_e0, Real.norm_eq_abs, mul_one]; exact hκle
    calc ‖δ₀‖ = ‖(δ₀ + κ • E7.e 0 - g.b) - κ • E7.e 0 + g.b‖ := by rw [← e]
      _ ≤ ‖(δ₀ + κ • E7.e 0 - g.b) - κ • E7.e 0‖ + ‖g.b‖ := norm_add_le _ _
      _ ≤ (‖δ₀ + κ • E7.e 0 - g.b‖ + ‖κ • E7.e 0‖) + ‖g.b‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ 4 * E + ‖g.b‖ + ‖g.b‖ := by linarith
      _ ≤ 4 * R + 1 := by linarith
  have hdev : ∀ x, ‖x‖ ≤ R + 1 → ‖trhAff P s σ δ₀ v w x - (signIso σ x + δ₀)‖ ≤ 12 * E := by
    intro x hx
    refine (trh_aff_dev P s σ δ₀ v w x).trans ?_
    rw [abs_of_pos hs]
    have p1 : ‖v‖ * ‖x‖ ≤ R * (R + 1) := mul_le_mul hv0 hx (norm_nonneg _) hR0.le
    have p2 : ‖δ₀‖ * ‖x‖ ≤ (4 * R + 1) * (R + 1) := mul_le_mul hδn hx (norm_nonneg _) (by linarith)
    have p3 : ‖w‖ * ‖δ₀‖ ≤ R * (4 * R + 1) := mul_le_mul hw0 hδn (norm_nonneg _) hR0.le
    have p4 : ‖w‖ * ‖x‖ ≤ R * (R + 1) := mul_le_mul hw0 hx (norm_nonneg _) hR0.le
    have hin : ‖v‖ * ‖x‖ + ‖δ₀‖ * ‖x‖ + ‖w‖ * ‖δ₀‖ + ‖w‖ * ‖x‖ ≤ 3 * (2 * R + 4) ^ 2 := by
      nlinarith
    have h0 : 0 ≤ 4 * Scales.mt P * s := by positivity
    calc 4 * Scales.mt P * s * (‖v‖ * ‖x‖ + ‖δ₀‖ * ‖x‖ + ‖w‖ * ‖δ₀‖ + ‖w‖ * ‖x‖)
        ≤ 4 * Scales.mt P * s * (3 * (2 * R + 4) ^ 2) := mul_le_mul_of_nonneg_left hin h0
      _ = 12 * (Scales.mt P * s * (2 * R + 4) ^ 2) := by ring
      _ ≤ 12 * E := by linarith
  have hsum : 4 * Scales.mt P * |s| * (‖v‖ + ‖δ₀‖ + ‖w‖) ≤ 4 * E := by
    rw [abs_of_pos hs]
    have h0 : 0 ≤ 4 * Scales.mt P * s := by positivity
    calc _ ≤ 4 * Scales.mt P * s * ((2 * R + 4) ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) h0
      _ = 4 * (Scales.mt P * s * (2 * R + 4) ^ 2) := by ring
      _ ≤ 4 * E := by linarith
  have hT : ‖trhAffL P s σ δ₀ v w‖ ≤ 2 := by
    refine (trh_affL_norm P s σ δ₀ v w).trans ?_
    linarith
  set U : Set E7 := ball v (m.rad v / 2) with hU
  have hid_vec : ∀ x, trhAff P s σ δ₀ v w x + κ • E7.e 0 - w =
      (trhAff P s σ δ₀ v w x - (signIso σ x + δ₀)) + signIso σ (x - v) + (δ₀ + κ • E7.e 0 - g.b) := by
    intro x
    rw [hwdef, hgx, map_sub]
    abel
  have hxv : ∀ x ∈ U, ‖x - v‖ < m.rad v / 2 := fun x hx => by
    rw [← dist_eq_norm]; exact hx
  have hxR : ∀ x ∈ U, ‖x‖ ≤ R + 1 := by
    intro x hx
    have := hxv x hx
    calc ‖x‖ = ‖(x - v) + v‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ R + 1 := by linarith
  have hUw : ∀ x ∈ U, trhAff P s σ δ₀ v w x + κ • E7.e 0 ∈ ball w (m.rad w) := by
    intro x hx
    rw [mem_ball, dist_eq_norm, hid_vec x, hrad]
    have h1 := hdev x (hxR x hx)
    have h2 := hxv x hx
    calc _ ≤ ‖trhAff P s σ δ₀ v w x - (signIso σ x + δ₀)‖ + ‖signIso σ (x - v)‖ +
          ‖δ₀ + κ • E7.e 0 - g.b‖ := norm_add₃_le
      _ < m.rad v := by rw [LinearIsometryEquiv.norm_map]; linarith
  obtain ⟨τ, hC2, hid, hcoord, hx0, hjet⟩ := hmain Sf hN1 k p₀ hreg m R hm hR2 hRX v hv w hgv h σ hh hT κ U
    isOpen_ball (convex_ball _ _) (ball_subset_ball (by linarith)) hUw v (mem_ball_self (by linarith))
    (E7.coord 0 w)
  -- the jets of `F = τ − g`
  set A : E7 →L[ℝ] E7 := (signIso σ).toContinuousLinearEquiv.toContinuousLinearMap with hAdef
  set G : E7 → E7 := fun x => τ x - (trhAff P s σ δ₀ v w x + κ • E7.e 0) with hG
  set F : E7 → E7 := fun x => τ x - g.toFun x with hFdef
  set Hh : E7 → E7 := fun x => (trhAff P s σ δ₀ v w x + κ • E7.e 0) - g.toFun x with hHh
  have hFGH : F = G + Hh := by
    funext x; simp only [hFdef, hG, hHh, Pi.add_apply]; abel
  have hgfun : g.toFun = fun x => A x + g.b := funext fun x => by rw [hgx]; rfl
  have hgd : ∀ x, HasFDerivAt g.toFun A x := fun x => by
    rw [hgfun]; exact A.hasFDerivAt.add_const _
  have hHd : ∀ x, HasFDerivAt Hh (trhAffL P s σ δ₀ v w - A) x := fun x =>
    ((trh_aff_hasFDerivAt P s σ δ₀ v w x).add_const _).sub (hgd x)
  have hHc : ContDiff ℝ 2 Hh := by
    have h1 : ContDiff ℝ 2 g.toFun := by rw [hgfun]; exact A.contDiff.add contDiff_const
    exact ((trh_aff_contDiff P s σ δ₀ v w (n := 2)).add contDiff_const).sub h1
  have hHfd : fderiv ℝ Hh = fun _ => trhAffL P s σ δ₀ v w - A := funext fun x => (hHd x).fderiv
  have hH1 : ∀ x, ‖iteratedFDeriv ℝ 1 Hh x‖ ≤ 4 * E := by
    intro x
    rw [norm_iteratedFDeriv_one, (hHd x).fderiv]
    exact (trh_affL_dev P s σ δ₀ v w).trans hsum
  have hH2 : ∀ x, ‖iteratedFDeriv ℝ 2 Hh x‖ = 0 := by
    intro x
    have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := Hh) (x := x) (n := 1)
    rw [hHfd, iteratedFDeriv_const_of_ne one_ne_zero] at this
    simpa using this.symm
  have hGc : ∀ x ∈ U, ContDiffAt ℝ 2 G x := fun x hx =>
    (hC2.contDiffAt (isOpen_ball.mem_nhds hx)).sub
      ((trh_aff_contDiff P s σ δ₀ v w (n := 2)).add contDiff_const).contDiffAt
  have hFj : ∀ x ∈ U, ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i F x‖ ≤ (Ct + 4) * E := by
    intro x hx i hi1 hi2
    have hGi : ContDiffAt ℝ i G x := (hGc x hx).of_le (by exact_mod_cast hi2)
    have hHi : ContDiffAt ℝ i Hh x := (hHc.of_le (by exact_mod_cast hi2)).contDiffAt
    rw [hFGH, iteratedFDeriv_add_apply hGi hHi]
    have hj := hjet x hx i hi1 hi2
    refine (norm_add_le _ _).trans ?_
    interval_cases i
    · have := hH1 x
      have hj' : ‖iteratedFDeriv ℝ 1 G x‖ ≤ Ct * E := hj
      linarith
    · have := hH2 x
      have hj' : ‖iteratedFDeriv ℝ 2 G x‖ ≤ Ct * E := hj
      nlinarith
  -- order 0
  have hvU : v ∈ U := mem_ball_self (by linarith)
  have hFv : ‖F v‖ ≤ 20 * E := by
    have hGv : ‖G v‖ ≤ Real.pi * E := by
      refine (K3Aux.norm_le_0 _ ?_).trans ?_
      · intro i hi
        have h2 : E7.coord i (τ v) = E7.coord i (trhAff P s σ δ₀ v w v) := hcoord v i hi
        show E7.coord i (τ v - (trhAff P s σ δ₀ v w v + κ • E7.e 0)) = 0
        rw [map_sub, E7.coord_add, E7.coord_smul, E7.coord_e, if_neg hi, mul_zero, add_zero, h2, sub_self]
      · have hc : E7.coord 0 (G v) = E7.coord 0 (τ v) - E7.coord 0 w := by
          simp only [hG, map_sub, E7.coord_add, E7.coord_smul, E7.coord_e, trh_aff_coord0, hwdef, hgx,
            GroupAux.coord_signIso, hδ₀, trh_delta_coord0]
          simp [hκ]
        rw [hc]
        refine hx0.trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left ht4 Real.pi_pos.le
    have hHv : ‖Hh v‖ ≤ 16 * E := by
      have e : Hh v = trhAff P s σ δ₀ v w v + κ • E7.e 0 - w := rfl
      rw [e, hid_vec v, sub_self, map_zero, add_zero]
      have := hdev v (by linarith)
      exact (norm_add_le _ _).trans (by linarith)
    have e : F v = G v + Hh v := by rw [hFGH]; rfl
    rw [e]
    have := Real.pi_le_four
    refine (norm_add_le _ _).trans ?_
    nlinarith
  have hFd : ∀ y ∈ U, DifferentiableAt ℝ F y := by
    intro y hy
    rw [hFGH]
    exact ((hGc y hy).differentiableAt (by norm_num)).add (hHc.differentiable (by norm_num) y)
  have hFb : ∀ y ∈ U, ‖fderiv ℝ F y‖ ≤ (Ct + 4) * E := by
    intro y hy
    rw [← norm_iteratedFDeriv_one]
    exact hFj y hy 1 le_rfl (by norm_num)
  have hF0 : ∀ x ∈ U, ‖F x‖ ≤ (Ct + 60) * E := by
    intro x hx
    have hmv := (convex_ball v (m.rad v / 2)).norm_image_sub_le_of_norm_fderiv_le hFd hFb hvU hx
    have hxv' := hxv x hx
    have h1 : ‖x - v‖ ≤ 1 / 2 := by linarith
    have : ‖F x - F v‖ ≤ (Ct + 4) * E * (1 / 2) :=
      hmv.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have h2 : ‖F x‖ ≤ ‖F v‖ + ‖F x - F v‖ := by
      calc ‖F x‖ = ‖F v + (F x - F v)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    nlinarith
  -- τ stays in the chart ball of `w`
  have hτb : ∀ p' ∈ U, ‖τ p' - w‖ ≤ m.rad w := by
    intro p' hp'
    have e : τ p' - w = F p' + signIso σ (p' - v) := by
      simp only [hFdef]; rw [hwdef, hgx, hgx, map_sub]; abel
    rw [e, hrad]
    have := hxv p' hp'
    calc _ ≤ ‖F p'‖ + ‖signIso σ (p' - v)‖ := norm_add_le _ _
      _ ≤ m.rad v := by rw [LinearIsometryEquiv.norm_map]; linarith [hF0 p' hp']
  refine ⟨τ, ?_, ?_, hC2⟩
  · intro p' hp'
    unfold hiPsi mdlPsi
    rw [if_pos hgv, if_pos hv, acpt_sqBall_eq (by rw [hrad]; exact hrp) (hτb p' hp'),
      acpt_sqBall_eq hrp (by have := hxv p' hp'; linarith), hid p' hp', bulkMap_invariant]
  · refine (ShellReduceAux7.holder_of_jets (j := 2) (B := (Ct + 60) * E) (by positivity) ?_).trans ?_
    · intro i hi x hx
      interval_cases i
      · rw [norm_iteratedFDeriv_zero]; exact hF0 x hx
      · exact (hFj x hx 1 le_rfl (by norm_num)).trans (by nlinarith)
      · exact (hFj x hx 2 (by norm_num) le_rfl).trans (by nlinarith)
    · apply ENNReal.ofReal_le_ofReal
      push_cast
      nlinarith

end Approx
end EinsteinSmallDiameter
