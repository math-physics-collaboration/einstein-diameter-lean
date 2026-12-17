import EinsteinSmallDiameter.Approx.GlocBound3
import EinsteinSmallDiameter.Approx.CurvatureMonopoleAux8

/-!
# Uniform frame bound of `G_loc`, part 4: `|dA| ≤ C m̃ ν(u) ν(v)` on the punctured tube

`dA_eq_Gloc`: for the constructed data, `dA(u,v) = G_loc(Du, Dv) − ω-part(Du, Dv)` on `0 < ‖X‖ < r₁`
(`gauge8_dA`, `curvAt_eq_GlocP`, `npd6_monoVal`: the singular terms cancel exactly).
`dA_frame_bound`: `|dA(u,v)| ≤ C m̃ ν(u)ν(v)` from `gloc_frame_comps` and `chart_frame_coeff` (frame expansion).
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CM Assembly.Potentials
open Construction.PrequantumCert

/-- The base plane of the family `Fm`. -/
def basePlane (Fm : Fam) : PlaneIdx := ⟨Fm, 0, 0, 0, by simp [Fam.par]⟩

theorem nu2P_chart (P : Params) (Fm : Fam) (p : Construction.E3 × Construction.E3) :
    nu2P P (basePlane Fm) (npd6C P Fm p) = ‖p.2‖ ^ 2 := by
  have h1 := rPlane_eqP P (basePlane Fm) (npd6C P Fm p)
  have e : toE6.symm (npd6C P Fm p) = chartF P Fm p.1 p.2 := by simp [npd6C]
  rw [e] at h1
  have h2 : rPlane P.L2 P.L3 P.LT (basePlane Fm) (chartF P Fm p.1 p.2) = ‖p.2‖ := npd_rPlane_chartF P Fm p.1 p.2
  rw [h2] at h1
  have := nu2P_nonneg P (basePlane Fm) (npd6C P Fm p)
  rw [h1, Real.sq_sqrt this]

/-- Frame expansion bound for a 2-form with frame components `≤ B`. -/
theorem alt2_frame_bound (P : Params) (y : H) (G : E6 [⋀^Fin 2]→L[ℝ] ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hG : ∀ a b : Fin 6, |G ![frameVec P y a, frameVec P y b]| ≤ B) (s t : E6) (S T : ℝ)
    (hs : ∀ a, |eLin P y a s| ≤ S) (ht : ∀ a, |eLin P y a t| ≤ T) :
    |G ![s, t]| ≤ 36 * (S * T * B) := by
  have hS : 0 ≤ S := (abs_nonneg _).trans (hs 0)
  have hT : 0 ≤ T := (abs_nonneg _).trans (ht 0)
  have e1 := bt_frame_expand P y s
  have e2 := bt_frame_expand P y t
  have h := bt_alt2_bilin G (frameVec P y) (fun a => eLin P y a s) (fun b => eLin P y b t)
  rw [← e1, ← e2] at h
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hrow : ∀ a ∈ (Finset.univ : Finset (Fin 6)),
      |∑ b : Fin 6, eLin P y a s * eLin P y b t * G ![frameVec P y a, frameVec P y b]| ≤ 6 * (S * T * B) := by
    intro a _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ b ∈ (Finset.univ : Finset (Fin 6)),
        |eLin P y a s * eLin P y b t * G ![frameVec P y a, frameVec P y b]| ≤ S * T * B := by
      intro b _
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hs a) (ht b) (abs_nonneg _) hS) (hG a b) (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
    simp
  refine (Finset.sum_le_card_nsmul _ _ _ hrow).trans ?_
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

theorem eLin_eq_proj (P : Params) (y : H) (k : Fin 6) (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) (a : E6) :
    eLin P y k a = (![P.LT, P.L2, P.L3, P.L2, P.L3, P.LT] k) * EuclideanSpace.proj k a := by
  rcases hk with rfl | rfl | rfl | rfl <;> simp [eLin, etaLin, dy]

/-- `dA = G_loc(Du, Dv) − ω-part`, exactly, on the punctured tube. -/
theorem dA_eq_Gloc (I : ConstructionInput) (hF : HasPaperCurvature I) (h23 : I.P.L2 = I.P.L3) (Fm : Fam)
    (p : Construction.E3 × Construction.E3) (h0 : 0 < ‖p.2‖) (h1 : ‖p.2‖ < I.P.r1) :
    ∃ a' b' : ℝ, |a'| ≤ 1 / 8 ∧ |b'| ≤ 1 / 8 ∧ ∀ u v : Construction.E3 × Construction.E3,
      fderiv ℝ (I.N.A Fm) p u v - fderiv ℝ (I.N.A Fm) p v u =
        GlocP I.P (basePlane Fm) (npd6C I.P Fm p) ![fderiv ℝ (npd6C I.P Fm) p u, fderiv ℝ (npd6C I.P Fm) p v] -
        2 * ((2 * Real.pi * I.P.gs * a') * (EuclideanSpace.proj (1 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p u) *
              EuclideanSpace.proj (3 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p v) -
            EuclideanSpace.proj (3 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p u) *
              EuclideanSpace.proj (1 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p v)) +
          (2 * Real.pi * I.P.gs * b') * (EuclideanSpace.proj (2 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p u) *
              EuclideanSpace.proj (4 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p v) -
            EuclideanSpace.proj (4 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p u) *
              EuclideanSpace.proj (2 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p v))) := by
  have hF' := hF
  obtain ⟨⟨a', b', ω24, ω35, h24, h35, ha, hb, hFeq⟩, -⟩ := hF
  refine ⟨a', b', ha, hb, fun u v => ?_⟩
  have hdA := Gauge8.gauge8_dA hF' Fm p h0 h1 u v
  rw [hdA]
  have hy := npd6_chartF_mem_Hcirc I.P Fm p.1 p.2 h0 h1
  have hy' : chartF I.P Fm p.1 p.2 ∈ (HcircOpens : Set H) := hy
  have hT := I.P.LT_pos
  have hnu : nu2P I.P (basePlane Fm) (npd6C I.P Fm p) < (3 * I.P.LT / 8) ^ 2 := by
    rw [nu2P_chart]
    have := I.P.r1_le
    nlinarith [norm_nonneg p.2]
  have e : toE6.symm (npd6C I.P Fm p) = chartF I.P Fm p.1 p.2 := by simp [npd6C]
  have hcur := curvAt_eq_GlocP I.P h23 (basePlane Fm) (npd6C I.P Fm p) (by rw [e]; exact hy) hnu
    (fderiv ℝ (npd6C I.P Fm) p u) (fderiv ℝ (npd6C I.P Fm) p v)
  rw [e] at hcur
  have hmono := npd6_monoVal I.P Fm p u v
  have hX : XplP I.P (basePlane Fm) = XplF I.P Fm := rfl
  rw [hX, hmono] at hcur
  obtain ⟨Fv, hFv'⟩ : ∃ g : E6 [⋀^Fin 2]→L[ℝ] ℝ, g = I.F.val ⟨chartF I.P Fm p.1 p.2, hy'⟩ := ⟨_, rfl⟩
  obtain ⟨A24, hA24⟩ : ∃ g : E6 [⋀^Fin 2]→L[ℝ] ℝ, g = ω24.val ⟨chartF I.P Fm p.1 p.2, hy'⟩ := ⟨_, rfl⟩
  obtain ⟨A35, hA35⟩ : ∃ g : E6 [⋀^Fin 2]→L[ℝ] ℝ, g = ω35.val ⟨chartF I.P Fm p.1 p.2, hy'⟩ := ⟨_, rfl⟩
  have hFv : Fv = curvAt I.P (chartF I.P Fm p.1 p.2) -
      (2 : ℝ) • ((2 * Real.pi * I.P.gs * a') • A24 + (2 * Real.pi * I.P.gs * b') • A35) := by
    rw [hFv', hA24, hA35, hFeq]
    simp only [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_add, Pi.sub_apply, Pi.smul_apply,
      Pi.add_apply, curvF_val' I.P h23]
    rfl
  have hfa : formAt I.F (chartF I.P Fm p.1 p.2) (fderiv ℝ (npd6C I.P Fm) p u) (fderiv ℝ (npd6C I.P Fm) p v) =
      curvAt I.P (chartF I.P Fm p.1 p.2) ![fderiv ℝ (npd6C I.P Fm) p u, fderiv ℝ (npd6C I.P Fm) p v] -
      2 * ((2 * Real.pi * I.P.gs * a') * (EuclideanSpace.proj (1 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p u) *
              EuclideanSpace.proj (3 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p v) -
            EuclideanSpace.proj (3 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p u) *
              EuclideanSpace.proj (1 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p v)) +
          (2 * Real.pi * I.P.gs * b') * (EuclideanSpace.proj (2 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p u) *
              EuclideanSpace.proj (4 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p v) -
            EuclideanSpace.proj (4 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p u) *
              EuclideanSpace.proj (2 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p v))) := by
    have hf0 : formAt I.F (chartF I.P Fm p.1 p.2) (fderiv ℝ (npd6C I.P Fm) p u) (fderiv ℝ (npd6C I.P Fm) p v) =
        I.F.val ⟨chartF I.P Fm p.1 p.2, hy'⟩ ![fderiv ℝ (npd6C I.P Fm) p u, fderiv ℝ (npd6C I.P Fm) p v] := by
      unfold formAt
      exact dif_pos hy
    have hf1 : I.F.val ⟨chartF I.P Fm p.1 p.2, hy'⟩ ![fderiv ℝ (npd6C I.P Fm) p u, fderiv ℝ (npd6C I.P Fm) p v] =
        Fv ![fderiv ℝ (npd6C I.P Fm) p u, fderiv ℝ (npd6C I.P Fm) p v] := by
      rw [hFv']; rfl
    rw [hf0, hf1, hFv]
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.add_apply, smul_eq_mul]
    have hh24 : A24 ![fderiv ℝ (npd6C I.P Fm) p u, fderiv ℝ (npd6C I.P Fm) p v] =
        EuclideanSpace.proj (1 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p u) * EuclideanSpace.proj (3 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p v) -
          EuclideanSpace.proj (3 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p u) * EuclideanSpace.proj (1 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p v) := by
      rw [hA24]; exact h24 _ _
    have hh35 : A35 ![fderiv ℝ (npd6C I.P Fm) p u, fderiv ℝ (npd6C I.P Fm) p v] =
        EuclideanSpace.proj (2 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p u) * EuclideanSpace.proj (4 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p v) -
          EuclideanSpace.proj (4 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p u) * EuclideanSpace.proj (2 : Fin 6) (fderiv ℝ (npd6C I.P Fm) p v) := by
      rw [hA35]; exact h35 _ _
    rw [hh24, hh35]
  have hΩ : Construction.PrequantumCert.solidAngleT p u v =
      dotProduct (fun i => p.2 i) (crossProduct (fun i => u.2 i) (fun i => v.2 i)) / ‖p.2‖ ^ 3 := rfl
  have hch : Construction.PrequantumCert.chartE6 I.P Fm = npd6C I.P Fm := rfl
  rw [hch, hfa, hcur, hΩ]
  ring

theorem proj_bound (P : Params) (h23 : P.L2 = P.L3) (y : H) (k : Fin 6) (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4)
    (s : E6) (S : ℝ) (hs : |eLin P y k s| ≤ S) : |EuclideanSpace.proj k s| ≤ S / P.L2 := by
  have hL2 := P.L2_pos
  have h := eLin_eq_proj P y k hk s
  have hL : (![P.LT, P.L2, P.L3, P.L2, P.L3, P.LT] k) = P.L2 := by
    rcases hk with rfl | rfl | rfl | rfl <;> simp [h23]
  rw [hL] at h
  rw [le_div_iff₀ hL2]
  have : |eLin P y k s| = |P.L2 * EuclideanSpace.proj k s| := by rw [h]
  rw [abs_mul, abs_of_pos hL2] at this
  nlinarith

theorem omega_part_bound (P : Params) (h23 : P.L2 = P.L3) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi)
    (y : H) (a' b' : ℝ) (ha : |a'| ≤ 1 / 8) (hb : |b'| ≤ 1 / 8) (s t : E6) (S T : ℝ)
    (hs : ∀ a, |eLin P y a s| ≤ S) (ht : ∀ a, |eLin P y a t| ≤ T) :
    |2 * ((2 * Real.pi * P.gs * a') * (EuclideanSpace.proj (1 : Fin 6) s * EuclideanSpace.proj (3 : Fin 6) t -
        EuclideanSpace.proj (3 : Fin 6) s * EuclideanSpace.proj (1 : Fin 6) t) +
      (2 * Real.pi * P.gs * b') * (EuclideanSpace.proj (2 : Fin 6) s * EuclideanSpace.proj (4 : Fin 6) t -
        EuclideanSpace.proj (4 : Fin 6) s * EuclideanSpace.proj (2 : Fin 6) t))| ≤ 13 * Scales.mt P * (S * T) := by
  have hL2 := P.L2_pos
  have hLT := P.LT_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hS : 0 ≤ S := (abs_nonneg _).trans (hs 0)
  have hT : 0 ≤ T := (abs_nonneg _).trans (ht 0)
  have hε1 := eps_le_one P h23 hgs
  have hε0 : 0 < Scales.ε P := div_pos P.gs_pos hLT
  have hq : P.gs / P.L2 ^ 2 = 2 * Scales.mt P * Scales.ε P := by
    unfold Scales.mt Scales.ε
    rw [← h23] at *
    field_simp
  have br : ∀ k1 k2 : Fin 6, (k1 = 1 ∨ k1 = 2 ∨ k1 = 3 ∨ k1 = 4) → (k2 = 1 ∨ k2 = 2 ∨ k2 = 3 ∨ k2 = 4) →
      |EuclideanSpace.proj k1 s * EuclideanSpace.proj k2 t - EuclideanSpace.proj k2 s * EuclideanSpace.proj k1 t| ≤
        2 * (S * T) / P.L2 ^ 2 := by
    intro k1 k2 h1 h2
    have a1 := proj_bound P h23 y k1 h1 s S (hs k1)
    have a2 := proj_bound P h23 y k2 h2 s S (hs k2)
    have b1 := proj_bound P h23 y k1 h1 t T (ht k1)
    have b2 := proj_bound P h23 y k2 h2 t T (ht k2)
    have m1 : |EuclideanSpace.proj k1 s * EuclideanSpace.proj k2 t| ≤ (S / P.L2) * (T / P.L2) := by
      rw [abs_mul]; exact mul_le_mul a1 b2 (abs_nonneg _) (by positivity)
    have m2 : |EuclideanSpace.proj k2 s * EuclideanSpace.proj k1 t| ≤ (S / P.L2) * (T / P.L2) := by
      rw [abs_mul]; exact mul_le_mul a2 b1 (abs_nonneg _) (by positivity)
    have := abs_sub (EuclideanSpace.proj k1 s * EuclideanSpace.proj k2 t) (EuclideanSpace.proj k2 s * EuclideanSpace.proj k1 t)
    have e : 2 * (S * T) / P.L2 ^ 2 = (S / P.L2) * (T / P.L2) + (S / P.L2) * (T / P.L2) := by field_simp; ring
    linarith
  have b13 := br 1 3 (by simp) (by simp)
  have b24 := br 2 4 (by simp) (by simp)
  have hc1 : |2 * Real.pi * P.gs * a'| ≤ Real.pi * P.gs / 4 := by
    rw [abs_mul, abs_of_pos (by have := P.gs_pos; positivity)]
    have := mul_le_mul_of_nonneg_left ha (by have := P.gs_pos; positivity : (0:ℝ) ≤ 2 * Real.pi * P.gs)
    nlinarith
  have hc2 : |2 * Real.pi * P.gs * b'| ≤ Real.pi * P.gs / 4 := by
    rw [abs_mul, abs_of_pos (by have := P.gs_pos; positivity)]
    have := mul_le_mul_of_nonneg_left hb (by have := P.gs_pos; positivity : (0:ℝ) ≤ 2 * Real.pi * P.gs)
    nlinarith
  have hQ : 0 ≤ 2 * (S * T) / P.L2 ^ 2 := by positivity
  have t1 : |(2 * Real.pi * P.gs * a') * (EuclideanSpace.proj (1 : Fin 6) s * EuclideanSpace.proj (3 : Fin 6) t -
        EuclideanSpace.proj (3 : Fin 6) s * EuclideanSpace.proj (1 : Fin 6) t)| ≤
      (Real.pi * P.gs / 4) * (2 * (S * T) / P.L2 ^ 2) := by
    rw [abs_mul]; exact mul_le_mul hc1 b13 (abs_nonneg _) (by have := P.gs_pos; positivity)
  have t2 : |(2 * Real.pi * P.gs * b') * (EuclideanSpace.proj (2 : Fin 6) s * EuclideanSpace.proj (4 : Fin 6) t -
        EuclideanSpace.proj (4 : Fin 6) s * EuclideanSpace.proj (2 : Fin 6) t)| ≤
      (Real.pi * P.gs / 4) * (2 * (S * T) / P.L2 ^ 2) := by
    rw [abs_mul]; exact mul_le_mul hc2 b24 (abs_nonneg _) (by have := P.gs_pos; positivity)
  rw [abs_mul, abs_two]
  have hsum := abs_add_le ((2 * Real.pi * P.gs * a') * (EuclideanSpace.proj (1 : Fin 6) s * EuclideanSpace.proj (3 : Fin 6) t -
        EuclideanSpace.proj (3 : Fin 6) s * EuclideanSpace.proj (1 : Fin 6) t))
      ((2 * Real.pi * P.gs * b') * (EuclideanSpace.proj (2 : Fin 6) s * EuclideanSpace.proj (4 : Fin 6) t -
        EuclideanSpace.proj (4 : Fin 6) s * EuclideanSpace.proj (2 : Fin 6) t))
  have key : 2 * ((Real.pi * P.gs / 4) * (2 * (S * T) / P.L2 ^ 2) + (Real.pi * P.gs / 4) * (2 * (S * T) / P.L2 ^ 2)) =
      2 * Real.pi * (P.gs / P.L2 ^ 2) * (S * T) := by field_simp; ring
  rw [hq] at key
  have hST : 0 ≤ S * T := mul_nonneg hS hT
  have hpi := Real.pi_le_four
  have : 2 * Real.pi * (2 * Scales.mt P * Scales.ε P) * (S * T) ≤ 13 * Scales.mt P * (S * T) := by
    have h1 : Real.pi * Scales.ε P ≤ 63 / 20 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
    have e : 2 * Real.pi * (2 * Scales.mt P * Scales.ε P) * (S * T) = 4 * (Real.pi * Scales.ε P) * (Scales.mt P * (S * T)) := by ring
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (mul_nonneg hmt.le hST)]
  nlinarith [mul_nonneg hmt.le hST]

end EinsteinSmallDiameter.Approx.BulkTorsion
