import EinsteinSmallDiameter.Approx.ExtGammaMatchAux36

/-!
# `ExtGammaMatchAux37`: the exact residual of the matching identity in the chart
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

/-- the basis vector covector `T_a` as an `oc`. -/
noncomputable def dl (a : Fin 7) : Fin 7 → ℝ := fun k ↦ if k = a then 1 else 0

noncomputable def basis3 (a b c : Fin 7) : Alt 3 :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc (dl a))
    (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (oc (dl b)) (oc (dl c)))

/-- the explicit residual of the matching identity: coefficients on the sorted basis triples, in terms of
`μ = m̃`, `g_s`, `s`, `t = coord₂`, `X_a = g_s Xt_a`, `t_m = τ_m = 2x_m/|x|` and `a_i = α_i`. -/
noncomputable def ResF2 (mu gs s t X0 X1 X2 t0 t1 t2 a0 a1 a2 : ℝ) : Alt 3 :=
    ((1/16) * (mu^2 * X0 * X1)) • basis3 0 2 6 +
    ((1/16) * (mu^2 * X0^2)) • basis3 0 3 6 +
    (-(1/512) * (mu * gs * t2)) • basis3 0 4 5 +
    ((1/512) * (mu * gs * t1)) • basis3 0 4 6 +
    (-(1/512) * (mu * gs * t0)) • basis3 0 5 6 +
    (6 * (mu^2 * (X1^2 + X0^2))) • basis3 1 2 3 +
    (-(1/4) * (mu * gs * t1)) • basis3 1 2 4 +
    ((1/4) * (mu * gs * t0)) • basis3 1 2 5 +
    (-(5/2) * (mu^3 * (X0 * X1 * X2))) • basis3 1 2 6 +
    (-(1/4) * (mu * gs * t2)) • basis3 1 3 4 +
    ((1/4) * (mu * gs * t0) - (5/2) * (mu^3 * (X2 * X0^2))) • basis3 1 3 6 +
    (-(5/32) * (mu^2 * (X2 * X0))) • basis3 1 4 6 +
    (-(1/2) * (mu^2 * gs * s * t * t1)) • basis3 2 3 4 +
    ((1/4) * (mu * gs * t2) + (1/2) * (mu^2 * gs * s * t * t0)) • basis3 2 3 5 +
    (-(1/4) * (mu * gs * t1) + (3/2) * (mu^3 * (X0 * X1^2)) + (3/2) * (mu^3 * X0^3) - 5 * (mu^4 * s * t * (X0 * X1 * X2))) • basis3 2 3 6 +
    (-(1/16) * (mu^2 * (X0 * X1) * a0) + (3/32) * (mu^2 * X0^2)) • basis3 2 4 6 +
    (-(1/16) * (mu^2 * (X0 * X1) * a1)) • basis3 2 5 6 +
    (-(3/32) * (mu^2 * (X0 * X1)) - (1/16) * (mu^2 * X0^2 * a0) + (5/16) * (mu^3 * s * t * (X2 * X0))) • basis3 3 4 6 +
    (-(1/16) * (mu^2 * X0^2 * a1)) • basis3 3 5 6 +
    (-(1/512) * (mu * gs * (t0 * a0 + t1 * a1 + t2 * a2))) • basis3 4 5 6

noncomputable def Rres (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7) : Alt 3 :=
  ResF2 (Scales.mt P) P.gs s (E7.coord 2 v) (Xa P x₀ s (wProj v) 0) (Xa P x₀ s (wProj v) 1) (Xa P x₀ s (wProj v) 2)
    (taux P x₀ s 0 (wProj v)) (taux P x₀ s 1 (wProj v)) (taux P x₀ s 2 (wProj v))
    (alx P north x₀ s 0 (wProj v)) (alx P north x₀ s 1 (wProj v)) (alx P north x₀ s 2 (wProj v))

theorem basis3_apply (a b c a' b' c' : Fin 7) :
    basis3 a b c ![E7.e a', E7.e b', E7.e c'] =
      (if a' = a then 1 else 0) * ((if b' = b then 1 else 0) * (if c' = c then 1 else 0) -
        (if c' = b then 1 else 0) * (if b' = c then 1 else 0)) -
      (if b' = a then 1 else 0) * ((if a' = b then 1 else 0) * (if c' = c then 1 else 0) -
        (if c' = b then 1 else 0) * (if a' = c then 1 else 0)) +
      (if c' = a then 1 else 0) * ((if a' = b then 1 else 0) * (if b' = c then 1 else 0) -
        (if b' = b then 1 else 0) * (if a' = c then 1 else 0)) := by
  unfold basis3
  rw [ev3, ev11, ev11, ev11]
  simp only [dl]

theorem resid_tri_012 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 0, E7.e 1, E7.e 2] = Rres P north x₀ s v ![E7.e 0, E7.e 1, E7.e 2] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_013 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 0, E7.e 1, E7.e 3] = Rres P north x₀ s v ![E7.e 0, E7.e 1, E7.e 3] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_014 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 0, E7.e 1, E7.e 4] = Rres P north x₀ s v ![E7.e 0, E7.e 1, E7.e 4] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_015 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 0, E7.e 1, E7.e 5] = Rres P north x₀ s v ![E7.e 0, E7.e 1, E7.e 5] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_016 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 0, E7.e 1, E7.e 6] = Rres P north x₀ s v ![E7.e 0, E7.e 1, E7.e 6] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_023 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 0, E7.e 2, E7.e 3] = Rres P north x₀ s v ![E7.e 0, E7.e 2, E7.e 3] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_024 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 0, E7.e 2, E7.e 4] = Rres P north x₀ s v ![E7.e 0, E7.e 2, E7.e 4] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_025 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 0, E7.e 2, E7.e 5] = Rres P north x₀ s v ![E7.e 0, E7.e 2, E7.e 5] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_026 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 0, E7.e 2, E7.e 6] = Rres P north x₀ s v ![E7.e 0, E7.e 2, E7.e 6] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_034 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 0, E7.e 3, E7.e 4] = Rres P north x₀ s v ![E7.e 0, E7.e 3, E7.e 4] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_035 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 0, E7.e 3, E7.e 5] = Rres P north x₀ s v ![E7.e 0, E7.e 3, E7.e 5] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_036 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 0, E7.e 3, E7.e 6] = Rres P north x₀ s v ![E7.e 0, E7.e 3, E7.e 6] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_045 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 0, E7.e 4, E7.e 5] = Rres P north x₀ s v ![E7.e 0, E7.e 4, E7.e 5] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_046 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 0, E7.e 4, E7.e 6] = Rres P north x₀ s v ![E7.e 0, E7.e 4, E7.e 6] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_056 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 0, E7.e 5, E7.e 6] = Rres P north x₀ s v ![E7.e 0, E7.e 5, E7.e 6] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_123 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 1, E7.e 2, E7.e 3] = Rres P north x₀ s v ![E7.e 1, E7.e 2, E7.e 3] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_124 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 1, E7.e 2, E7.e 4] = Rres P north x₀ s v ![E7.e 1, E7.e 2, E7.e 4] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_125 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 1, E7.e 2, E7.e 5] = Rres P north x₀ s v ![E7.e 1, E7.e 2, E7.e 5] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_126 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 1, E7.e 2, E7.e 6] = Rres P north x₀ s v ![E7.e 1, E7.e 2, E7.e 6] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_134 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 1, E7.e 3, E7.e 4] = Rres P north x₀ s v ![E7.e 1, E7.e 3, E7.e 4] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_135 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 1, E7.e 3, E7.e 5] = Rres P north x₀ s v ![E7.e 1, E7.e 3, E7.e 5] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_136 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 1, E7.e 3, E7.e 6] = Rres P north x₀ s v ![E7.e 1, E7.e 3, E7.e 6] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_145 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 1, E7.e 4, E7.e 5] = Rres P north x₀ s v ![E7.e 1, E7.e 4, E7.e 5] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_146 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 1, E7.e 4, E7.e 6] = Rres P north x₀ s v ![E7.e 1, E7.e 4, E7.e 6] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_156 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 1, E7.e 5, E7.e 6] = Rres P north x₀ s v ![E7.e 1, E7.e 5, E7.e 6] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_234 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 2, E7.e 3, E7.e 4] = Rres P north x₀ s v ![E7.e 2, E7.e 3, E7.e 4] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_235 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 2, E7.e 3, E7.e 5] = Rres P north x₀ s v ![E7.e 2, E7.e 3, E7.e 5] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_236 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 2, E7.e 3, E7.e 6] = Rres P north x₀ s v ![E7.e 2, E7.e 3, E7.e 6] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_245 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 2, E7.e 4, E7.e 5] = Rres P north x₀ s v ![E7.e 2, E7.e 4, E7.e 5] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_246 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 2, E7.e 4, E7.e 6] = Rres P north x₀ s v ![E7.e 2, E7.e 4, E7.e 6] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_256 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 2, E7.e 5, E7.e 6] = Rres P north x₀ s v ![E7.e 2, E7.e 5, E7.e 6] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_345 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 3, E7.e 4, E7.e 5] = Rres P north x₀ s v ![E7.e 3, E7.e 4, E7.e 5] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_346 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 3, E7.e 4, E7.e 6] = Rres P north x₀ s v ![E7.e 3, E7.e 4, E7.e 6] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_356 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 3, E7.e 5, E7.e 6] = Rres P north x₀ s v ![E7.e 3, E7.e 5, E7.e 6] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem resid_tri_456 (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v) ![E7.e 4, E7.e 5, E7.e 6] = Rres P north x₀ s v ![E7.e 4, E7.e 5, E7.e 6] := by
  have hL2 : P.L2 ≠ 0 := P.L2_pos.ne'
  have hL3 : P.L3 ≠ 0 := P.L3_pos.ne'
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, PhiAhat, PhiPhat, Phi1hat, Phidhat, J0hat, ContinuousAlternatingMap.neg_apply, ev3, ev11, ev2,
    aHat, W2Hat, FA, Rres, ResF2, basis3_apply]
  simp [cE, cThA, LamC, DXC, DxC, ThC, XiC, IwC, MuC, dzc, xiHat, iwHat, cz, dxs, dxh, dl, thHat, Rx, Vx, taux, kapx, Xa, alx,
    Fin.sum_univ_three, ExtGammaMatch.Rm]
  try field_simp
  try (simp only [Scales.mt]; field_simp)
  try ring

theorem sorted_dispatch (Q : Fin 7 → Fin 7 → Fin 7 → Prop)
    (h012 : Q 0 1 2) (h013 : Q 0 1 3) (h014 : Q 0 1 4) (h015 : Q 0 1 5) (h016 : Q 0 1 6) (h023 : Q 0 2 3) (h024 : Q 0 2 4) (h025 : Q 0 2 5) (h026 : Q 0 2 6) (h034 : Q 0 3 4) (h035 : Q 0 3 5) (h036 : Q 0 3 6) (h045 : Q 0 4 5) (h046 : Q 0 4 6) (h056 : Q 0 5 6) (h123 : Q 1 2 3) (h124 : Q 1 2 4) (h125 : Q 1 2 5) (h126 : Q 1 2 6) (h134 : Q 1 3 4) (h135 : Q 1 3 5) (h136 : Q 1 3 6) (h145 : Q 1 4 5) (h146 : Q 1 4 6) (h156 : Q 1 5 6) (h234 : Q 2 3 4) (h235 : Q 2 3 5) (h236 : Q 2 3 6) (h245 : Q 2 4 5) (h246 : Q 2 4 6) (h256 : Q 2 5 6) (h345 : Q 3 4 5) (h346 : Q 3 4 6) (h356 : Q 3 5 6) (h456 : Q 4 5 6) :
    ∀ a b c : Fin 7, a < b → b < c → Q a b c := by
  intro a b c hab hbc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hbc <;> assumption

/-- **The exact residual of the matching identity in the chart.** -/
theorem resid_identity (P : Params) (north : Bool) (x₀ : E3) (s : ℝ) (v : E7)
    (hl : ‖xw P x₀ s (wProj v)‖ ≠ 0) (hl2 : ‖xw P x₀ s (wProj v)‖ - 2 ≠ 0) :
    PhiAhat P north x₀ s v - PhiPhat P north x₀ s v - (Scales.mt P * P.gs) • Phi1hat P north x₀ s v -
        Phidhat P north x₀ s v = Rres P north x₀ s v :=
  alt3_ext7 _ _ (sorted_dispatch (fun a b c ↦ (PhiAhat P north x₀ s v - PhiPhat P north x₀ s v -
    (Scales.mt P * P.gs) • Phi1hat P north x₀ s v - Phidhat P north x₀ s v) ![E7.e a, E7.e b, E7.e c] =
      Rres P north x₀ s v ![E7.e a, E7.e b, E7.e c]) (resid_tri_012 P north x₀ s v hl hl2) (resid_tri_013 P north x₀ s v hl hl2) (resid_tri_014 P north x₀ s v hl hl2) (resid_tri_015 P north x₀ s v hl hl2) (resid_tri_016 P north x₀ s v hl hl2) (resid_tri_023 P north x₀ s v hl hl2) (resid_tri_024 P north x₀ s v hl hl2) (resid_tri_025 P north x₀ s v hl hl2) (resid_tri_026 P north x₀ s v hl hl2) (resid_tri_034 P north x₀ s v hl hl2) (resid_tri_035 P north x₀ s v hl hl2) (resid_tri_036 P north x₀ s v hl hl2) (resid_tri_045 P north x₀ s v hl hl2) (resid_tri_046 P north x₀ s v hl hl2) (resid_tri_056 P north x₀ s v hl hl2) (resid_tri_123 P north x₀ s v hl hl2) (resid_tri_124 P north x₀ s v hl hl2) (resid_tri_125 P north x₀ s v hl hl2) (resid_tri_126 P north x₀ s v hl hl2) (resid_tri_134 P north x₀ s v hl hl2) (resid_tri_135 P north x₀ s v hl hl2) (resid_tri_136 P north x₀ s v hl hl2) (resid_tri_145 P north x₀ s v hl hl2) (resid_tri_146 P north x₀ s v hl hl2) (resid_tri_156 P north x₀ s v hl hl2) (resid_tri_234 P north x₀ s v hl hl2) (resid_tri_235 P north x₀ s v hl hl2) (resid_tri_236 P north x₀ s v hl hl2) (resid_tri_245 P north x₀ s v hl hl2) (resid_tri_246 P north x₀ s v hl hl2) (resid_tri_256 P north x₀ s v hl hl2) (resid_tri_345 P north x₀ s v hl hl2) (resid_tri_346 P north x₀ s v hl hl2) (resid_tri_356 P north x₀ s v hl hl2) (resid_tri_456 P north x₀ s v hl hl2))

end EGM9
end Approx
end EinsteinSmallDiameter
