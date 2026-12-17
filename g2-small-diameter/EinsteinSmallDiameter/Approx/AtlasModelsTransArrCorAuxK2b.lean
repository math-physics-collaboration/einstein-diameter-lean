import EinsteinSmallDiameter.Approx.AtlasModelsTransArrCorAuxK2a

/-!
# K2 of the array transitions (`arr_coinc'`): scalar bookkeeping
-/

namespace EinsteinSmallDiameter
namespace Approx

/-- Scalar consequences of the tail inequalities (`Kc = 64`), with `Mx = 2 L_b/s`, `‖v‖, ‖w‖ ≤ R`. -/
theorem k2r_scal (m s Lb R hi Mx vn wn : ℝ) (hm : 0 ≤ m) (hs : 0 < s) (hLb : 0 ≤ Lb) (hR : 2 ≤ R)
    (hMs : s * Mx = 2 * Lb) (hv0 : 0 ≤ vn) (hv : vn ≤ R) (hw0 : 0 ≤ wn) (hw : wn ≤ R)
    (hT1 : 64 * m * (2 * Lb + s * (R + 2)) * (R + 2) ≤ hi) (hT2 : 64 * hi ≤ 1 / R) :
    0 ≤ hi ∧ hi ≤ 1 / 128 ∧ 16 * m * s * (2 * Mx + vn + wn) ≤ hi / 8 ∧
    (∀ yn : ℝ, 0 ≤ yn → yn ≤ 1 / 2 → 8 * m * s * (Mx + vn) * yn ≤ 1 / 16) ∧
    (∀ D G pv qn : ℝ, 0 ≤ D → D ≤ 16 * m * s * ((Mx + vn) * pv + Mx * G + wn * Mx + wn * G) → 0 ≤ pv → pv ≤ 1 / 2 →
      0 ≤ G → G ≤ qn + D → qn ≤ R + 1 / 2 → D ≤ hi) := by
  have hR0 : 0 < R := by linarith
  have hsL : 0 ≤ s * R := by positivity
  set N : ℝ := m * (2 * Lb + s * R) with hN
  set X : ℝ := m * (2 * Lb + s * (R + 2)) with hX
  have hN0 : 0 ≤ N := by positivity
  have hNX : N ≤ X := by
    rw [hN, hX]; apply mul_le_mul_of_nonneg_left _ hm; nlinarith
  have hXi : 64 * X * (R + 2) ≤ hi := by rw [hX]; nlinarith [hT1]
  have hX0 : 0 ≤ X := hN0.trans hNX
  have hi0 : 0 ≤ hi := (by positivity : 0 ≤ 64 * X * (R + 2)).trans hXi
  have hXs : X ≤ hi / 256 := by nlinarith
  have hhi : hi ≤ 1 / 128 := by
    have : 64 * hi ≤ 1 / 2 := hT2.trans (by rw [div_le_div_iff₀ hR0 (by norm_num)]; linarith)
    linarith
  have hXt : X ≤ 1 / 32768 := by linarith
  have eMs : ∀ a b c : ℝ, s * (a * Mx) = a * (2 * Lb) := fun a b c => by
    rw [← hMs]; ring
  refine ⟨hi0, hhi, ?_, ?_, ?_⟩
  · have e : 16 * m * s * (2 * Mx + vn + wn) = 16 * m * (2 * (s * Mx) + s * vn + s * wn) := by ring
    rw [e, hMs]
    have : 16 * m * (2 * (2 * Lb) + s * vn + s * wn) ≤ 32 * N := by
      rw [hN]
      have h1 : s * vn ≤ s * R := mul_le_mul_of_nonneg_left hv hs.le
      have h2 : s * wn ≤ s * R := mul_le_mul_of_nonneg_left hw hs.le
      nlinarith [mul_nonneg hm (by linarith : 0 ≤ s * R - s * vn), mul_nonneg hm (by linarith : 0 ≤ s * R - s * wn)]
    linarith
  · intro yn hy0 hy
    have e : 8 * m * s * (Mx + vn) * yn = 8 * m * (s * Mx + s * vn) * yn := by ring
    rw [e, hMs]
    have h1 : s * vn ≤ s * R := mul_le_mul_of_nonneg_left hv hs.le
    have : m * (2 * Lb + s * vn) ≤ N := by
      rw [hN]; exact mul_le_mul_of_nonneg_left (by linarith) hm
    have h2 : 8 * m * (2 * Lb + s * vn) * yn ≤ 8 * N * (1 / 2) := by
      have : 8 * m * (2 * Lb + s * vn) = 8 * (m * (2 * Lb + s * vn)) := by ring
      rw [this]
      apply mul_le_mul (by linarith) hy hy0 (by linarith)
    linarith
  · intro D G pv qn hD0 hD hpv0 hpv hG0 hG hq
    have e : 16 * m * s * ((Mx + vn) * pv + Mx * G + wn * Mx + wn * G) =
        16 * m * ((2 * Lb + s * vn) * pv + 2 * Lb * G + wn * (2 * Lb) + s * wn * G) := by
      have : s * Mx = 2 * Lb := hMs
      calc 16 * m * s * ((Mx + vn) * pv + Mx * G + wn * Mx + wn * G)
          = 16 * m * ((s * Mx + s * vn) * pv + (s * Mx) * G + wn * (s * Mx) + s * wn * G) := by ring
        _ = _ := by rw [this]
    rw [e] at hD
    have h1 : s * vn ≤ s * R := mul_le_mul_of_nonneg_left hv hs.le
    have h2 : s * wn ≤ s * R := mul_le_mul_of_nonneg_left hw hs.le
    have hbr : (2 * Lb + s * vn) * pv + 2 * Lb * G + wn * (2 * Lb) + s * wn * G ≤
        (2 * Lb + s * R) * (1 / 2 + G + R) := by
      have t1 : (2 * Lb + s * vn) * pv ≤ (2 * Lb + s * R) * (1 / 2) := by
        apply mul_le_mul (by linarith) hpv hpv0 (by positivity)
      have t2 : 2 * Lb * G + s * wn * G ≤ (2 * Lb + s * R) * G := by nlinarith
      have t3 : wn * (2 * Lb) ≤ (2 * Lb + s * R) * R := by nlinarith
      nlinarith
    have hD2 : D ≤ 16 * N * (1 / 2 + G + R) := by
      have : 16 * m * ((2 * Lb + s * vn) * pv + 2 * Lb * G + wn * (2 * Lb) + s * wn * G) ≤
          16 * m * ((2 * Lb + s * R) * (1 / 2 + G + R)) := by
        apply mul_le_mul_of_nonneg_left hbr (by positivity)
      have e2 : 16 * m * ((2 * Lb + s * R) * (1 / 2 + G + R)) = 16 * N * (1 / 2 + G + R) := by rw [hN]; ring
      linarith
    have hD3 : D ≤ 16 * N * (2 * R + 1 + D) := by
      refine hD2.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have : 16 * N * (2 * R + 1 + D) = 16 * N * (2 * R + 1) + 16 * N * D := by ring
    have h5 : 16 * N * (2 * R + 1) ≤ hi / 2 := by nlinarith
    have h6 : 16 * N * D ≤ D / 2 := by nlinarith
    linarith

end Approx
end EinsteinSmallDiameter
