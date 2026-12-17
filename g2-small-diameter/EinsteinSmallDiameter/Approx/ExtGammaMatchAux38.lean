import EinsteinSmallDiameter.Approx.ExtGammaMatchAux37

/-!
# `ExtGammaMatchAux38`: jets of the explicit residual of the matching identity
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

theorem jb_scale {f : E7 → ℝ} {B : ℝ} (k k' : ℝ) (hk : |k| ≤ k') (hB : 0 ≤ B)
    (h : JB 3 (ball (0 : E7) 1) f B) : JB 3 (ball (0 : E7) 1) (fun v ↦ k * f v) (k' * B) := by
  have := h.smul_const isOpen_ball k
  refine (this.mono le_rfl (mul_le_mul_of_nonneg_right hk hB)).congr isOpen_ball (fun v _ ↦ ?_)
  simp

theorem jb_const7 (c : ℝ) (hc : 0 ≤ c) : JB 3 (ball (0 : E7) 1) (fun _ : E7 ↦ c) c := by
  have := JB.const (n := 3) (ball (0 : E7) 1) c
  simpa [Real.norm_eq_abs, abs_of_nonneg hc] using this

/-- the constant of `jb_ResF2`. -/
noncomputable def CTres (cX ctau ca ct : ℝ) : ℝ := ((((1/16 : ℝ) * 8 ^ 3 * (cX * cX))) * ‖basis3 0 2 6‖) + ((((1/16 : ℝ) * 8 ^ 3 * (cX * cX))) * ‖basis3 0 3 6‖) + ((((1/512 : ℝ) * 8 ^ 2 * (ctau))) * ‖basis3 0 4 5‖) + ((((1/512 : ℝ) * 8 ^ 2 * (ctau))) * ‖basis3 0 4 6‖) + ((((1/512 : ℝ) * 8 ^ 2 * (ctau))) * ‖basis3 0 5 6‖) + ((((6 : ℝ) * 8 ^ 3 * (cX * cX)) + ((6 : ℝ) * 8 ^ 3 * (cX * cX))) * ‖basis3 1 2 3‖) + ((((1/4 : ℝ) * 8 ^ 2 * (ctau))) * ‖basis3 1 2 4‖) + ((((1/4 : ℝ) * 8 ^ 2 * (ctau))) * ‖basis3 1 2 5‖) + ((((5/2 : ℝ) * 8 ^ 5 * (cX * cX * cX))) * ‖basis3 1 2 6‖) + ((((1/4 : ℝ) * 8 ^ 2 * (ctau))) * ‖basis3 1 3 4‖) + ((((1/4 : ℝ) * 8 ^ 2 * (ctau)) + ((5/2 : ℝ) * 8 ^ 5 * (cX * cX * cX))) * ‖basis3 1 3 6‖) + ((((5/32 : ℝ) * 8 ^ 3 * (cX * cX))) * ‖basis3 1 4 6‖) + ((((1/2 : ℝ) * 8 ^ 5 * (ct * ctau))) * ‖basis3 2 3 4‖) + ((((1/4 : ℝ) * 8 ^ 2 * (ctau)) + ((1/2 : ℝ) * 8 ^ 5 * (ct * ctau))) * ‖basis3 2 3 5‖) + ((((1/4 : ℝ) * 8 ^ 2 * (ctau)) + ((3/2 : ℝ) * 8 ^ 5 * (cX * cX * cX)) + ((3/2 : ℝ) * 8 ^ 5 * (cX * cX * cX)) + ((5 : ℝ) * 8 ^ 8 * (ct * cX * cX * cX))) * ‖basis3 2 3 6‖) + ((((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca)) + ((3/32 : ℝ) * 8 ^ 3 * (cX * cX))) * ‖basis3 2 4 6‖) + ((((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca))) * ‖basis3 2 5 6‖) + ((((3/32 : ℝ) * 8 ^ 3 * (cX * cX)) + ((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca)) + ((5/16 : ℝ) * 8 ^ 6 * (ct * cX * cX))) * ‖basis3 3 4 6‖) + ((((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca))) * ‖basis3 3 5 6‖) + ((((1/512 : ℝ) * 8 ^ 3 * (ctau * ca)) + ((1/512 : ℝ) * 8 ^ 3 * (ctau * ca)) + ((1/512 : ℝ) * 8 ^ 3 * (ctau * ca))) * ‖basis3 4 5 6‖)

theorem CTres_nonneg (cX ctau ca ct : ℝ) (hcX : 0 ≤ cX) (hctau : 0 ≤ ctau) (hca : 0 ≤ ca) (hct : 0 ≤ ct) :
    0 ≤ CTres cX ctau ca ct := by
  unfold CTres; positivity

set_option maxHeartbeats 800000 in
theorem jb_ResF2 (mu gs s R cX ctau ca ct : ℝ) (t X0 X1 X2 t0 t1 t2 a0 a1 a2 : E7 → ℝ)
    (hmu : 0 ≤ mu) (hgs : 0 ≤ gs) (hs : 0 ≤ s) (hR : 0 ≤ R) (hcX : 0 ≤ cX) (hctau : 0 ≤ ctau) (hca : 0 ≤ ca)
    (hct : 0 ≤ ct) (hmR : mu * R ≤ 1) (hsR : s ≤ R)
    (Jmu : JB 3 (ball (0 : E7) 1) (fun _ : E7 ↦ mu) mu) (Jgs : JB 3 (ball (0 : E7) 1) (fun _ : E7 ↦ gs) gs)
    (Js : JB 3 (ball (0 : E7) 1) (fun _ : E7 ↦ s) s)
    (JX0 : JB 3 (ball (0 : E7) 1) X0 (cX * R)) (JX1 : JB 3 (ball (0 : E7) 1) X1 (cX * R))
    (JX2 : JB 3 (ball (0 : E7) 1) X2 (cX * R))
    (Jt0 : JB 3 (ball (0 : E7) 1) t0 ctau) (Jt1 : JB 3 (ball (0 : E7) 1) t1 ctau) (Jt2 : JB 3 (ball (0 : E7) 1) t2 ctau)
    (Ja0 : JB 3 (ball (0 : E7) 1) a0 ca) (Ja1 : JB 3 (ball (0 : E7) 1) a1 ca) (Ja2 : JB 3 (ball (0 : E7) 1) a2 ca)
    (Jt : JB 3 (ball (0 : E7) 1) t ct) :
    JB 3 (ball (0 : E7) 1) (fun v ↦ ResF2 mu gs s (t v) (X0 v) (X1 v) (X2 v) (t0 v) (t1 v) (t2 v) (a0 v) (a1 v) (a2 v))
      (CTres cX ctau ca ct * (mu * gs + mu ^ 2 * R ^ 2)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = mu * gs + mu ^ 2 * R ^ 2 := ⟨_, rfl⟩
  have hq2' : 0 ≤ mu ^ 2 * R ^ 2 := by positivity
  have hmg : 0 ≤ mu * gs := by positivity
  have hmuR : 0 ≤ mu * R := by positivity
  have hmus : mu * s ≤ 1 := (mul_le_mul_of_nonneg_left hsR hmu).trans hmR
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have q1 : mu * gs ≤ Q := by rw [hQ]; linarith
  have q2 : mu ^ 2 * R ^ 2 ≤ Q := by rw [hQ]; linarith
  have q3 : mu ^ 3 * R ^ 3 ≤ Q := by
    calc mu ^ 3 * R ^ 3 = (mu ^ 2 * R ^ 2) * (mu * R) := by ring
      _ ≤ (mu ^ 2 * R ^ 2) * 1 := mul_le_mul_of_nonneg_left hmR hq2'
      _ ≤ Q := by rw [mul_one]; exact q2
  have q4 : mu ^ 2 * gs * s ≤ Q := by
    calc mu ^ 2 * gs * s = (mu * gs) * (mu * s) := by ring
      _ ≤ (mu * gs) * 1 := mul_le_mul_of_nonneg_left hmus hmg
      _ ≤ Q := by rw [mul_one]; exact q1
  have q5 : mu ^ 4 * s * R ^ 3 ≤ Q := by
    calc mu ^ 4 * s * R ^ 3 = (mu ^ 2 * R ^ 2) * ((mu * s) * (mu * R)) := by ring
      _ ≤ (mu ^ 2 * R ^ 2) * 1 := mul_le_mul_of_nonneg_left (mul_le_one₀ hmus hmuR hmR) hq2'
      _ ≤ Q := by rw [mul_one]; exact q2
  have q6 : mu ^ 3 * s * R ^ 2 ≤ Q := by
    calc mu ^ 3 * s * R ^ 2 = (mu ^ 2 * R ^ 2) * (mu * s) := by ring
      _ ≤ (mu ^ 2 * R ^ 2) * 1 := mul_le_mul_of_nonneg_left hmus hq2'
      _ ≤ Q := by rw [mul_one]; exact q2

  have m0_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (1/16 : ℝ) * (mu * (mu * (X0 v * X1 v)))) (((1/16 : ℝ) * 8 ^ 3 * (cX * cX)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (mu * (X0 v * X1 v)))) (1/16 : ℝ) (1/16 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) JX0 JX1)))
    refine h0.mono le_rfl ?_
    calc (1/16 : ℝ) * (8 * (mu) * (8 * (mu) * (8 * (cX * R) * (cX * R)))) = ((1/16 : ℝ) * 8 ^ 3 * (cX * cX)) * (mu * mu * R * R) := by ring
      _ ≤ ((1/16 : ℝ) * 8 ^ 3 * (cX * cX)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * mu * R * R = mu ^ 2 * R ^ 2 := by ring
          rw [e]; exact q2) (by positivity)
  have m1_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (1/16 : ℝ) * (mu * (mu * (X0 v * X0 v)))) (((1/16 : ℝ) * 8 ^ 3 * (cX * cX)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (mu * (X0 v * X0 v)))) (1/16 : ℝ) (1/16 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) JX0 JX0)))
    refine h0.mono le_rfl ?_
    calc (1/16 : ℝ) * (8 * (mu) * (8 * (mu) * (8 * (cX * R) * (cX * R)))) = ((1/16 : ℝ) * 8 ^ 3 * (cX * cX)) * (mu * mu * R * R) := by ring
      _ ≤ ((1/16 : ℝ) * 8 ^ 3 * (cX * cX)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * mu * R * R = mu ^ 2 * R ^ 2 := by ring
          rw [e]; exact q2) (by positivity)
  have m2_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (-1/512 : ℝ) * (mu * (gs * t2 v))) (((1/512 : ℝ) * 8 ^ 2 * (ctau)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (gs * t2 v))) (-1/512 : ℝ) (1/512 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jgs Jt2))
    refine h0.mono le_rfl ?_
    calc (1/512 : ℝ) * (8 * (mu) * (8 * (gs) * (ctau))) = ((1/512 : ℝ) * 8 ^ 2 * (ctau)) * (mu * gs) := by ring
      _ ≤ ((1/512 : ℝ) * 8 ^ 2 * (ctau)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * gs = mu * gs := by ring
          rw [e]; exact q1) (by positivity)
  have m3_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (1/512 : ℝ) * (mu * (gs * t1 v))) (((1/512 : ℝ) * 8 ^ 2 * (ctau)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (gs * t1 v))) (1/512 : ℝ) (1/512 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jgs Jt1))
    refine h0.mono le_rfl ?_
    calc (1/512 : ℝ) * (8 * (mu) * (8 * (gs) * (ctau))) = ((1/512 : ℝ) * 8 ^ 2 * (ctau)) * (mu * gs) := by ring
      _ ≤ ((1/512 : ℝ) * 8 ^ 2 * (ctau)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * gs = mu * gs := by ring
          rw [e]; exact q1) (by positivity)
  have m4_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (-1/512 : ℝ) * (mu * (gs * t0 v))) (((1/512 : ℝ) * 8 ^ 2 * (ctau)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (gs * t0 v))) (-1/512 : ℝ) (1/512 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jgs Jt0))
    refine h0.mono le_rfl ?_
    calc (1/512 : ℝ) * (8 * (mu) * (8 * (gs) * (ctau))) = ((1/512 : ℝ) * 8 ^ 2 * (ctau)) * (mu * gs) := by ring
      _ ≤ ((1/512 : ℝ) * 8 ^ 2 * (ctau)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * gs = mu * gs := by ring
          rw [e]; exact q1) (by positivity)
  have m5_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (6 : ℝ) * (mu * (mu * (X1 v * X1 v)))) (((6 : ℝ) * 8 ^ 3 * (cX * cX)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (mu * (X1 v * X1 v)))) (6 : ℝ) (6 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) JX1 JX1)))
    refine h0.mono le_rfl ?_
    calc (6 : ℝ) * (8 * (mu) * (8 * (mu) * (8 * (cX * R) * (cX * R)))) = ((6 : ℝ) * 8 ^ 3 * (cX * cX)) * (mu * mu * R * R) := by ring
      _ ≤ ((6 : ℝ) * 8 ^ 3 * (cX * cX)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * mu * R * R = mu ^ 2 * R ^ 2 := by ring
          rw [e]; exact q2) (by positivity)
  have m5_1 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (6 : ℝ) * (mu * (mu * (X0 v * X0 v)))) (((6 : ℝ) * 8 ^ 3 * (cX * cX)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (mu * (X0 v * X0 v)))) (6 : ℝ) (6 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) JX0 JX0)))
    refine h0.mono le_rfl ?_
    calc (6 : ℝ) * (8 * (mu) * (8 * (mu) * (8 * (cX * R) * (cX * R)))) = ((6 : ℝ) * 8 ^ 3 * (cX * cX)) * (mu * mu * R * R) := by ring
      _ ≤ ((6 : ℝ) * 8 ^ 3 * (cX * cX)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * mu * R * R = mu ^ 2 * R ^ 2 := by ring
          rw [e]; exact q2) (by positivity)
  have m6_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (-1/4 : ℝ) * (mu * (gs * t1 v))) (((1/4 : ℝ) * 8 ^ 2 * (ctau)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (gs * t1 v))) (-1/4 : ℝ) (1/4 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jgs Jt1))
    refine h0.mono le_rfl ?_
    calc (1/4 : ℝ) * (8 * (mu) * (8 * (gs) * (ctau))) = ((1/4 : ℝ) * 8 ^ 2 * (ctau)) * (mu * gs) := by ring
      _ ≤ ((1/4 : ℝ) * 8 ^ 2 * (ctau)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * gs = mu * gs := by ring
          rw [e]; exact q1) (by positivity)
  have m7_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (1/4 : ℝ) * (mu * (gs * t0 v))) (((1/4 : ℝ) * 8 ^ 2 * (ctau)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (gs * t0 v))) (1/4 : ℝ) (1/4 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jgs Jt0))
    refine h0.mono le_rfl ?_
    calc (1/4 : ℝ) * (8 * (mu) * (8 * (gs) * (ctau))) = ((1/4 : ℝ) * 8 ^ 2 * (ctau)) * (mu * gs) := by ring
      _ ≤ ((1/4 : ℝ) * 8 ^ 2 * (ctau)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * gs = mu * gs := by ring
          rw [e]; exact q1) (by positivity)
  have m8_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (-5/2 : ℝ) * (mu * (mu * (mu * (X0 v * (X1 v * X2 v)))))) (((5/2 : ℝ) * 8 ^ 5 * (cX * cX * cX)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (mu * (mu * (X0 v * (X1 v * X2 v)))))) (-5/2 : ℝ) (5/2 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) JX0 (jb_mul3 isOpen_ball (by positivity) (by positivity) JX1 JX2)))))
    refine h0.mono le_rfl ?_
    calc (5/2 : ℝ) * (8 * (mu) * (8 * (mu) * (8 * (mu) * (8 * (cX * R) * (8 * (cX * R) * (cX * R)))))) = ((5/2 : ℝ) * 8 ^ 5 * (cX * cX * cX)) * (mu * mu * mu * R * R * R) := by ring
      _ ≤ ((5/2 : ℝ) * 8 ^ 5 * (cX * cX * cX)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * mu * mu * R * R * R = mu ^ 3 * R ^ 3 := by ring
          rw [e]; exact q3) (by positivity)
  have m9_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (-1/4 : ℝ) * (mu * (gs * t2 v))) (((1/4 : ℝ) * 8 ^ 2 * (ctau)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (gs * t2 v))) (-1/4 : ℝ) (1/4 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jgs Jt2))
    refine h0.mono le_rfl ?_
    calc (1/4 : ℝ) * (8 * (mu) * (8 * (gs) * (ctau))) = ((1/4 : ℝ) * 8 ^ 2 * (ctau)) * (mu * gs) := by ring
      _ ≤ ((1/4 : ℝ) * 8 ^ 2 * (ctau)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * gs = mu * gs := by ring
          rw [e]; exact q1) (by positivity)
  have m10_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (1/4 : ℝ) * (mu * (gs * t0 v))) (((1/4 : ℝ) * 8 ^ 2 * (ctau)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (gs * t0 v))) (1/4 : ℝ) (1/4 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jgs Jt0))
    refine h0.mono le_rfl ?_
    calc (1/4 : ℝ) * (8 * (mu) * (8 * (gs) * (ctau))) = ((1/4 : ℝ) * 8 ^ 2 * (ctau)) * (mu * gs) := by ring
      _ ≤ ((1/4 : ℝ) * 8 ^ 2 * (ctau)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * gs = mu * gs := by ring
          rw [e]; exact q1) (by positivity)
  have m10_1 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (-5/2 : ℝ) * (mu * (mu * (mu * (X2 v * (X0 v * X0 v)))))) (((5/2 : ℝ) * 8 ^ 5 * (cX * cX * cX)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (mu * (mu * (X2 v * (X0 v * X0 v)))))) (-5/2 : ℝ) (5/2 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) JX2 (jb_mul3 isOpen_ball (by positivity) (by positivity) JX0 JX0)))))
    refine h0.mono le_rfl ?_
    calc (5/2 : ℝ) * (8 * (mu) * (8 * (mu) * (8 * (mu) * (8 * (cX * R) * (8 * (cX * R) * (cX * R)))))) = ((5/2 : ℝ) * 8 ^ 5 * (cX * cX * cX)) * (mu * mu * mu * R * R * R) := by ring
      _ ≤ ((5/2 : ℝ) * 8 ^ 5 * (cX * cX * cX)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * mu * mu * R * R * R = mu ^ 3 * R ^ 3 := by ring
          rw [e]; exact q3) (by positivity)
  have m11_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (-5/32 : ℝ) * (mu * (mu * (X2 v * X0 v)))) (((5/32 : ℝ) * 8 ^ 3 * (cX * cX)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (mu * (X2 v * X0 v)))) (-5/32 : ℝ) (5/32 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) JX2 JX0)))
    refine h0.mono le_rfl ?_
    calc (5/32 : ℝ) * (8 * (mu) * (8 * (mu) * (8 * (cX * R) * (cX * R)))) = ((5/32 : ℝ) * 8 ^ 3 * (cX * cX)) * (mu * mu * R * R) := by ring
      _ ≤ ((5/32 : ℝ) * 8 ^ 3 * (cX * cX)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * mu * R * R = mu ^ 2 * R ^ 2 := by ring
          rw [e]; exact q2) (by positivity)
  have m12_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (-1/2 : ℝ) * (mu * (mu * (gs * (s * (t v * t1 v)))))) (((1/2 : ℝ) * 8 ^ 5 * (ct * ctau)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (mu * (gs * (s * (t v * t1 v)))))) (-1/2 : ℝ) (1/2 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jgs (jb_mul3 isOpen_ball (by positivity) (by positivity) Js (jb_mul3 isOpen_ball (by positivity) (by positivity) Jt Jt1)))))
    refine h0.mono le_rfl ?_
    calc (1/2 : ℝ) * (8 * (mu) * (8 * (mu) * (8 * (gs) * (8 * (s) * (8 * (ct) * (ctau)))))) = ((1/2 : ℝ) * 8 ^ 5 * (ct * ctau)) * (mu * mu * gs * s) := by ring
      _ ≤ ((1/2 : ℝ) * 8 ^ 5 * (ct * ctau)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * mu * gs * s = mu ^ 2 * gs * s := by ring
          rw [e]; exact q4) (by positivity)
  have m13_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (1/4 : ℝ) * (mu * (gs * t2 v))) (((1/4 : ℝ) * 8 ^ 2 * (ctau)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (gs * t2 v))) (1/4 : ℝ) (1/4 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jgs Jt2))
    refine h0.mono le_rfl ?_
    calc (1/4 : ℝ) * (8 * (mu) * (8 * (gs) * (ctau))) = ((1/4 : ℝ) * 8 ^ 2 * (ctau)) * (mu * gs) := by ring
      _ ≤ ((1/4 : ℝ) * 8 ^ 2 * (ctau)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * gs = mu * gs := by ring
          rw [e]; exact q1) (by positivity)
  have m13_1 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (1/2 : ℝ) * (mu * (mu * (gs * (s * (t v * t0 v)))))) (((1/2 : ℝ) * 8 ^ 5 * (ct * ctau)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (mu * (gs * (s * (t v * t0 v)))))) (1/2 : ℝ) (1/2 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jgs (jb_mul3 isOpen_ball (by positivity) (by positivity) Js (jb_mul3 isOpen_ball (by positivity) (by positivity) Jt Jt0)))))
    refine h0.mono le_rfl ?_
    calc (1/2 : ℝ) * (8 * (mu) * (8 * (mu) * (8 * (gs) * (8 * (s) * (8 * (ct) * (ctau)))))) = ((1/2 : ℝ) * 8 ^ 5 * (ct * ctau)) * (mu * mu * gs * s) := by ring
      _ ≤ ((1/2 : ℝ) * 8 ^ 5 * (ct * ctau)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * mu * gs * s = mu ^ 2 * gs * s := by ring
          rw [e]; exact q4) (by positivity)
  have m14_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (-1/4 : ℝ) * (mu * (gs * t1 v))) (((1/4 : ℝ) * 8 ^ 2 * (ctau)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (gs * t1 v))) (-1/4 : ℝ) (1/4 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jgs Jt1))
    refine h0.mono le_rfl ?_
    calc (1/4 : ℝ) * (8 * (mu) * (8 * (gs) * (ctau))) = ((1/4 : ℝ) * 8 ^ 2 * (ctau)) * (mu * gs) := by ring
      _ ≤ ((1/4 : ℝ) * 8 ^ 2 * (ctau)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * gs = mu * gs := by ring
          rw [e]; exact q1) (by positivity)
  have m14_1 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (3/2 : ℝ) * (mu * (mu * (mu * (X0 v * (X1 v * X1 v)))))) (((3/2 : ℝ) * 8 ^ 5 * (cX * cX * cX)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (mu * (mu * (X0 v * (X1 v * X1 v)))))) (3/2 : ℝ) (3/2 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) JX0 (jb_mul3 isOpen_ball (by positivity) (by positivity) JX1 JX1)))))
    refine h0.mono le_rfl ?_
    calc (3/2 : ℝ) * (8 * (mu) * (8 * (mu) * (8 * (mu) * (8 * (cX * R) * (8 * (cX * R) * (cX * R)))))) = ((3/2 : ℝ) * 8 ^ 5 * (cX * cX * cX)) * (mu * mu * mu * R * R * R) := by ring
      _ ≤ ((3/2 : ℝ) * 8 ^ 5 * (cX * cX * cX)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * mu * mu * R * R * R = mu ^ 3 * R ^ 3 := by ring
          rw [e]; exact q3) (by positivity)
  have m14_2 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (3/2 : ℝ) * (mu * (mu * (mu * (X0 v * (X0 v * X0 v)))))) (((3/2 : ℝ) * 8 ^ 5 * (cX * cX * cX)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (mu * (mu * (X0 v * (X0 v * X0 v)))))) (3/2 : ℝ) (3/2 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) JX0 (jb_mul3 isOpen_ball (by positivity) (by positivity) JX0 JX0)))))
    refine h0.mono le_rfl ?_
    calc (3/2 : ℝ) * (8 * (mu) * (8 * (mu) * (8 * (mu) * (8 * (cX * R) * (8 * (cX * R) * (cX * R)))))) = ((3/2 : ℝ) * 8 ^ 5 * (cX * cX * cX)) * (mu * mu * mu * R * R * R) := by ring
      _ ≤ ((3/2 : ℝ) * 8 ^ 5 * (cX * cX * cX)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * mu * mu * R * R * R = mu ^ 3 * R ^ 3 := by ring
          rw [e]; exact q3) (by positivity)
  have m14_3 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (-5 : ℝ) * (mu * (mu * (mu * (mu * (s * (t v * (X0 v * (X1 v * X2 v))))))))) (((5 : ℝ) * 8 ^ 8 * (ct * cX * cX * cX)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (mu * (mu * (mu * (s * (t v * (X0 v * (X1 v * X2 v))))))))) (-5 : ℝ) (5 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Js (jb_mul3 isOpen_ball (by positivity) (by positivity) Jt (jb_mul3 isOpen_ball (by positivity) (by positivity) JX0 (jb_mul3 isOpen_ball (by positivity) (by positivity) JX1 JX2))))))))
    refine h0.mono le_rfl ?_
    calc (5 : ℝ) * (8 * (mu) * (8 * (mu) * (8 * (mu) * (8 * (mu) * (8 * (s) * (8 * (ct) * (8 * (cX * R) * (8 * (cX * R) * (cX * R))))))))) = ((5 : ℝ) * 8 ^ 8 * (ct * cX * cX * cX)) * (mu * mu * mu * mu * s * R * R * R) := by ring
      _ ≤ ((5 : ℝ) * 8 ^ 8 * (ct * cX * cX * cX)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * mu * mu * mu * s * R * R * R = mu ^ 4 * s * R ^ 3 := by ring
          rw [e]; exact q5) (by positivity)
  have m15_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (-1/16 : ℝ) * (mu * (mu * (X0 v * (X1 v * a0 v))))) (((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (mu * (X0 v * (X1 v * a0 v))))) (-1/16 : ℝ) (1/16 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) JX0 (jb_mul3 isOpen_ball (by positivity) (by positivity) JX1 Ja0))))
    refine h0.mono le_rfl ?_
    calc (1/16 : ℝ) * (8 * (mu) * (8 * (mu) * (8 * (cX * R) * (8 * (cX * R) * (ca))))) = ((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca)) * (mu * mu * R * R) := by ring
      _ ≤ ((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * mu * R * R = mu ^ 2 * R ^ 2 := by ring
          rw [e]; exact q2) (by positivity)
  have m15_1 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (3/32 : ℝ) * (mu * (mu * (X0 v * X0 v)))) (((3/32 : ℝ) * 8 ^ 3 * (cX * cX)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (mu * (X0 v * X0 v)))) (3/32 : ℝ) (3/32 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) JX0 JX0)))
    refine h0.mono le_rfl ?_
    calc (3/32 : ℝ) * (8 * (mu) * (8 * (mu) * (8 * (cX * R) * (cX * R)))) = ((3/32 : ℝ) * 8 ^ 3 * (cX * cX)) * (mu * mu * R * R) := by ring
      _ ≤ ((3/32 : ℝ) * 8 ^ 3 * (cX * cX)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * mu * R * R = mu ^ 2 * R ^ 2 := by ring
          rw [e]; exact q2) (by positivity)
  have m16_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (-1/16 : ℝ) * (mu * (mu * (X0 v * (X1 v * a1 v))))) (((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (mu * (X0 v * (X1 v * a1 v))))) (-1/16 : ℝ) (1/16 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) JX0 (jb_mul3 isOpen_ball (by positivity) (by positivity) JX1 Ja1))))
    refine h0.mono le_rfl ?_
    calc (1/16 : ℝ) * (8 * (mu) * (8 * (mu) * (8 * (cX * R) * (8 * (cX * R) * (ca))))) = ((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca)) * (mu * mu * R * R) := by ring
      _ ≤ ((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * mu * R * R = mu ^ 2 * R ^ 2 := by ring
          rw [e]; exact q2) (by positivity)
  have m17_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (-3/32 : ℝ) * (mu * (mu * (X0 v * X1 v)))) (((3/32 : ℝ) * 8 ^ 3 * (cX * cX)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (mu * (X0 v * X1 v)))) (-3/32 : ℝ) (3/32 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) JX0 JX1)))
    refine h0.mono le_rfl ?_
    calc (3/32 : ℝ) * (8 * (mu) * (8 * (mu) * (8 * (cX * R) * (cX * R)))) = ((3/32 : ℝ) * 8 ^ 3 * (cX * cX)) * (mu * mu * R * R) := by ring
      _ ≤ ((3/32 : ℝ) * 8 ^ 3 * (cX * cX)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * mu * R * R = mu ^ 2 * R ^ 2 := by ring
          rw [e]; exact q2) (by positivity)
  have m17_1 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (-1/16 : ℝ) * (mu * (mu * (X0 v * (X0 v * a0 v))))) (((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (mu * (X0 v * (X0 v * a0 v))))) (-1/16 : ℝ) (1/16 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) JX0 (jb_mul3 isOpen_ball (by positivity) (by positivity) JX0 Ja0))))
    refine h0.mono le_rfl ?_
    calc (1/16 : ℝ) * (8 * (mu) * (8 * (mu) * (8 * (cX * R) * (8 * (cX * R) * (ca))))) = ((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca)) * (mu * mu * R * R) := by ring
      _ ≤ ((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * mu * R * R = mu ^ 2 * R ^ 2 := by ring
          rw [e]; exact q2) (by positivity)
  have m17_2 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (5/16 : ℝ) * (mu * (mu * (mu * (s * (t v * (X2 v * X0 v))))))) (((5/16 : ℝ) * 8 ^ 6 * (ct * cX * cX)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (mu * (mu * (s * (t v * (X2 v * X0 v))))))) (5/16 : ℝ) (5/16 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Js (jb_mul3 isOpen_ball (by positivity) (by positivity) Jt (jb_mul3 isOpen_ball (by positivity) (by positivity) JX2 JX0))))))
    refine h0.mono le_rfl ?_
    calc (5/16 : ℝ) * (8 * (mu) * (8 * (mu) * (8 * (mu) * (8 * (s) * (8 * (ct) * (8 * (cX * R) * (cX * R))))))) = ((5/16 : ℝ) * 8 ^ 6 * (ct * cX * cX)) * (mu * mu * mu * s * R * R) := by ring
      _ ≤ ((5/16 : ℝ) * 8 ^ 6 * (ct * cX * cX)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * mu * mu * s * R * R = mu ^ 3 * s * R ^ 2 := by ring
          rw [e]; exact q6) (by positivity)
  have m18_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (-1/16 : ℝ) * (mu * (mu * (X0 v * (X0 v * a1 v))))) (((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (mu * (X0 v * (X0 v * a1 v))))) (-1/16 : ℝ) (1/16 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) JX0 (jb_mul3 isOpen_ball (by positivity) (by positivity) JX0 Ja1))))
    refine h0.mono le_rfl ?_
    calc (1/16 : ℝ) * (8 * (mu) * (8 * (mu) * (8 * (cX * R) * (8 * (cX * R) * (ca))))) = ((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca)) * (mu * mu * R * R) := by ring
      _ ≤ ((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * mu * R * R = mu ^ 2 * R ^ 2 := by ring
          rw [e]; exact q2) (by positivity)
  have m19_0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (-1/512 : ℝ) * (mu * (gs * (t0 v * a0 v)))) (((1/512 : ℝ) * 8 ^ 3 * (ctau * ca)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (gs * (t0 v * a0 v)))) (-1/512 : ℝ) (1/512 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jgs (jb_mul3 isOpen_ball (by positivity) (by positivity) Jt0 Ja0)))
    refine h0.mono le_rfl ?_
    calc (1/512 : ℝ) * (8 * (mu) * (8 * (gs) * (8 * (ctau) * (ca)))) = ((1/512 : ℝ) * 8 ^ 3 * (ctau * ca)) * (mu * gs) := by ring
      _ ≤ ((1/512 : ℝ) * 8 ^ 3 * (ctau * ca)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * gs = mu * gs := by ring
          rw [e]; exact q1) (by positivity)
  have m19_1 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (-1/512 : ℝ) * (mu * (gs * (t1 v * a1 v)))) (((1/512 : ℝ) * 8 ^ 3 * (ctau * ca)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (gs * (t1 v * a1 v)))) (-1/512 : ℝ) (1/512 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jgs (jb_mul3 isOpen_ball (by positivity) (by positivity) Jt1 Ja1)))
    refine h0.mono le_rfl ?_
    calc (1/512 : ℝ) * (8 * (mu) * (8 * (gs) * (8 * (ctau) * (ca)))) = ((1/512 : ℝ) * 8 ^ 3 * (ctau * ca)) * (mu * gs) := by ring
      _ ≤ ((1/512 : ℝ) * 8 ^ 3 * (ctau * ca)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * gs = mu * gs := by ring
          rw [e]; exact q1) (by positivity)
  have m19_2 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (-1/512 : ℝ) * (mu * (gs * (t2 v * a2 v)))) (((1/512 : ℝ) * 8 ^ 3 * (ctau * ca)) * Q) := by
    have h0 := jb_scale (f := fun v : E7 ↦ (mu * (gs * (t2 v * a2 v)))) (-1/512 : ℝ) (1/512 : ℝ) (by norm_num) (by positivity) (jb_mul3 isOpen_ball (by positivity) (by positivity) Jmu (jb_mul3 isOpen_ball (by positivity) (by positivity) Jgs (jb_mul3 isOpen_ball (by positivity) (by positivity) Jt2 Ja2)))
    refine h0.mono le_rfl ?_
    calc (1/512 : ℝ) * (8 * (mu) * (8 * (gs) * (8 * (ctau) * (ca)))) = ((1/512 : ℝ) * 8 ^ 3 * (ctau * ca)) * (mu * gs) := by ring
      _ ≤ ((1/512 : ℝ) * 8 ^ 3 * (ctau * ca)) * Q := mul_le_mul_of_nonneg_left (by
          have e : mu * gs = mu * gs := by ring
          rw [e]; exact q1) (by positivity)
  have c0 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (1/16) * (mu^2 * (X0 v) * (X1 v))) ((((1/16 : ℝ) * 8 ^ 3 * (cX * cX))) * Q) := by
    refine (m0_0).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s0 := (c0).smul_vec isOpen_ball (by positivity) (basis3 0 2 6)
  have c1 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (1/16) * (mu^2 * (X0 v)^2)) ((((1/16 : ℝ) * 8 ^ 3 * (cX * cX))) * Q) := by
    refine (m1_0).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s1 := (c1).smul_vec isOpen_ball (by positivity) (basis3 0 3 6)
  have c2 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ -(1/512) * (mu * gs * (t2 v))) ((((1/512 : ℝ) * 8 ^ 2 * (ctau))) * Q) := by
    refine (m2_0).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s2 := (c2).smul_vec isOpen_ball (by positivity) (basis3 0 4 5)
  have c3 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (1/512) * (mu * gs * (t1 v))) ((((1/512 : ℝ) * 8 ^ 2 * (ctau))) * Q) := by
    refine (m3_0).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s3 := (c3).smul_vec isOpen_ball (by positivity) (basis3 0 4 6)
  have c4 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ -(1/512) * (mu * gs * (t0 v))) ((((1/512 : ℝ) * 8 ^ 2 * (ctau))) * Q) := by
    refine (m4_0).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s4 := (c4).smul_vec isOpen_ball (by positivity) (basis3 0 5 6)
  have c5 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ 6 * (mu^2 * ((X1 v)^2 + (X0 v)^2))) ((((6 : ℝ) * 8 ^ 3 * (cX * cX)) + ((6 : ℝ) * 8 ^ 3 * (cX * cX))) * Q) := by
    refine ((m5_0.add isOpen_ball m5_1)).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s5 := (c5).smul_vec isOpen_ball (by positivity) (basis3 1 2 3)
  have c6 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ -(1/4) * (mu * gs * (t1 v))) ((((1/4 : ℝ) * 8 ^ 2 * (ctau))) * Q) := by
    refine (m6_0).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s6 := (c6).smul_vec isOpen_ball (by positivity) (basis3 1 2 4)
  have c7 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (1/4) * (mu * gs * (t0 v))) ((((1/4 : ℝ) * 8 ^ 2 * (ctau))) * Q) := by
    refine (m7_0).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s7 := (c7).smul_vec isOpen_ball (by positivity) (basis3 1 2 5)
  have c8 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ -(5/2) * (mu^3 * ((X0 v) * (X1 v) * (X2 v)))) ((((5/2 : ℝ) * 8 ^ 5 * (cX * cX * cX))) * Q) := by
    refine (m8_0).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s8 := (c8).smul_vec isOpen_ball (by positivity) (basis3 1 2 6)
  have c9 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ -(1/4) * (mu * gs * (t2 v))) ((((1/4 : ℝ) * 8 ^ 2 * (ctau))) * Q) := by
    refine (m9_0).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s9 := (c9).smul_vec isOpen_ball (by positivity) (basis3 1 3 4)
  have c10 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (1/4) * (mu * gs * (t0 v)) - (5/2) * (mu^3 * ((X2 v) * (X0 v)^2))) ((((1/4 : ℝ) * 8 ^ 2 * (ctau)) + ((5/2 : ℝ) * 8 ^ 5 * (cX * cX * cX))) * Q) := by
    refine ((m10_0.add isOpen_ball m10_1)).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s10 := (c10).smul_vec isOpen_ball (by positivity) (basis3 1 3 6)
  have c11 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ -(5/32) * (mu^2 * ((X2 v) * (X0 v)))) ((((5/32 : ℝ) * 8 ^ 3 * (cX * cX))) * Q) := by
    refine (m11_0).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s11 := (c11).smul_vec isOpen_ball (by positivity) (basis3 1 4 6)
  have c12 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ -(1/2) * (mu^2 * gs * s * (t v) * (t1 v))) ((((1/2 : ℝ) * 8 ^ 5 * (ct * ctau))) * Q) := by
    refine (m12_0).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s12 := (c12).smul_vec isOpen_ball (by positivity) (basis3 2 3 4)
  have c13 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ (1/4) * (mu * gs * (t2 v)) + (1/2) * (mu^2 * gs * s * (t v) * (t0 v))) ((((1/4 : ℝ) * 8 ^ 2 * (ctau)) + ((1/2 : ℝ) * 8 ^ 5 * (ct * ctau))) * Q) := by
    refine ((m13_0.add isOpen_ball m13_1)).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s13 := (c13).smul_vec isOpen_ball (by positivity) (basis3 2 3 5)
  have c14 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ -(1/4) * (mu * gs * (t1 v)) + (3/2) * (mu^3 * ((X0 v) * (X1 v)^2)) + (3/2) * (mu^3 * (X0 v)^3) - 5 * (mu^4 * s * (t v) * ((X0 v) * (X1 v) * (X2 v)))) ((((1/4 : ℝ) * 8 ^ 2 * (ctau)) + ((3/2 : ℝ) * 8 ^ 5 * (cX * cX * cX)) + ((3/2 : ℝ) * 8 ^ 5 * (cX * cX * cX)) + ((5 : ℝ) * 8 ^ 8 * (ct * cX * cX * cX))) * Q) := by
    refine ((((m14_0.add isOpen_ball m14_1).add isOpen_ball m14_2).add isOpen_ball m14_3)).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s14 := (c14).smul_vec isOpen_ball (by positivity) (basis3 2 3 6)
  have c15 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ -(1/16) * (mu^2 * ((X0 v) * (X1 v)) * (a0 v)) + (3/32) * (mu^2 * (X0 v)^2)) ((((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca)) + ((3/32 : ℝ) * 8 ^ 3 * (cX * cX))) * Q) := by
    refine ((m15_0.add isOpen_ball m15_1)).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s15 := (c15).smul_vec isOpen_ball (by positivity) (basis3 2 4 6)
  have c16 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ -(1/16) * (mu^2 * ((X0 v) * (X1 v)) * (a1 v))) ((((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca))) * Q) := by
    refine (m16_0).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s16 := (c16).smul_vec isOpen_ball (by positivity) (basis3 2 5 6)
  have c17 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ -(3/32) * (mu^2 * ((X0 v) * (X1 v))) - (1/16) * (mu^2 * (X0 v)^2 * (a0 v)) + (5/16) * (mu^3 * s * (t v) * ((X2 v) * (X0 v)))) ((((3/32 : ℝ) * 8 ^ 3 * (cX * cX)) + ((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca)) + ((5/16 : ℝ) * 8 ^ 6 * (ct * cX * cX))) * Q) := by
    refine (((m17_0.add isOpen_ball m17_1).add isOpen_ball m17_2)).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s17 := (c17).smul_vec isOpen_ball (by positivity) (basis3 3 4 6)
  have c18 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ -(1/16) * (mu^2 * (X0 v)^2 * (a1 v))) ((((1/16 : ℝ) * 8 ^ 4 * (cX * cX * ca))) * Q) := by
    refine (m18_0).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s18 := (c18).smul_vec isOpen_ball (by positivity) (basis3 3 5 6)
  have c19 : JB 3 (ball (0 : E7) 1) (fun v : E7 ↦ -(1/512) * (mu * gs * ((t0 v) * (a0 v) + (t1 v) * (a1 v) + (t2 v) * (a2 v)))) ((((1/512 : ℝ) * 8 ^ 3 * (ctau * ca)) + ((1/512 : ℝ) * 8 ^ 3 * (ctau * ca)) + ((1/512 : ℝ) * 8 ^ 3 * (ctau * ca))) * Q) := by
    refine (((m19_0.add isOpen_ball m19_1).add isOpen_ball m19_2)).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
    ring
  have s19 := (c19).smul_vec isOpen_ball (by positivity) (basis3 4 5 6)
  rw [← hQ]
  unfold CTres
  refine ((((((((((((((((((((s0.add isOpen_ball s1).add isOpen_ball s2).add isOpen_ball s3).add isOpen_ball s4).add isOpen_ball s5).add isOpen_ball s6).add isOpen_ball s7).add isOpen_ball s8).add isOpen_ball s9).add isOpen_ball s10).add isOpen_ball s11).add isOpen_ball s12).add isOpen_ball s13).add isOpen_ball s14).add isOpen_ball s15).add isOpen_ball s16).add isOpen_ball s17).add isOpen_ball s18).add isOpen_ball s19)).mono le_rfl (le_of_eq (by ring)) |>.congr isOpen_ball (fun v _ ↦ ?_)
  unfold ResF2
  rfl

end EGM9
end Approx
end EinsteinSmallDiameter
