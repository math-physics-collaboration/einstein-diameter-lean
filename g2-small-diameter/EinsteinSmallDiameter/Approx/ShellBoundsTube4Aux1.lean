import EinsteinSmallDiameter.Approx.ShellBoundsAux
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTubeAux4
import EinsteinSmallDiameter.Approx.ShellReduceAux7

/-!
# Aux1 of `ShellBoundsTube4`: flat Leibniz rule for `d(f R)` with jet bounds

`d(fR) = f dR + Lalt(f'.smulRight R)`; with the scalings `t⁻³ = t⁻¹·t⁻²` the second term is a bilinear expression in
`t⁻¹ f'` and `t⁻² R`, so `C³` of `d(fR)` needs only `C³` of `t⁻¹ f'` (four derivatives of `f`), `C³` of `t⁻² R`
and `C³` of `t⁻³ dR`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil ShellReduceAux ShellReduceAux7 ShellBoundsAux

theorem st4_sr_add_left (a a' : E7 →L[ℝ] ℝ) (R : Alt 2) :
    (a + a').smulRight R = a.smulRight R + a'.smulRight R := by
  ext v; simp [add_smul]

theorem st4_sr_smul_left (c : ℝ) (a : E7 →L[ℝ] ℝ) (R : Alt 2) :
    (c • a).smulRight R = c • a.smulRight R := by
  ext v; simp [mul_assoc]

theorem st4_sr_add_right (a : E7 →L[ℝ] ℝ) (R R' : Alt 2) :
    a.smulRight (R + R') = a.smulRight R + a.smulRight R' := by
  ext v; simp [smul_add]

theorem st4_sr_smul_right (c : ℝ) (a : E7 →L[ℝ] ℝ) (R : Alt 2) :
    a.smulRight (c • R) = c • a.smulRight R := by
  ext v; simp [smul_comm c]

/-- The bilinear map `(a, R) ↦ Lalt (a ⊗ R)` (built with `mkContinuous₂`: the nested operator space has no norm). -/
noncomputable def st4B : (E7 →L[ℝ] ℝ) →L[ℝ] Alt 2 →L[ℝ] Alt (2 + 1) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (a : E7 →L[ℝ] ℝ) (R : Alt 2) ↦ Lalt 2 (a.smulRight R))
      (fun a a' R ↦ by simp only [st4_sr_add_left, map_add])
      (fun c a R ↦ by simp only [st4_sr_smul_left, map_smul])
      (fun a R R' ↦ by simp only [st4_sr_add_right, map_add])
      (fun c a R ↦ by simp only [st4_sr_smul_right, map_smul])) 3
    (fun a R ↦ by
      show ‖Lalt 2 (a.smulRight R)‖ ≤ 3 * ‖a‖ * ‖R‖
      refine (Lalt_bound 2 _).trans ?_
      rw [ContinuousLinearMap.norm_smulRight_apply]
      push_cast
      nlinarith [norm_nonneg a, norm_nonneg R, mul_nonneg (norm_nonneg a) (norm_nonneg R)])

theorem st4B_apply (a : E7 →L[ℝ] ℝ) (R : Alt 2) : st4B a R = Lalt 2 (a.smulRight R) := rfl

theorem st4_dsmul_eq {f : E7 → ℝ} {R : E7 → Alt 2} {y : E7} (hf : DifferentiableAt ℝ f y)
    (hR : DifferentiableAt ℝ R y) :
    extDeriv (fun z ↦ f z • R z) y = f y • extDeriv R y + st4B (fderiv ℝ f y) (R y) := by
  have e : ∀ (g : E7 → Alt 2) (x : E7), extDeriv g x = Lalt 2 (fderiv ℝ g x) := fun g x ↦ rfl
  rw [e, e, st4B_apply, fderiv_fun_smul hf hR, map_add, map_smul]

/-- Generic bilinear jet bound (avoids the norm of the nested operator space at the instance). -/
theorem st4_bil_gen {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : V →L[ℝ] W →L[ℝ] Z) :
    ∃ cB : ℝ, 0 ≤ cB ∧ ∀ (f : E7 → V) (g : E7 → W) (c₁ c₂ : ℝ), 0 ≤ c₁ → 0 ≤ c₂ →
      JB 3 (ball (0 : E7) 1) f c₁ → JB 3 (ball (0 : E7) 1) g c₂ →
      JB 3 (ball (0 : E7) 1) (fun x ↦ B (f x) (g x)) (cB * c₁ * c₂) :=
  ⟨‖B‖ * 2 ^ 3, by positivity, fun f g c₁ c₂ h1 h2 hf hg ↦ by
    exact hf.bilin isOpen_ball h1 h2 B hg⟩

/-- The scaled `d(fR)` on the unit ball. -/
theorem st4_dcut_bound : ∃ cB : ℝ, 0 ≤ cB ∧ ∀ {f : E7 → ℝ} {R : E7 → Alt 2} {t cf c1 b0 b1 : ℝ}, 0 < t → 0 ≤ cf →
    0 ≤ c1 → 0 ≤ b0 → 0 ≤ b1 →
    JB 3 (ball (0 : E7) 1) f cf → JB 3 (ball (0 : E7) 1) (fun y ↦ t⁻¹ • fderiv ℝ f y) c1 →
    ContDiffOn ℝ 3 (fun y ↦ t⁻¹ ^ 2 • R y) (ball 0 1) →
    holderENormOn 3 0 (ball 0 1) (fun y ↦ t⁻¹ ^ 2 • R y) ≤ ENNReal.ofReal b0 →
    ContDiffOn ℝ 3 (fun y ↦ t⁻¹ ^ 3 • extDeriv R y) (ball 0 1) →
    holderENormOn 3 0 (ball 0 1) (fun y ↦ t⁻¹ ^ 3 • extDeriv R y) ≤ ENNReal.ofReal b1 →
    ContDiffOn ℝ 3 (fun y ↦ t⁻¹ ^ 3 • extDeriv (fun z ↦ f z • R z) y) (ball 0 1) ∧
    holderENormOn 3 0 (ball 0 1) (fun y ↦ t⁻¹ ^ 3 • extDeriv (fun z ↦ f z • R z) y) ≤
      ENNReal.ofReal ((3 + 3) * ((3 + 3) * (2 ^ 3 * cf * b1) + (3 + 3) * (cB * c1 * b0))) := by
  obtain ⟨cB, hcB, hbil'⟩ := st4_bil_gen st4B
  refine ⟨cB, hcB, fun {f R t cf c1 b0 b1} ht hcf hc1 hb0 hb1 hf hf1 hRcd hR hdRcd hdR ↦ ?_⟩
  have hRs : JB 3 (ball (0 : E7) 1) (fun y ↦ t⁻¹ ^ 2 • R y) b0 := jb_of_holder_gen hb0 hRcd hR
  have hbil := hbil' _ _ c1 b0 hc1 hb0 hf1 hRs
  have e1 : ∀ y ∈ ball (0 : E7) 1, t⁻¹ ^ 3 • extDeriv (fun z ↦ f z • R z) y =
      f y • (t⁻¹ ^ 3 • extDeriv R y) + st4B (t⁻¹ • fderiv ℝ f y) (t⁻¹ ^ 2 • R y) := by
    intro y hy
    have hyo : ball (0 : E7) 1 ∈ nhds y := isOpen_ball.mem_nhds hy
    have hfd : DifferentiableAt ℝ f y := (hf.1.contDiffAt hyo).differentiableAt (by simp)
    have hRd : DifferentiableAt ℝ R y := by
      have h2 : ContDiffOn ℝ 3 R (ball 0 1) := by
        have := hRcd.const_smul (t ^ 2)
        refine this.congr fun z _ ↦ ?_
        simp only [smul_smul]
        rw [← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, one_smul]
      exact (h2.contDiffAt hyo).differentiableAt (by simp)
    rw [st4_dsmul_eq hfd hRd]
    simp only [map_smul, smul_add, smul_smul]
    have : t⁻¹ ^ 3 * f y = f y * t⁻¹ ^ 3 := mul_comm _ _
    have h3 : t⁻¹ ^ 3 = t⁻¹ ^ 2 * t⁻¹ := by ring
    rw [this, h3]
    congr 1
    exact (smul_smul _ _ _).symm
  have hA : ContDiffOn ℝ 3 (fun y ↦ f y • (t⁻¹ ^ 3 • extDeriv R y)) (ball 0 1) := hf.1.smul hdRcd
  have hAh := sbluC_holder_mul (j := 3) (f := f) (g := fun y ↦ t⁻¹ ^ 3 • extDeriv R y) hcf hb1 hf.1
    (fun i hi x hx ↦ hf.2 i hi x hx) hdRcd hdR
  have hBh := holder_of_jets (j := 3) (s := ball (0 : E7) 1)
    (f := fun y ↦ st4B (t⁻¹ • fderiv ℝ f y) (t⁻¹ ^ 2 • R y)) (B := cB * c1 * b0)
    (by positivity) hbil.2
  have hsum := sbluC_holder_add (j := 3) (by positivity) (by positivity) hA hbil.1 hAh hBh
  refine ⟨(hA.add hbil.1).congr fun y hy ↦ e1 y hy, ?_⟩
  rw [holderENormOn_congr_open 3 0 isOpen_ball e1]
  exact hsum

end Approx
end EinsteinSmallDiameter
