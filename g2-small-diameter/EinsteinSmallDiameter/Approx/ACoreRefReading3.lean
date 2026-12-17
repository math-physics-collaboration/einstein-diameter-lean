import EinsteinSmallDiameter.Approx.ACoreRefReading2
import EinsteinSmallDiameter.Approx.CFBound

/-!
# ACoreRefReading3: frame-derivative bounds of `a_F(n₀·u)` in the left-invariant frame of `N` (U3)

`Ã(t) = c_F(Φ_F(ι̂ t)) − 1`, `ι̂ t = n₀·(sΛ⁻¹t)` (`iotaT`). The fields `Ztan` (`∂₁`, `∂₂`, `∂₃ + c t² ∂₁`, `c = sL_T/(L₂L₃)`) are
intertwined by `ι̂` with `s·` the left-invariant fields of `N` and by `Φ_F` with `± s E_{π a}` (`dLamF_frame`), whence
`frame_bound_Atilde`: `|D_l Ã(t)| ≤ (4s/L_T)^{|l|}·C ε log(1/ε)` uniformly in the centre `n₀` and `t`
(`bt_cF_bound'`/`cfb_cF_dbound` at the base plane, which has distance `≥ L_T/4` from the planes of the other families).
-/

open scoped ContDiff
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace ACoreRR

open Construction Existence Nil Curv Curv.CS Curv.CD BulkTorsion

/-- `c_F` is smooth near `y` as soon as `y` has distance `≥ ρ > 0` to the planes of the other families. -/
theorem cF_openSmooth (P : Params) (h23 : P.L2 = P.L3) (F : Fam) (y : H) (ρ : ℝ) (hρ : 0 < ρ)
    (hpl : ∀ p : PlaneIdx, p.F ≠ F → ρ ≤ rPlane P.L2 P.L3 P.LT p y) :
    ∃ V : Set E6, IsOpen V ∧ toE6 y ∈ V ∧
      ∀ w ∈ V, ContDiffAt ℝ ∞ (fun w : E6 => cF P F (toE6.symm w) - 1) w := by
  classical
  set s : Finset Fam := ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam).erase F with hs
  have hex : ∀ F' : Fam, ∃ V : Set E6, IsOpen V ∧ (F' ∈ s → toE6 y ∈ V ∧
      ∀ w ∈ V, ContDiffAt ℝ ∞ (fun w : E6 => hF P F' (toE6.symm w)) w) := by
    intro F'
    by_cases h : F' ∈ s
    · obtain ⟨V, hVo, hzV, hVs⟩ := hF_openSmooth P h23 F' y ρ hρ
        (fun p hp => hpl p (by rw [hp]; exact (Finset.mem_erase.1 h).1))
      exact ⟨V, hVo, fun _ => ⟨hzV, hVs⟩⟩
    · exact ⟨Set.univ, isOpen_univ, fun h' => absurd h' h⟩
  choose V hVo hV using hex
  refine ⟨⋂ F' ∈ s, V F', isOpen_biInter_finset (fun F' _ => hVo F'), ?_, ?_⟩
  · simp only [Set.mem_iInter]
    exact fun F' hF' => (hV F' hF').1
  · intro w hw
    have : (fun w : E6 => cF P F (toE6.symm w) - 1) = fun w => ∑ F' ∈ s, hF P F' (toE6.symm w) := by
      funext w; simp [cF, hs]
    rw [this]
    refine ContDiffAt.sum fun F' hF' => (hV F' hF').2 w ?_
    simp only [Set.mem_iInter] at hw
    exact hw F' hF'

/-- The base plane of `F` has distance `≥ L_T/4` from every plane of another family. -/
theorem rPlane_base_ge (P : Params) (F : Fam) (n : E3) (p : PlaneIdx) (hp : p.F ≠ F) :
    P.LT / 4 ≤ rPlane P.L2 P.L3 P.LT p (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩) := by
  by_contra h
  push_neg at h
  have hq : rPlane P.L2 P.L3 P.LT ⟨F, 0, 0, 0, by simp [Fam.par]⟩ (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩) = 0 :=
    (rPlane_eq_zero_iff P.L2_pos P.L3_pos P.LT_pos _ _).2 ⟨_, ⟨rfl, rfl, rfl⟩, rfl⟩
  have hLT := P.LT_pos
  exact tubes_disjoint P.LT_pos P.L2_ge P.L3_ge (p := p) (q := ⟨F, 0, 0, 0, by simp [Fam.par]⟩)
    (fun h' => hp (congrArg PlaneIdx.F h')) _ h (by rw [hq]; linarith)

/-- Iterated derivative along `κ a • Xf P (σ a)`. -/
theorem DopG_smulXf (P : Params) (κ : Fin 3 → ℝ) (σ : Fin 3 → Fin 6) {V : Set E6} (hV : IsOpen V)
    (g : E6 → ℝ) (hg : ∀ c ∈ V, ContDiffAt ℝ ∞ g c) :
    ∀ l : List (Fin 3), ∀ c ∈ V,
      DopG (fun a z => κ a • Xf P (σ a) z) l g c = (l.map κ).prod * DIter P (l.map σ) g c := by
  intro l
  induction l with
  | nil => intro c _; simp [DopG, DIter]
  | cons a l ih =>
    intro c hc
    have hev : DopG (fun a z => κ a • Xf P (σ a) z) l g =ᶠ[nhds c]
        fun w => (l.map κ).prod * DIter P (l.map σ) g w :=
      Filter.eventually_of_mem (hV.mem_nhds hc) (fun w hw => ih w hw)
    have hd : DifferentiableAt ℝ (DIter P (l.map σ) g) c :=
      (DIter_contDiffAt P g hg _ c hc).differentiableAt (by simp)
    show fderiv ℝ (DopG (fun a z => κ a • Xf P (σ a) z) l g) c (κ a • Xf P (σ a) c) = _
    rw [hev.fderiv_eq, fderiv_const_mul hd]
    simp only [List.map_cons, List.prod_cons, DIter, ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul]
    ring

/-- The fields of the `t`-space: `∂₁, ∂₂, ∂₃ + c t² ∂₁`. -/
noncomputable def Ztan (P : Params) (s : ℝ) : Fin 3 → E3 → E3
  | 0 => fun _ => EuclideanSpace.single 0 1
  | 1 => fun _ => EuclideanSpace.single 1 1
  | 2 => fun t => EuclideanSpace.single 2 1 + (s * P.LT / (P.L2 * P.L3) * t 1) • EuclideanSpace.single 0 1

theorem contDiff_Ztan (P : Params) (s : ℝ) (a : Fin 3) : ContDiff ℝ ∞ (Ztan P s a) := by
  fin_cases a
  · exact contDiff_const
  · exact contDiff_const
  · show ContDiff ℝ ∞ (fun t : E3 => EuclideanSpace.single 2 1 + (s * P.LT / (P.L2 * P.L3) * t 1) • EuclideanSpace.single 0 1)
    exact contDiff_const.add ((contDiff_const.mul (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff).smul contDiff_const)

/-- `t ↦ n₀·(sΛ⁻¹ t)`. -/
noncomputable def iotaT (P : Params) (n₀ : E3) (s : ℝ) (t : E3) : E3 := n₀ + nMulL n₀ (lamScale P s t)

theorem contDiff_iotaT (P : Params) (n₀ : E3) (s : ℝ) : ContDiff ℝ ∞ (iotaT P n₀ s) :=
  contDiff_const.add ((nMulL n₀).comp (lamScale P s)).contDiff

theorem fderiv_iotaT (P : Params) (n₀ : E3) (s : ℝ) (t v : E3) :
    fderiv ℝ (iotaT P n₀ s) t v = nMulL n₀ (lamScale P s v) := by
  have : HasFDerivAt (iotaT P n₀ s) ((nMulL n₀).comp (lamScale P s)) t :=
    (((nMulL n₀).comp (lamScale P s)).hasFDerivAt).const_add n₀
  rw [this.fderiv]
  rfl

theorem Ztan_wN (P : Params) (n₀ : E3) (s : ℝ) (t : E3) (a : Fin 3) :
    nMulL n₀ (lamScale P s (Ztan P s a t)) = wN P s (iotaT P n₀ s t) a := by
  have hT := P.LT_pos.ne'
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  ext i
  fin_cases a <;> fin_cases i <;>
    simp [Ztan, wN, nMulL, lamScale, iotaT] <;> field_simp <;> ring

/-- The base-plane map of `t`-space. -/
noncomputable def LamT (P : Params) (F : Fam) (n₀ : E3) (s : ℝ) : E3 → E6 := LamF F ∘ iotaT P n₀ s

theorem LamT_frame (P : Params) (F : Fam) (n₀ : E3) (s : ℝ) (a : Fin 3) (t : E3) :
    fderiv ℝ (LamT P F n₀ s) t (Ztan P s a t) = (s * sgF F a) • Xf P (pmF F a) (LamT P F n₀ s t) := by
  have hd1 : DifferentiableAt ℝ (LamF F) (iotaT P n₀ s t) :=
    ((contDiff_LamF F).differentiable (by simp)) _
  have hd2 : DifferentiableAt ℝ (iotaT P n₀ s) t := ((contDiff_iotaT P n₀ s).differentiable (by simp)) t
  unfold LamT
  rw [fderiv_comp t hd1 hd2]
  show fderiv ℝ (LamF F) (iotaT P n₀ s t) (fderiv ℝ (iotaT P n₀ s) t (Ztan P s a t)) = _
  rw [fderiv_iotaT, Ztan_wN, dLamF_frame]
  rfl

/-- `Ã`: `a_F(n₀·(sΛ⁻¹ t))`. -/
noncomputable def Atil (P : Params) (F : Fam) (n₀ : E3) (s : ℝ) (t : E3) : ℝ :=
  cF P F (Phi F ⟨(iotaT P n₀ s t) 0, (iotaT P n₀ s t) 1, (iotaT P n₀ s t) 2, 0, 0, 0⟩) - 1

theorem Atil_eq (P : Params) (F : Fam) (n₀ : E3) (s : ℝ) :
    Atil P F n₀ s = (fun w : E6 => cF P F (toE6.symm w) - 1) ∘ LamT P F n₀ s := by
  funext t
  simp [Atil, LamT, LamF]

theorem contDiff_Atil (P : Params) (h23 : P.L2 = P.L3) (F : Fam) (n₀ : E3) (s : ℝ) :
    ContDiff ℝ ∞ (Atil P F n₀ s) := by
  have h := (cF_base_smooth P h23 F).comp (contDiff_iotaT P n₀ s)
  have h' : ContDiff ℝ ∞ (fun t => cF P F (Phi F ⟨(iotaT P n₀ s t) 0, (iotaT P n₀ s t) 1, (iotaT P n₀ s t) 2, 0, 0, 0⟩)) := h
  exact h'.sub contDiff_const

theorem abs_prod_kappa (s : ℝ) (hs : 0 ≤ s) (F : Fam) :
    ∀ l : List (Fin 3), |(l.map (fun a => s * sgF F a)).prod| = s ^ l.length := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, abs_mul, ih, abs_sgF, mul_one,
      abs_of_nonneg hs, pow_succ]
    ring

/-- **Frame-derivative bound** of `Ã`, uniform in `n₀`, `t`. -/
theorem frame_bound_Atilde : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (F : Fam) (n₀ : E3) (s : ℝ), 0 ≤ s → ∀ (t : E3)
    (l : List (Fin 3)), l.length ≤ 3 →
    |DopG (Ztan P s) l (Atil P F n₀ s) t| ≤
      (4 * s / P.LT) ^ l.length * (C * (Scales.ε P * Real.log (1 / Scales.ε P))) := by
  obtain ⟨C, hC0, hC⟩ := cfb_cF_dbound
  refine ⟨C, hC0, fun P h23 hgs F n₀ s hs t l hl ↦ ?_⟩
  have hLT := P.LT_pos
  set n := iotaT P n₀ s t with hn
  set y : H := Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩ with hy
  have hρ : 0 < P.LT / 4 := by positivity
  obtain ⟨V, hVo, hzV, hVs⟩ := cF_openSmooth P h23 F y (P.LT / 4) hρ
    (fun p hp => rPlane_base_ge P F n p hp)
  have hΛt : LamT P F n₀ s t = toE6 y := rfl
  have hint := DopG_comp_intertwine (Ztan P s)
    (fun a z => (s * sgF F a) • Xf P (pmF F a) z)
    (fun a => by
      unfold Xf
      exact (contDiff_const (c := s * sgF F a)).smul (contDiff_frameVec P (pmF F a)))
    (LamT P F n₀ s) ((contDiff_LamF F).comp (contDiff_iotaT P n₀ s))
    (fun a z => LamT_frame P F n₀ s a z) hVo (fun w : E6 => cF P F (toE6.symm w) - 1) hVs l t
    (by rw [hΛt]; exact hzV)
  rw [Atil_eq, hint, hΛt]
  rw [DopG_smulXf P (fun a => s * sgF F a) (pmF F) hVo _ hVs l (toE6 y) hzV]
  have e := efdIter_eq_DIter P (l.map (pmF F)) (fun y' => cF P F y' - 1) (toE6 y)
  rw [Equiv.symm_apply_apply] at e
  have hlen : (l.map (pmF F)).length ≤ 3 := by simpa using hl
  have hb := hC P h23 hgs F y (l.map (pmF F)) hlen (P.LT / 4) (by linarith) ((by linarith [lb_ge_LT P]))
    (fun p hp => rPlane_base_ge P F n p hp)
  have e' : DIter P (l.map (pmF F)) (fun w : E6 => cF P F (toE6.symm w) - 1) (toE6 y) =
      efdIter P (l.map (pmF F)) (fun y' => cF P F y' - 1) y := e.symm
  rw [e', abs_mul, abs_prod_kappa s hs F l]
  rw [Real.norm_eq_abs] at hb
  have hlen' : (l.map (pmF F)).length = l.length := by simp
  rw [hlen'] at hb
  have h4 : (P.LT / 4)⁻¹ = 4 / P.LT := by field_simp
  rw [h4] at hb
  calc s ^ l.length * |efdIter P (l.map (pmF F)) (fun y' => cF P F y' - 1) y|
      ≤ s ^ l.length * (C * (Scales.ε P * Real.log (1 / Scales.ε P)) * (4 / P.LT) ^ l.length) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg hs _)
    _ = (4 * s / P.LT) ^ l.length * (C * (Scales.ε P * Real.log (1 / Scales.ε P))) := by
        rw [show 4 * s / P.LT = s * (4 / P.LT) by ring, mul_pow]; ring

end ACoreRR
end Approx
end EinsteinSmallDiameter
