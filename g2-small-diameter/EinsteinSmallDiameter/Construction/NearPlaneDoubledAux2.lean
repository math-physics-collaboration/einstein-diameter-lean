import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux1
import EinsteinSmallDiameter.Construction.Stabiliser

/-!
# Helpers for the near-plane charts, part 2: surjectivity of the Hopf map, moving a point to the base-plane tube,
phases on `ℂ²`
-/

open scoped ContDiff Manifold
open Topology
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel

namespace EinsteinSmallDiameter.Construction.PrequantumCert


theorem npd_xh_surj (x : Fin 3 → ℝ) : ∃ z : C2, xh z = x := by
  set t : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hs : 0 ≤ t + x 2 := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (t + x 2), sq_nonneg (t - x 2)]
  rcases hs.lt_or_eq with hpos | hzero
  · set a : ℝ := Real.sqrt ((t + x 2) / 2) with ha
    have ha0 : 0 < a := Real.sqrt_pos.2 (by linarith)
    have ha2 : a ^ 2 = (t + x 2) / 2 := Real.sq_sqrt (by linarith)
    refine ⟨(⟨a, 0⟩, ⟨x 0 / (2 * a), x 1 / (2 * a)⟩), ?_⟩
    ext i
    fin_cases i
    · simp [xh]
      field_simp
    · simp [xh]
      field_simp
    · simp [xh, Complex.normSq_apply]
      field_simp
      nlinarith [ha2, ht2]
  · have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hs2 : t = -x 2 := by linarith
    refine ⟨(0, ⟨Real.sqrt t, 0⟩), ?_⟩
    have : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
    ext i
    fin_cases i
    · simp [xh, h0]
    · simp [xh, h1]
    · simp [xh, Complex.normSq_apply]
      nlinarith [this]



/-- The base plane of family `F`. -/
def npdBase (F : Fam) : PlaneIdx := ⟨F, 0, 0, 0, by simp [Fam.par]⟩

theorem npd_toSet_eq (p : PlaneIdx) : ∃ a b c : ℤ, p.F.par a b c ∧ p.toSet = plane p.F a b c := by
  have hmem : (fun P : Set H => Phi p.F '' P) (plane Fam.F0 p.a p.b p.c) ∈
      {P | ∃ a b c : ℤ, p.F.par a b c ∧ P = plane p.F a b c} := by
    rw [← lem_planes_a p.F]
    exact ⟨_, ⟨p.a, p.b, p.c, p.par, rfl⟩, rfl⟩
  obtain ⟨a, b, c, hpar, hE⟩ := hmem
  exact ⟨a, b, c, hpar, hE⟩

theorem npd_plane_to_base {L2 L3 LT : ℝ} (h2 : 0 < L2) (h3 : 0 < L3) (hT : 0 < LT)
    (h2' : 4 * LT ≤ L2) (h3' : 4 * LT ≤ L3) (p : PlaneIdx) :
    ∃ π : Equiv.Perm H, π ∈ Pihat ∧ ∀ y, rPlane L2 L3 LT (npdBase p.F) (π y) = rPlane L2 L3 LT p y := by
  obtain ⟨a, b, c, hpar, hp⟩ := npd_toSet_eq p
  obtain ⟨a', b', c', hpar', hq⟩ := npd_toSet_eq (npdBase p.F)
  obtain ⟨γ, hγ, hL⟩ := lem_planes_d_transitive hpar hpar'
  have hπ : L γ ∈ Pihat := Pi_le_Pihat (GammaP_le_Pi (L_mem_GammaP hγ))
  refine ⟨L γ, hπ, fun y => ?_⟩
  obtain ⟨p', hp'⟩ := rPlane_Pihat (L2 := L2) (L3 := L3) (LT := LT) hπ p
  have hset : (L γ : H → H) '' p.toSet = (npdBase p.F).toSet := by rw [hp, hq]; exact hL
  -- a point of `p` with `r_p = 0`
  have hy0 : ∃ y0, rPlane L2 L3 LT p y0 = 0 := by
    refine ⟨Phi p.F ⟨0, 0, 0, p.a, p.b, p.c⟩, ?_⟩
    simp [rPlane, Xpl, XP]
  obtain ⟨y0, hy0⟩ := hy0
  have hy0' : y0 ∈ p.toSet := (rPlane_eq_zero_iff h2 h3 hT p y0).1 hy0
  have hb0 : L γ y0 ∈ (npdBase p.F).toSet := hset ▸ ⟨y0, hy0', rfl⟩
  have hbz : rPlane L2 L3 LT (npdBase p.F) (L γ y0) = 0 := (rPlane_eq_zero_iff h2 h3 hT _ _).2 hb0
  have hpz : rPlane L2 L3 LT p' (L γ y0) = 0 := by rw [hp', hy0]
  have heq : p' = npdBase p.F := by
    by_contra hne
    exact tubes_disjoint hT h2' h3' hne (L γ y0) (by rw [hpz]; linarith) (by rw [hbz]; linarith)
  rw [← hp' y, heq]


theorem npd_move (P : Params) (y : H) (hy : rmin P.L2 P.L3 P.LT y < P.r1) :
    ∃ (Fm : Fam) (π : Equiv.Perm H) (n X : E3), π ∈ Pihat ∧ π y = chartF P Fm n X ∧
      ‖X‖ = rmin P.L2 P.L3 P.LT y := by
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have hT := P.LT_pos
  obtain ⟨p0, hp0⟩ := exists_lt_of_ciInf_lt hy
  obtain ⟨π, hπ, hrad⟩ := npd_plane_to_base h2 h3 hT P.L2_ge P.L3_ge p0
  set w := π y with hw
  set z := (Phi p0.F)⁻¹ w with hz
  let n : E3 := WithLp.toLp 2 ![z.y1, z.y2, z.y3]
  let X : E3 := WithLp.toLp 2 ![P.L2 * z.y4, P.L3 * z.y5, P.LT * (z.y6 - z.y2 * z.y5 - z.y3 * z.y4)]
  have hch : chartF P p0.F n X = w := by
    have : prodChart (n 0) (n 1) (n 2) (X 0 / P.L2) (X 1 / P.L3) (X 2 / P.LT) = z := by
      ext <;> simp [prodChart, n, X] <;> field_simp <;> ring
    simp only [chartF, this, hz]
    simp
  have hXr : ‖X‖ = rPlane P.L2 P.L3 P.LT p0 y := by
    rw [← hrad y, ← npd_rPlane_chartF P p0.F n X, hch]; rfl
  have hlt : ‖X‖ < P.r1 := by rw [hXr]; exact hp0
  refine ⟨p0.F, π, n, X, hπ, hch.symm, ?_⟩
  rw [← npd_rmin_chartF P p0.F n X hlt, hch, hw]
  exact rmin_Pihat hπ y



theorem npd_phase_normSq (α : ℝ) : Complex.normSq (Complex.exp (α * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num

theorem npd_xh_phase (α : ℝ) (z : C2) : xh (Complex.exp (α * Complex.I) • z) = xh z := by
  have hu := npd_phase_normSq α
  ext i
  fin_cases i
  · simp [xh]
    linear_combination (z.1.re * z.2.re + z.1.im * z.2.im) * Real.cos_sq_add_sin_sq α
  · simp [xh]
    linear_combination (-(z.1.re * z.2.im) + z.1.im * z.2.re) * Real.cos_sq_add_sin_sq α
  · simp [xh, Complex.normSq_mul, hu]

theorem npd_sqNorm_phase (α : ℝ) (z : C2) : sqNorm (Complex.exp (α * Complex.I) • z) = sqNorm z := by
  simp [sqNorm, Complex.normSq_mul, npd_phase_normSq]

theorem npd_Xt_phase (α : ℝ) (z : C2) : Xt (Complex.exp (α * Complex.I) • z) = Xt z := by
  simp [Xt, npd_xh_phase]


/-- the real-linear map `z ↦ (a z₁ + b z₂, e z₁ + f z₂)` of `ℂ²`. -/
noncomputable def npdMat (a b e f : ℂ) : C2 →L[ℝ] C2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (a * z.1 + b * z.2, e * z.1 + f * z.2)
      map_add' := fun z w => by
        refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' := fun c z => by
        refine Prod.ext ?_ ?_ <;> simp <;> ring }

theorem npdMat_apply (a b e f : ℂ) (z : C2) : npdMat a b e f z = (a * z.1 + b * z.2, e * z.1 + f * z.2) := rfl

/-- Existence of the `SU(2)` lift `L` of `rho g`. -/
theorem npd_exists_L (g : coreGroup) : ∃ L : C2 →L[ℝ] C2, (∀ z, sqNorm (L z) = sqNorm z) ∧
    (∀ z, L (Complex.I • z) = Complex.I • L z) ∧ (∀ z, L (Jq z) = Jq (L z)) ∧
    (∀ z, xh (L z) = Matrix.mulVec ((rho g : SO3) : Matrix (Fin 3) (Fin 3) ℝ) (xh z)) := by
  have hrho : ((rho g : SO3) : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![s6 g.1, s4 g.1, s5 g.1] := rfl
  rcases Pi_signs g.2.1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · refine ⟨npdMat 1 0 0 1, ?_, ?_, ?_, ?_⟩
    · intro z; simp [npdMat_apply, sqNorm]
    · intro z; refine Prod.ext ?_ ?_ <;> simp [npdMat_apply]
    · intro z; simp [npdMat_apply]
    · intro z; ext i; rw [hrho, Matrix.mulVec_diagonal]
      fin_cases i <;> simp [npdMat_apply, a, b, c]
  · -- signs (-,+,-): diag(s6,s4,s5) = (-,-,+): axis 2
    refine ⟨npdMat Complex.I 0 0 (-Complex.I), ?_, ?_, ?_, ?_⟩
    · intro z; simp [npdMat_apply, sqNorm, Complex.normSq_mul]
    · intro z; refine Prod.ext ?_ ?_ <;> simp [npdMat_apply] <;> ring
    · intro z; refine Prod.ext ?_ ?_ <;> simp [npdMat_apply, Jq, EndModel.J]
    · intro z; ext i; rw [hrho, Matrix.mulVec_diagonal]
      fin_cases i <;> simp [npdMat_apply, a, b, c, xh, Complex.normSq_mul, Complex.mul_re, Complex.mul_im] <;> ring
  · -- (+,-,-): diag(-,+,-): axis 1
    refine ⟨npdMat 0 1 (-1) 0, ?_, ?_, ?_, ?_⟩
    · intro z; simp [npdMat_apply, sqNorm, add_comm]
    · intro z; refine Prod.ext ?_ ?_ <;> simp [npdMat_apply]
    · intro z; refine Prod.ext ?_ ?_ <;> simp [npdMat_apply, Jq, EndModel.J]
    · intro z; ext i; rw [hrho, Matrix.mulVec_diagonal]
      fin_cases i <;> simp [npdMat_apply, a, b, c, xh, Complex.normSq_mul, Complex.mul_re, Complex.mul_im] <;> ring
  · -- (-,-,+): diag(+,-,-): axis 0
    refine ⟨npdMat 0 Complex.I Complex.I 0, ?_, ?_, ?_, ?_⟩
    · intro z; simp [npdMat_apply, sqNorm, Complex.normSq_mul, add_comm]
    · intro z; refine Prod.ext ?_ ?_ <;> simp [npdMat_apply] <;> ring
    · intro z; refine Prod.ext ?_ ?_ <;> simp [npdMat_apply, Jq, EndModel.J]
    · intro z; ext i; rw [hrho, Matrix.mulVec_diagonal]
      fin_cases i <;> simp [npdMat_apply, a, b, c, xh, Complex.normSq_mul, Complex.mul_re, Complex.mul_im] <;> ring

end EinsteinSmallDiameter.Construction.PrequantumCert
