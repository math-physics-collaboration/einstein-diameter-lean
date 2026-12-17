import EinsteinSmallDiameter.Existence.PairChartFactorAux5
import EinsteinSmallDiameter.Existence.ChartSystemFactor

/-!
# Pair factor, part 3: the explicit factor `Kw` and its intertwining with `T_F`

`kEnt w G j` is the matrix of the factor `K_w(e^j)` of `𝔻̂` at a positive form `w`, `G = g_w⁻¹`:
`(K v)_m = -1/2 w(e_m, g_j, g♯v) - δ_{mj} f`, `(K)_7 = -1/4 (G v)_j`, with `g_j = ∑_q G_jq e_q`.
`pb_KT`: for `w = F^*φ₀` and `G = F⁻¹F⁻ᵀ`: `K_w(e^j) ∘ T_F = T_F ∘ K₀(c^j)`, `c^j_l = (F⁻¹)_{jl}`.
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff RealInnerProductSpace
open Module exteriorPower TauCeti

namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

local notation "V8" => EuclideanSpace ℝ (Fin 8)

theorem pb_FmFi (F : E7 ≃L[ℝ] E7) (b l : Fin 7) :
    ∑ n, pbFm F b n * pbFi F n l = if b = l then 1 else 0 := by
  have h2 : F (∑ n, E7.coord n (F.symm (E7.e l)) • E7.e n) = E7.e l := by
    rw [← E7.eq_sum_e]; exact F.apply_symm_apply _
  have := congrArg (E7.coord b) h2
  simp only [map_sum, map_smul, smul_eq_mul, E7.coord_e] at this
  unfold pbFm pbFi
  rw [← this]
  exact Finset.sum_congr rfl (fun n _ => mul_comm _ _)

theorem pb_FiFm (F : E7 ≃L[ℝ] E7) (b l : Fin 7) :
    ∑ n, pbFi F b n * pbFm F n l = if b = l then 1 else 0 := by
  have h2 : F.symm (∑ n, E7.coord n (F (E7.e l)) • E7.e n) = E7.e l := by
    rw [← E7.eq_sum_e]; exact F.symm_apply_apply _
  have := congrArg (E7.coord b) h2
  simp only [map_sum, map_smul, smul_eq_mul, E7.coord_e] at this
  unfold pbFm pbFi
  rw [← this]
  exact Finset.sum_congr rfl (fun n _ => mul_comm _ _)

/-- `u_i = ∑_l (F⁻¹)_{il} e_l`. -/
noncomputable def pbUv (F : E7 ≃L[ℝ] E7) (i : Fin 7) : E7 := ∑ l, pbFi F i l • E7.e l

theorem pb_coord_U (F : E7 ≃L[ℝ] E7) (i l : Fin 7) : E7.coord l (pbUv F i) = pbFi F i l := by
  simp [pbUv, map_sum, E7.coord_e]

theorem pb_U_sum (F : E7 ≃L[ℝ] E7) (b : Fin 7) : ∑ n, pbFm F b n • pbUv F n = E7.e b := by
  apply E7.ext
  intro l
  simp only [map_sum, map_smul, smul_eq_mul, pb_coord_U, pb_FmFi, E7.coord_e]
  by_cases h : l = b
  · subst h; simp
  · simp [h, Ne.symm h]

/-- `G = F⁻¹ F⁻ᵀ`. -/
noncomputable def pbG (F : E7 ≃L[ℝ] E7) (i j : Fin 7) : ℝ := ∑ l, pbFi F i l * pbFi F j l

theorem pbG_eq_symGw (w : Alt 3) : pbG (frame w) = symGw w := by
  funext i j; rfl

noncomputable def pbgv (G : Fin 7 → Fin 7 → ℝ) (n : Fin 7) : E7 := ∑ q, G n q • E7.e q

theorem pb_F_gv (F : E7 ≃L[ℝ] E7) (j : Fin 7) : F (pbgv (pbG F) j) = pbUv F j := by
  have h : pbgv (pbG F) j = F.symm (pbUv F j) := by
    apply E7.ext
    intro k
    have e1 : E7.coord k (pbgv (pbG F) j) = pbG F j k := by simp [pbgv, map_sum, E7.coord_e]
    have e2 : E7.coord k (F.symm (pbUv F j)) = ∑ l, pbFi F j l * pbFi F k l := by
      simp [pbUv, map_sum, map_smul, pbFi]
    rw [e1, e2]; rfl
  rw [h]; exact F.apply_symm_apply _

theorem pb_alt1_sum (v : Alt 1) (a : Fin 7 → ℝ) (z : Fin 7 → E7) :
    v ![∑ n, a n • z n] = ∑ n, a n * v ![z n] := by
  obtain ⟨L, rfl⟩ := (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)).surjective v
  simp [ContinuousAlternatingMap.ofSubsingleton_apply_apply, map_sum, map_smul]

theorem pb_alt3_sum3 (w : Alt 3) (x y : E7) (a : Fin 7 → ℝ) (z : Fin 7 → E7) :
    w ![x, y, ∑ n, a n • z n] = ∑ n, a n * w ![x, y, z n] := by
  have h : ∀ z : E7, w ![x, y, z] = ((w.curryLeft x).curryLeft y) ![z] := by
    intro z
    rw [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
  simp only [h]
  exact pb_alt1_sum _ a z

theorem pb_alt3_sum2 (w : Alt 3) (x z : E7) (a : Fin 7 → ℝ) (y : Fin 7 → E7) :
    w ![x, ∑ n, a n • y n, z] = ∑ n, a n * w ![x, y n, z] := by
  have h : ∀ y : E7, w ![x, y, z] = ((w.curryLeft x).curryLeft y) ![z] := by
    intro y
    rw [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
  simp only [h, map_sum, map_smul, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]

theorem pb_w_expand (w : Alt 3) (x : E7) (a b : Fin 7 → ℝ) :
    w ![x, ∑ p, a p • E7.e p, ∑ q, b q • E7.e q] = ∑ p, ∑ q, a p * b q * w ![x, E7.e p, E7.e q] := by
  rw [pb_alt3_sum2]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pb_alt3_sum3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

theorem pb_phi_sum3 (x y : E7) (a : Fin 7 → ℝ) (z : Fin 7 → E7) :
    phi0 ![x, y, ∑ n, a n • z n] = ∑ n, a n * phi0 ![x, y, z n] := pb_alt3_sum3 phi0 x y a z

theorem pb_w_eval (F : E7 ≃L[ℝ] E7) (x y z : E7) :
    (pullAlt (F : E7 →L[ℝ] E7) stdPhi) ![x, y, z] = phi0 ![F x, F y, F z] := by
  rw [pullAlt_apply, stdPhi_eq_phi0]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The matrix of the factor `K_w(e^j)`. -/
noncomputable def kEnt (w : Alt 3) (G : Fin 7 → Fin 7 → ℝ) (j : Fin 7) (m n : Fin 8) : ℝ :=
  if hm : m.val < 7 then
    (if hn : n.val < 7 then -(1 / 2) * w ![E7.e ⟨m.val, hm⟩, pbgv G j, pbgv G ⟨n.val, hn⟩]
     else -(if (⟨m.val, hm⟩ : Fin 7) = j then 1 else 0))
  else (if hn : n.val < 7 then -(1 / 4) * G j ⟨n.val, hn⟩ else 0)

theorem kEnt_cc (w G j) (m n : Fin 7) :
    kEnt w G j (Fin.castSucc m) (Fin.castSucc n) = -(1 / 2) * w ![E7.e m, pbgv G j, pbgv G n] := by
  simp [kEnt]
theorem kEnt_cl (w G j) (m : Fin 7) :
    kEnt w G j (Fin.castSucc m) (Fin.last 7) = -(if m = j then 1 else 0) := by
  simp [kEnt]
theorem kEnt_lc (w G j) (n : Fin 7) :
    kEnt w G j (Fin.last 7) (Fin.castSucc n) = -(1 / 4) * G j n := by
  simp [kEnt]
theorem kEnt_ll (w G j) : kEnt w G j (Fin.last 7) (Fin.last 7) = 0 := by
  simp [kEnt]

theorem pbK0M_cc (c : Fin 7 → ℝ) (p b : Fin 7) :
    pbK0M c (Fin.castSucc p) (Fin.castSucc b) = -(1 / 2) * ∑ l, c l * (phiC p l b : ℝ) := by
  unfold pbK0M
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [dhatFactor, dhatFactor4]
  ring
theorem pbK0M_cl (c : Fin 7 → ℝ) (p : Fin 7) :
    pbK0M c (Fin.castSucc p) (Fin.last 7) = -c p := by
  unfold pbK0M
  have : ∀ l : Fin 7, c l * ((dhatFactor l (Fin.castSucc p) (Fin.last 7) : ℚ) : ℝ) =
      -(if l = p then c l else 0) := by
    intro l
    simp [dhatFactor, dhatFactor4, Fin.ext_iff, eq_comm]
    split_ifs <;> simp
  simp only [this, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
theorem pbK0M_lc (c : Fin 7 → ℝ) (b : Fin 7) :
    pbK0M c (Fin.last 7) (Fin.castSucc b) = -(1 / 4) * c b := by
  unfold pbK0M
  have : ∀ l : Fin 7, c l * ((dhatFactor l (Fin.last 7) (Fin.castSucc b) : ℚ) : ℝ) =
      -(1 / 4) * (if l = b then c l else 0) := by
    intro l
    simp [dhatFactor, dhatFactor4, Fin.ext_iff, eq_comm]
    split_ifs <;> simp <;> ring
  simp only [this, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
theorem pbK0M_ll (c : Fin 7 → ℝ) : pbK0M c (Fin.last 7) (Fin.last 7) = 0 := by
  simp [pbK0M, dhatFactor, dhatFactor4]

theorem pb_KT (F : E7 ≃L[ℝ] E7) (j : Fin 7) :
    (pbMat (kEnt (pullAlt (F : E7 →L[ℝ] E7) stdPhi) (pbG F) j)).comp (pbT F) =
      (pbT F).comp (pbMat (pbK0M (fun l => pbFi F j l))) := by
  unfold pbT
  rw [pbMat_comp, pbMat_comp]
  congr 1
  funext m b
  conv_lhs => rw [Fin.sum_univ_castSucc]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun m' => ?_) m <;> refine Fin.lastCases ?_ (fun b' => ?_) b
  · simp only [kEnt_ll, pbTM_ll, pbTM_cl, pbTM_lc, pbK0M_ll, zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero]
  · -- m = last, b = castSucc b'
    have key : ∑ n, pbG F j n * pbFm F b' n = pbFi F j b' := by
      calc ∑ n, pbG F j n * pbFm F b' n
          = ∑ l, pbFi F j l * ∑ n, pbFm F b' n * pbFi F n l := by
            simp only [pbG, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun n _ => ?_
            ring
        _ = pbFi F j b' := by simp [pb_FmFi]
    simp only [kEnt_lc, kEnt_ll, pbTM_cc, pbTM_lc, pbTM_ll, pbTM_cl, pbK0M_lc, zero_mul, add_zero,
      zero_add, one_mul, Finset.sum_const_zero]
    rw [← key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  · -- m = castSucc m', b = last
    have key : ∑ p, pbFm F p m' * pbFi F j p = if m' = j then 1 else 0 := by
      have := pb_FiFm F j m'
      rw [show (∑ p, pbFm F p m' * pbFi F j p) = ∑ p, pbFi F j p * pbFm F p m' from
        Finset.sum_congr rfl fun p _ => mul_comm _ _, this]
      by_cases h : m' = j
      · subst h; simp
      · simp [h, Ne.symm h]
    simp only [kEnt_cl, kEnt_cc, pbTM_cc, pbTM_cl, pbTM_ll, pbTM_lc, pbK0M_cl, pbK0M_ll, zero_mul,
      mul_zero, add_zero, one_mul, Finset.sum_const_zero, zero_add, mul_neg, Finset.sum_neg_distrib]
    rw [key]
    ring
  · -- m = castSucc m', b = castSucc b'
    have hW : ∀ n : Fin 7, (pullAlt (F : E7 →L[ℝ] E7) stdPhi)
        ![E7.e m', pbgv (pbG F) j, pbgv (pbG F) n] = phi0 ![F (E7.e m'), pbUv F j, pbUv F n] := by
      intro n
      rw [pb_w_eval, pb_F_gv, pb_F_gv]
    have hphi : phi0 ![F (E7.e m'), pbUv F j, E7.e b'] =
        ∑ i, ∑ l, pbFm F i m' * pbFi F j l * (phiC i l b' : ℝ) := by
      rw [phi0_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [pb_coord_U, E7.coord_e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        if_true, pbFm]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      ring
    have hL : ∑ n, -(1 / 2 : ℝ) * (pullAlt (F : E7 →L[ℝ] E7) stdPhi)
        ![E7.e m', pbgv (pbG F) j, pbgv (pbG F) n] * pbFm F b' n =
        -(1 / 2) * phi0 ![F (E7.e m'), pbUv F j, E7.e b'] := by
      rw [← pb_U_sum F b', pb_phi_sum3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hW]
      ring
    simp only [kEnt_cc, kEnt_cl, pbTM_cc, pbTM_cl, pbTM_lc, pbK0M_cc, pbK0M_lc, zero_mul, mul_zero,
      add_zero, Finset.sum_const_zero]
    rw [hL, hphi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring

end Existence
end EinsteinSmallDiameter
