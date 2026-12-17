import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxKillSym
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvMClosed
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxJac

/-!
# Symbol bounds for the Taub–NUT model on the end (helper file for the C³ bounds of `φ₁`)

Weights (`SymB 3 T w`, `‖D^k f‖ ≤ C |z|^{w-k}`, `k ≤ 3`) of the coefficients in the real coordinates `z ∈ ℂ²`:
the closed form `Pc` of `g_TN` (`symB_Pc`, `w = 2`), the Taub–NUT triple `WTN j z (e_a) (e_b)` (`symB_WTN`, `w = 2`), the
coframe `jacTm` (`w = 1`, row `3` (= `θ`): `w = -1`), `V` (`w = 0`).
-/

open scoped ContDiff

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem SymB.mul {n : ℕ} {T : ℝ} (hT : 1 ≤ T) {w w1 w2 : ℤ} {f g : C2 → ℝ} (hf : SymB n T w1 f)
    (hg : SymB n T w2 g) (hw : w = w1 + w2) : SymB n T w (fun z => f z * g z) := by
  subst hw
  simpa using SymB.bil (n := n) hT (ContinuousLinearMap.mul ℝ ℝ) hf hg

theorem SymB.congr {n : ℕ} {T : ℝ} {w : ℤ} {f g : C2 → F} (hf : SymB n T w f)
    (h : ∀ z ∈ endU T, f z = g z) : SymB n T w g := by
  obtain ⟨h1, C, hC, h2⟩ := hf
  have hE : Set.EqOn f g (endU T) := h
  refine ⟨h1.congr (fun z hz => (h z hz).symm), C, hC, fun z hz k hk => ?_⟩
  rw [← iteratedFDerivWithin_congr hE hz]
  exact h2 z hz k hk

end

variable {T : ℝ}

theorem symB_ucoord (hT : 1 ≤ T) (i : Fin 4) : SymB 3 T 1 (fun z => ucoord i z) := by
  have := SymB.clm (n := 3) hT (ucoordCLM i)
  simpa only [ucoordCLM_apply] using this

theorem symB_sqNorm (hT : 1 ≤ T) : SymB 3 T 2 (fun z => sqNorm z) := by
  have e : (fun z => sqNorm z) = fun z => ∑ i : Fin 4, ucoord i z * ucoord i z :=
    funext fun z => by rw [sqNorm_eq_sum]; simp [sq]
  rw [e]
  exact SymB.sum hT _ (fun i _ => (symB_ucoord hT i).mul hT (symB_ucoord hT i) (by norm_num))

theorem symB_tm2 (hT : 1 ≤ T) : SymB 3 T 2 (fun z => sqNorm z - 2) :=
  (symB_sqNorm hT).sub hT ((SymB.const (n := 3) T (2:ℝ)).mono_w hT (by norm_num))

theorem symB_inv_sqNorm (hT : 1 ≤ T) : SymB 3 T (-2) (fun z => (sqNorm z)⁻¹) := by
  refine SymB.inv hT (symB_sqNorm hT) 1 one_pos (fun z hz => ?_)
  have h := rho_sq z
  rw [show (2:ℤ) = ((2:ℕ):ℤ) by norm_num, zpow_natCast, h]; simp

theorem symB_inv_tm2 (hT : 4 ≤ T) : SymB 3 T (-2) (fun z => (sqNorm z - 2)⁻¹) := by
  have hT1 : (1:ℝ) ≤ T := by linarith
  refine SymB.inv hT1 (symB_tm2 hT1) (1/2) (by norm_num) (fun z hz => ?_)
  have h := rho_sq z
  have hz' : T < sqNorm z := hz
  rw [show (2:ℤ) = ((2:ℕ):ℤ) by norm_num, zpow_natCast, h]; linarith

theorem symB_nv (hT : 1 ≤ T) (a : Fin 4) : SymB 3 T 1 (fun z => nv z a) := by
  fin_cases a
  · simpa [nv] using (symB_ucoord hT 1).neg hT
  · simpa [nv] using symB_ucoord hT 0
  · simpa [nv] using (symB_ucoord hT 3).neg hT
  · simpa [nv] using symB_ucoord hT 2

/-- The closed form `Pc` of the model metric has symbol entries of weight `2`. -/
theorem symB_Pc (hT : 4 ≤ T) (a b : Fin 4) : SymB 3 T 2 (fun z => Pc z a b) := by
  have hT1 : (1:ℝ) ≤ T := by linarith
  have h1 : SymB 3 T 2 (fun z => if a = b then 4 * (sqNorm z - 2) else 0) := by
    by_cases hab : a = b
    · simpa [hab] using (symB_tm2 hT1).smul_const hT1 4
    · simpa [hab] using (SymB.zero (F := ℝ) (n := 3) T 2)
  have h2 : SymB 3 T 0 (fun z => 8 / (sqNorm z - 2) - 4) := by
    have := ((symB_inv_tm2 hT).smul_const hT1 8).mono_w hT1 (show (-2:ℤ) ≤ 0 by norm_num)
    have h4 := (SymB.const (n := 3) T (4:ℝ))
    simpa [div_eq_mul_inv] using this.sub hT1 h4
  have h3 := (h2.mul hT1 (symB_nv hT1 a) (by norm_num : (1:ℤ) = 0 + 1)).mul hT1 (symB_nv hT1 b)
    (by norm_num : (2:ℤ) = 1 + 1)
  exact h1.add h3

/-- coefficient and coordinate index of the entry `(k, a)` of the coframe matrix `jacTm`. -/
def jcoef (k a : Fin 4) : ℝ × Fin 4 :=
  match k, a with
  | 0, 0 => (2, 2) | 0, 1 => (2, 3) | 0, 2 => (2, 0) | 0, 3 => (2, 1)
  | 1, 0 => (2, 3) | 1, 1 => (-2, 2) | 1, 2 => (-2, 1) | 1, 3 => (2, 0)
  | 2, 0 => (2, 0) | 2, 1 => (2, 1) | 2, 2 => (-2, 2) | 2, 3 => (-2, 3)
  | 3, 0 => (-4, 1) | 3, 1 => (4, 0) | 3, 2 => (-4, 3) | 3, 3 => (4, 2)

theorem jacTm_coef (z : C2) (hz : 0 < sqNorm z) (k a : Fin 4) :
    jacTm z k a = (jcoef k a).1 * ucoord (jcoef k a).2 z * (if k = 3 then (sqNorm z)⁻¹ else 1) := by
  have hs := sqNorm_eq z
  have h0 : sqNorm z ≠ 0 := hz.ne'
  rw [jacTm_eq]
  fin_cases k <;> fin_cases a <;> simp [jcoef, jacTx, ucoord, ← hs] <;> field_simp

theorem symB_jacTm (hT : 1 ≤ T) (k a : Fin 4) :
    SymB 3 T (if k = 3 then -1 else 1) (fun z => jacTm z k a) := by
  have hc : SymB 3 T 1 (fun z => (jcoef k a).1 * ucoord (jcoef k a).2 z) :=
    (symB_ucoord hT _).smul_const hT _
  by_cases hk : k = 3
  · have := hc.mul hT (symB_inv_sqNorm hT) (by norm_num : (-1:ℤ) = 1 + -2)
    simp only [hk, ite_true]
    refine this.congr (fun z hz => ?_)
    have hz0 : 0 < sqNorm z := by have : T < sqNorm z := hz; linarith
    rw [jacTm_coef z hz0]; simp [hk]
  · simp only [hk, ite_false]
    refine hc.congr (fun z hz => ?_)
    have hz0 : 0 < sqNorm z := by have : T < sqNorm z := hz; linarith
    rw [jacTm_coef z hz0]; simp [hk]

theorem symB_Vfun (hT : 1 ≤ T) : SymB 3 T 0 (fun z => Vfun z) := by
  have h := ((symB_inv_sqNorm hT).smul_const hT 2).mono_w hT (show (-2:ℤ) ≤ 0 by norm_num)
  have h1 := (SymB.const (n := 3) T (1:ℝ)).sub hT h
  refine h1.congr (fun z hz => ?_)
  simp [Vfun, div_eq_mul_inv]

theorem symB_WTNshape (hT : 1 ≤ T) {V m3a m3b pa pb qa qb ra rb : C2 → ℝ} (hV : SymB 3 T 0 V)
    (h3a : SymB 3 T (-1) m3a) (h3b : SymB 3 T (-1) m3b) (hpa : SymB 3 T 1 pa) (hpb : SymB 3 T 1 pb)
    (hqa : SymB 3 T 1 qa) (hqb : SymB 3 T 1 qb) (hra : SymB 3 T 1 ra) (hrb : SymB 3 T 1 rb) :
    SymB 3 T 2 (fun z => (m3a z * pb z - m3b z * pa z) - V z * (qa z * rb z - qb z * ra z)) := by
  have e1 := (h3a.mul hT hpb (by norm_num : (0:ℤ) = -1 + 1)).sub hT (h3b.mul hT hpa (by norm_num : (0:ℤ) = -1 + 1))
  have e2 := ((hqa.mul hT hrb (by norm_num : (2:ℤ) = 1 + 1)).sub hT (hqb.mul hT hra (by norm_num : (2:ℤ) = 1 + 1)))
  have e3 := hV.mul hT e2 (by norm_num : (2:ℤ) = 0 + 2)
  exact (e1.mono_w hT (by norm_num : (0:ℤ) ≤ 2)).sub hT e3

theorem symB_WTN (hT : 1 ≤ T) (j : Fin 3) (a b : Fin 4) :
    SymB 3 T 2 (fun z => WTN j z (basis a) (basis b)) := by
  have M3 : ∀ a, SymB 3 T (-1) (fun z => jacTm z 3 a) := fun a => by simpa using symB_jacTm hT 3 a
  have M : ∀ (k : Fin 4), k ≠ 3 → ∀ a, SymB 3 T 1 (fun z => jacTm z k a) := fun k hk a => by
    simpa [hk] using symB_jacTm hT k a
  have key : ∀ (j k l : Fin 4), j ≠ 3 → k ≠ 3 → l ≠ 3 →
      SymB 3 T 2 (fun z => (jacTm z 3 a * jacTm z j b - jacTm z 3 b * jacTm z j a) -
        Vfun z * (jacTm z k a * jacTm z l b - jacTm z k b * jacTm z l a)) := fun j k l hj hk hl =>
    symB_WTNshape hT (symB_Vfun hT) (M3 a) (M3 b) (M j hj a) (M j hj b) (M k hk a) (M k hk b) (M l hl a) (M l hl b)
  fin_cases j
  · exact (key 0 1 2 (by decide) (by decide) (by decide)).congr (fun z _ => by simp [WTN, jacTm])
  · exact (key 1 2 0 (by decide) (by decide) (by decide)).congr (fun z _ => by simp [WTN, jacTm])
  · exact (key 2 0 1 (by decide) (by decide) (by decide)).congr (fun z _ => by simp [WTN, jacTm])

end EinsteinSmallDiameter.Construction.AHEndAux
