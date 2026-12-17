import EinsteinSmallDiameter.Approx.ExtGammaMatchAux2

/-!
# `ExtGammaMatchAux3`: the frame dual to `(dx₀, dx₁, dx₂, θ)` and `d` of the covector fields

* `Fv p z` : the frame `F_p` (`dx_m(F_p) = δ_{mp}`, `θ(F_p) = δ_{p3}`; `frame_dx`, `frame_th`, `frame_indep`);
* `dXi`, `dIW`: the derivatives of `ξ_k^♭` and `ι_{ξ_a}W_b` along a vector;
* closed forms of the atoms at the frame: `drr_frame`, `Nth_zF`, `Nth_FF`, `dx_FF` (everything is a rational function of
  `x = x(z)` and `|z|²`), `xh_sq` (`|x| = |z|²`), `pow_x2` (elimination of `x₂²`).
These feed the eight scalar identities `trip_j_pqs` of `ExtGammaMatchAux4/5/6/7` (`d β_j = a_j − a_{j+1}` on the sorted
triples of the frame).
-/

open scoped ContDiff ComplexConjugate
namespace EinsteinSmallDiameter
namespace Approx
namespace ExtGammaMatch
open Construction Nil AHEndModel EndDefs AHEndAux

theorem fd_sqm2 (z u : C2) : fderiv ℝ (fun y : C2 => sqNorm y - 2) z u = drr z u := by
  rw [fderiv_fun_sub (hd_sq z) (differentiableAt_const _)]
  simp only [ContinuousLinearMap.sub_apply, fd_sq, fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, sub_zero]

/-- the frame dual to the coframe `(dx₀, dx₁, dx₂, θ)` -/
noncomputable def Fv (p : Fin 4) (z : C2) : C2 :=
  match p with
  | 0 => (1 / (2 * sqNorm z)) • (z.2, z.1)
  | 1 => (1 / (2 * sqNorm z)) • (-(Complex.I * z.2), Complex.I * z.1)
  | 2 => (1 / (2 * sqNorm z)) • (z.1, -z.2)
  | 3 => (1 / 4 : ℝ) • (Complex.I * z.1, Complex.I * z.2)

theorem frame_dx (m : Fin 3) (p : Fin 4) (z : C2) (hz : sqNorm z ≠ 0) :
    dx m z (Fv p z) = if (m : ℕ) = p then 1 else 0 := by
  have hs' : sqNorm z = z.1.re ^ 2 + z.1.im ^ 2 + z.2.re ^ 2 + z.2.im ^ 2 := AHEndAux.sqNorm_eq z
  fin_cases m <;> fin_cases p <;>
  · simp [Fv, dx0_c, dx1_c, dx2_c, c1, c2, c3, c4]
    first | done | ring1 | (left; ring1) | (field_simp; linarith [hs'])

theorem frame_th (p : Fin 4) (z : C2) (hz : sqNorm z ≠ 0) :
    theta z (Fv p z) = if p = 3 then 1 else 0 := by
  have hs' : sqNorm z = z.1.re ^ 2 + z.1.im ^ 2 + z.2.re ^ 2 + z.2.im ^ 2 := AHEndAux.sqNorm_eq z
  fin_cases p <;>
  · simp [Fv, theta_c, c1, c2, c3, c4]
    first | done | ring1 | (left; ring1) | (field_simp; linarith [hs'])

theorem sum_perm3' (F : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • F (σ 0) (σ 1) (σ 2) =
      F 0 1 2 - F 0 2 1 - F 1 0 2 + F 1 2 0 + F 2 0 1 - F 2 1 0 := by
  have h : ∀ σ : Equiv.Perm (Fin 3), F (σ 0) (σ 1) (σ 2) =
      F (σ 0) (σ (Fin.succ 0)) (σ (Fin.succ (Fin.succ 0))) := fun _ => rfl
  simp only [h]
  simp only [Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Equiv.toEmbedding_apply, Equiv.Perm.decomposeFin.symm_sign,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp (config := {decide := true}) [Equiv.swap_apply_def]
  ring

theorem alt2_swap' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : E [⋀^Fin 2]→L[ℝ] ℝ) (x y : E) :
    b ![y, x] = - b ![x, y] := by
  have h := b.toAlternatingMap.map_swap ![x, y] (i := 0) (j := 1) (by decide)
  have e : (![x, y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y, x] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  exact h

theorem wedge12_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : E [⋀^Fin 1]→L[ℝ] ℝ)
    (b : E [⋀^Fin 2]→L[ℝ] ℝ) (u v w : E) :
    (ContinuousAlternatingMap.wedge a b : E [⋀^Fin 3]→L[ℝ] ℝ) ![u, v, w] = a ![u] * b ![v, w]
      - a ![v] * b ![u, w] + a ![w] * b ![u, v] := by
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply]
  have h1 : ∀ σ : Equiv.Perm (Fin (1 + 2)), (fun i : Fin 1 => ![u, v, w] (σ (Fin.castAdd 2 i))) = ![![u, v, w] (σ 0)] := by
    intro σ; funext i; fin_cases i; rfl
  have h2 : ∀ σ : Equiv.Perm (Fin (1 + 2)),
      (fun j : Fin 2 => ![u, v, w] (σ (Fin.natAdd 1 j))) = ![![u, v, w] (σ 1), ![u, v, w] (σ 2)] := by
    intro σ; funext j; fin_cases j <;> rfl
  simp only [h1, h2, ContinuousLinearMap.mul_apply', Units.smul_def]
  have := sum_perm3' (fun i j k => a ![![u, v, w] i] * b ![![u, v, w] j, ![u, v, w] k])
  rw [this]
  have e1 := alt2_swap' b v w
  have e2 := alt2_swap' b u w
  have e3 := alt2_swap' b u v
  simp only [Nat.factorial, smul_eq_mul]
  simp
  rw [e1, e2, e3]
  norm_num
  ring

theorem frame_indep (z : C2) (hz : sqNorm z ≠ 0) : LinearIndependent ℝ (fun p : Fin 4 => Fv p z) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrArg (dxL 0 z) hg
  have h1 := congrArg (dxL 1 z) hg
  have h2 := congrArg (dxL 2 z) hg
  have h3 := congrArg (thL z) hg
  simp only [map_sum, map_add, map_smul, map_zero, Fin.sum_univ_four] at h0 h1 h2 h3
  simp only [dxL_apply, thL_apply, smul_eq_mul] at h0 h1 h2 h3
  simp [frame_dx, frame_th, hz] at h0 h1 h2 h3
  fin_cases i <;> simp <;> assumption

/-- derivative of the covector `ξ_k^♭` -/
theorem dXi (k : Fin 3) (z u v : C2) (hz : 2 < sqNorm z) :
    fderiv ℝ (fun y => xiL k y v) z u =
      (2 * drr z u / sqNorm z ^ 2) * (∑ i : Fin 3, Rf k i z * dx i z v) +
      Vfun z * (∑ i : Fin 3, ((∑ m : Fin 3, Rm k i m * dx m z u) * dx i z v + Rf k i z * dx i u v)) +
      (2 * dx k z u * (sqNorm z - 2)⁻¹ + 2 * xh z k * (-drr z u / (sqNorm z - 2) ^ 2)) * theta z v +
      kap k z * (4 * Nth u v * (sqNorm z)⁻¹ + 4 * Nth z v * (-drr z u / sqNorm z ^ 2)) := by
  have h0 : sqNorm z ≠ 0 := by linarith
  have h2 : sqNorm z - 2 ≠ 0 := by linarith
  simp only [xiL_apply, Rf, kap]
  simp (disch := first | assumption | fun_prop (disch := assumption) | (beta_reduce; assumption))
    [fderiv_fun_mul, fderiv_fun_add, fd_sq, fd_sqm2, fd_xh, fd_dx, fd_th, fd_V, fd_inv_of, Fin.sum_univ_three, mul_add]
  ring

noncomputable def Rd (a b : Fin 3) (z u : C2) : ℝ := ∑ m : Fin 3, Rm a b m * dx m z u

theorem dIW (a b : Fin 3) (z u v : C2) (hz : 2 < sqNorm z) :
    fderiv ℝ (fun y => iwL a b y v) z u =
      (2 * dx a z u * (sqNorm z)⁻¹ + 2 * xh z a * (-drr z u / sqNorm z ^ 2)) * dx b z v + tau a z * dx b u v
      - (Rd a b z u * theta z v + Rf a b z * (4 * Nth u v * (sqNorm z)⁻¹ + 4 * Nth z v * (-drr z u / sqNorm z ^ 2)))
      - ((2 * drr z u / sqNorm z ^ 2) * (Rf a (b + 1) z * dx (b + 2) z v - Rf a (b + 2) z * dx (b + 1) z v)
        + Vfun z * (Rd a (b + 1) z u * dx (b + 2) z v + Rf a (b + 1) z * dx (b + 2) u v
          - Rd a (b + 2) z u * dx (b + 1) z v - Rf a (b + 2) z * dx (b + 1) u v)) := by
  have h0 : sqNorm z ≠ 0 := by linarith
  simp only [iwL_apply, Rf, tau, Rd]
  simp (disch := first | assumption | fun_prop (disch := assumption) | (beta_reduce; assumption))
    [fderiv_fun_mul, fderiv_fun_add, fderiv_fun_sub, fd_sq, fd_sqm2, fd_xh, fd_dx, fd_th, fd_V, fd_inv_of, Fin.sum_univ_three, mul_add]
  ring

theorem dform2_apply (om : C2 → C2 [⋀^Fin 2]→L[ℝ] ℝ) (z : C2) (hom : DifferentiableAt ℝ om z) (u v w : C2) :
    extDeriv om z ![u, v, w] = fderiv ℝ (fun y => om y ![v, w]) z u - fderiv ℝ (fun y => om y ![u, w]) z v +
      fderiv ℝ (fun y => om y ![u, v]) z w := by
  rw [TauCeti.extDeriv_apply_triple]
  rw [fderiv_continuousAlternatingMap_apply_const_apply hom, fderiv_continuousAlternatingMap_apply_const_apply hom,
    fderiv_continuousAlternatingMap_apply_const_apply hom]

theorem b2_apply (j : Fin 3) (y a b : C2) : b2 j y ![a, b] =
    (1 / 3 : ℝ) * ((xiL j y a * iwL (j + 2) (j + 1) y b - xiL j y b * iwL (j + 2) (j + 1) y a) +
        (xiL (j + 1) y a * iwL (j + 2) j y b - xiL (j + 1) y b * iwL (j + 2) j y a) -
        (xiL (j + 2) y a * (iwL j (j + 1) y b + iwL (j + 1) j y b) -
          xiL (j + 2) y b * (iwL j (j + 1) y a + iwL (j + 1) j y a))) := by
  simp only [b2, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply, wC_apply, ContinuousLinearMap.add_apply, smul_eq_mul]

theorem W2_apply (j : Fin 3) (z a b : C2) : W2 j z ![a, b] =
    (theta z a * dx j z b - theta z b * dx j z a) -
      Vfun z * (dx (j + 1) z a * dx (j + 2) z b - dx (j + 1) z b * dx (j + 2) z a) := by
  simp only [W2, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply, wC_apply, smul_eq_mul,
    thL_apply, dxL_apply]

theorem aC_apply (j : Fin 3) (z u v w : C2) : aC j z ![u, v, w] =
    xiL j z u * ((theta z v * dx j z w - theta z w * dx j z v) -
      Vfun z * (dx (j + 1) z v * dx (j + 2) z w - dx (j + 1) z w * dx (j + 2) z v))
    - xiL j z v * ((theta z u * dx j z w - theta z w * dx j z u) -
      Vfun z * (dx (j + 1) z u * dx (j + 2) z w - dx (j + 1) z w * dx (j + 2) z u))
    + xiL j z w * ((theta z u * dx j z v - theta z v * dx j z u) -
      Vfun z * (dx (j + 1) z u * dx (j + 2) z v - dx (j + 1) z v * dx (j + 2) z u)) := by
  rw [aC, wedge12_apply']
  simp only [al1C, ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_fin_one, W2_apply]

theorem dx_comm (i : Fin 3) (u v : C2) : dx i u v = dx i v u := by
  fin_cases i <;> simp [dx0_c, dx1_c, dx2_c, c1, c2, c3, c4] <;> ring

/-- the `x`-coordinate attached to a frame index (`0` for the fibre direction) -/
noncomputable def xq (p : Fin 4) (z : C2) : ℝ :=
  match p with
  | 0 => xh z 0
  | 1 => xh z 1
  | 2 => xh z 2
  | 3 => 0

theorem drr_frame (p : Fin 4) (z : C2) (hz : sqNorm z ≠ 0) : drr z (Fv p z) = xq p z / sqNorm z := by
  have hs' : sqNorm z = z.1.re ^ 2 + z.1.im ^ 2 + z.2.re ^ 2 + z.2.im ^ 2 := AHEndAux.sqNorm_eq z
  fin_cases p <;>
  · simp [Fv, xq, drr, xh0_c, xh1_c, xh2_c, c1, c2, c3, c4]
    first | done | ring1 | (field_simp; ring1) | (field_simp; ring_nf)

theorem Nth_zF (q : Fin 4) (z : C2) : Nth z (Fv q z) = if q = 3 then sqNorm z / 4 else 0 := by
  have hs' : sqNorm z = z.1.re ^ 2 + z.1.im ^ 2 + z.2.re ^ 2 + z.2.im ^ 2 := AHEndAux.sqNorm_eq z
  fin_cases q <;>
  · simp [Fv, Nth, c1, c2, c3, c4]
    first | done | ring1 | (field_simp; ring1) | linarith [hs'] | (rw [hs']; ring1)

/-- `Nth (F_p, F_q)` in closed form -/
noncomputable def nF (p q : Fin 4) (z : C2) : ℝ :=
  match p, q with
  | 0, 1 => xh z 2 / (4 * sqNorm z ^ 2)
  | 0, 2 => -xh z 1 / (4 * sqNorm z ^ 2)
  | 1, 2 => xh z 0 / (4 * sqNorm z ^ 2)
  | 1, 0 => -xh z 2 / (4 * sqNorm z ^ 2)
  | 2, 0 => xh z 1 / (4 * sqNorm z ^ 2)
  | 2, 1 => -xh z 0 / (4 * sqNorm z ^ 2)
  | 0, 3 => xh z 0 / (8 * sqNorm z)
  | 1, 3 => xh z 1 / (8 * sqNorm z)
  | 2, 3 => xh z 2 / (8 * sqNorm z)
  | 3, 0 => -xh z 0 / (8 * sqNorm z)
  | 3, 1 => -xh z 1 / (8 * sqNorm z)
  | 3, 2 => -xh z 2 / (8 * sqNorm z)
  | _, _ => 0

theorem Nth_FF (p q : Fin 4) (z : C2) (hz : sqNorm z ≠ 0) : Nth (Fv p z) (Fv q z) = nF p q z := by
  have hs' : sqNorm z = z.1.re ^ 2 + z.1.im ^ 2 + z.2.re ^ 2 + z.2.im ^ 2 := AHEndAux.sqNorm_eq z
  fin_cases p <;> fin_cases q <;>
  · simp [Fv, Nth, nF, xh0_c, xh1_c, xh2_c, c1, c2, c3, c4]
    first | done | ring1 | (field_simp; ring1) | (field_simp; rw [hs']; ring1) | (field_simp; ring_nf)

noncomputable def eF (i : Fin 3) (p : Fin 4) (z : C2) : ℝ :=
  match p with
  | 0 => -Rf 0 i z
  | 1 => -Rf 1 i z
  | 2 => -Rf 2 i z
  | 3 => 0

/-- closed form of `dx_i(F_p)(F_q)` -/
noncomputable def hF (i : Fin 3) (p q : Fin 4) (z : C2) : ℝ :=
  if p = 3 then (if q = 3 then xh z i / 8 else eF i q z / (4 * sqNorm z))
  else if q = 3 then eF i p z / (4 * sqNorm z)
  else ((if (i : ℕ) = p then xq q z else 0) + (if (i : ℕ) = q then xq p z else 0) -
    (if p = q then xh z i else 0)) / (2 * sqNorm z ^ 2)

theorem dx_FF (i : Fin 3) (p q : Fin 4) (z : C2) (hz : sqNorm z ≠ 0) :
    dx i (Fv p z) (Fv q z) = hF i p q z := by
  have hs' : sqNorm z = z.1.re ^ 2 + z.1.im ^ 2 + z.2.re ^ 2 + z.2.im ^ 2 := AHEndAux.sqNorm_eq z
  fin_cases i <;> fin_cases p <;> fin_cases q <;>
  · simp [Fv, hF, eF, xq, Rf, Rm, Fin.sum_univ_three, dx0_c, dx1_c, dx2_c, xh0_c, xh1_c, xh2_c, c1, c2, c3, c4]
    first | done | ring1 | (field_simp; ring1) | linarith [hs'] | (field_simp; rw [hs']; ring1) | (field_simp; ring_nf)

theorem xh_sq (z : C2) : xh z 0 ^ 2 + xh z 1 ^ 2 + xh z 2 ^ 2 = sqNorm z ^ 2 := by
  rw [xh0_c, xh1_c, xh2_c, sq_c]; ring

/-- elimination of `x2²` -/
theorem pow_x2 (x0 x1 x2 S : ℝ) (h : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = S ^ 2) :
    x2 ^ 2 = S ^ 2 - x0 ^ 2 - x1 ^ 2 := by linarith


end ExtGammaMatch
end Approx
end EinsteinSmallDiameter
