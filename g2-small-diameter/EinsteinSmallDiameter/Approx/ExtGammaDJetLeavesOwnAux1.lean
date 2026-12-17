import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesDefs
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux1e
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesPotAux2a
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesFrame

/-!
# DJ-6 helpers, part 1: the own-family chart function, the dictionary `stdPull` / `wedgeNX`, the coefficient identity

`hRegChart Fm Fm = Hb(Bm X) + hreg(X) - 2εγ` on the tube (`hReg_own`; from `PotAux2a.own_formula`), frame derivatives
`uF c = s_c Φ'_{πc}(X)` (`uF_own`), and the exact cancellation of the coefficients
`Qown(a,b) + ⋆_0(Φ')(a,b) = 2m̃ Hb(Bm X)(e¹³ − e²⁴) + Σ_c ∂_c hreg · (Mnr_c(0) − Mnr_c(X))` (`rho_eq`).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace OwnAux

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX Curv Curv.CM
open EinsteinSmallDiameter.Approx.BulkTorsion
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1b
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1c
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1d
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1e

/-- The own-family potential as a function of `X` (the monopole removed). -/
noncomputable def Phi (P : Params) (X : E3a) : ℝ := Hb P (Bm P X) + hreg P X

/-- `Φ'_p(X) = DΦ(X)(w_p(X))`. -/
noncomputable def Phid (P : Params) (p : Fin 6) (X : E3a) : ℝ := fderiv ℝ (Phi P) X (wArr P p X)

theorem Tg_eq_Bm (P : Params) (ξ : NX) : PotAux2a.Tg P ξ = Bm P ξ.2 := by
  have h := P.L2_pos
  ext i
  fin_cases i
  · simp [PotAux2a.Tg_apply, PotAux2a.Tgf, Bm, Qp_apply]
    field_simp
  · simp [PotAux2a.Tg_apply, PotAux2a.Tgf, Bm, Qp_apply]
    field_simp

/-- **The form of `hRegChart Fm Fm` that is needed**: on the tube it is
`Hb(Bm X) + hreg(X) − 2εγ`. -/
theorem hReg_own (P : Params) (h23 : P.L2 = P.L3) (Fm : Fam) (n₀ : E3) (ξ : NX)
    (hξ : ‖ξ.2‖ < 3 * P.LT / 8) :
    hRegChart P Fm Fm n₀ ξ = Phi P ξ.2 - 2 * Scales.ε P * Real.eulerMascheroniConstant := by
  have hT := P.LT_pos
  have h1 : hRegChart P Fm Fm n₀ ξ = PotAux2a.Fo P ξ := by
    have := PotAux2a.ownFn_eq_Fo P h23 Fm n₀ ξ hξ
    simpa [hRegChart, PotAux2a.ownFn] using this
  rw [h1]
  have hB : ‖Bm P ξ.2‖ < 1 / 8 := by
    have := Bm_ball P ξ.2 (by rw [mem_ball_zero_iff]; exact hξ)
    simpa using this
  unfold PotAux2a.Fo Phi
  rw [Tg_eq_Bm, hreg_eq]
  unfold Hb
  rw [Ssum_one_of_small _ hB]
  have : PotAux2a.Tr P ξ = (1 / P.LT) • ξ.2 := rfl
  rw [this]
  ring

theorem snd_v0 (P : Params) (ξ : NX) (p : Fin 6) : (v0 P ξ p).2 = wArr P p ξ.2 := by
  fin_cases p <;> simp [v0, wArr]

theorem Bm_wArr (P : Params) (p : Fin 6) (X : E3a) : Bm P (wArr P p X) = wBase P p (Bm P X) := by
  have h := P.L2_pos
  fin_cases p
  · simp [wArr, wBase]
  · simp [wArr, wBase, Bm, Qp_apply]
  · simp [wArr, wBase, Bm, Qp_apply]
  · ext i; fin_cases i <;> simp [wArr, wBase, Bm, Qp_apply]
  · ext i; fin_cases i <;> simp [wArr, wBase, Bm, Qp_apply]
  · simp [wArr, wBase, Bm, Qp_apply]

theorem differentiableAt_Phi (P : Params) {X : E3a} (hX : ‖X‖ < P.LT) : DifferentiableAt ℝ (Phi P) X := by
  have h1 : DifferentiableAt ℝ (fun X => Hb P (Bm P X)) X :=
    ((contDiff_Hb P).differentiable (by simp) _).comp X (Bm P).differentiableAt
  exact h1.add ((contDiffAt_hreg P X hX).differentiableAt (by simp))

theorem Phid_eq (P : Params) {X : E3a} (hX : ‖X‖ < P.LT) (p : Fin 6) :
    Phid P p X = fderiv ℝ (Hb P) (Bm P X) (wBase P p (Bm P X)) + fderiv ℝ (hreg P) X (wArr P p X) := by
  have h1 : DifferentiableAt ℝ (fun X => Hb P (Bm P X)) X :=
    ((contDiff_Hb P).differentiable (by simp) _).comp X (Bm P).differentiableAt
  have h2 : DifferentiableAt ℝ (hreg P) X := (contDiffAt_hreg P X hX).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (Hb P) (Bm P X) := (contDiff_Hb P).differentiable (by simp) _
  have e : Phi P = (fun X => Hb P (Bm P X)) + hreg P := rfl
  unfold Phid
  rw [e, fderiv_add h1 h2, ContinuousLinearMap.add_apply]
  have e2 : fderiv ℝ (fun X => Hb P (Bm P X)) X = (fderiv ℝ (Hb P) (Bm P X)).comp (Bm P) := by
    have := (hd.hasFDerivAt.comp X (Bm P).hasFDerivAt)
    exact this.fderiv
  rw [e2, ContinuousLinearMap.comp_apply, Bm_wArr]

/-- The frame derivatives of the own regular potential: `u_c = s_c Φ'_{πc}(X)`. -/
theorem uF_own (P : Params) (h23 : P.L2 = P.L3) (Fm : Fam) (n₀ : E3) (ξ : NX)
    (hξ : ‖ξ.2‖ < 3 * P.LT / 8) (c : Fin 6) :
    uF P Fm n₀ Fm ξ c = psiSign Fm c * Phid P (psiPerm Fm c) ξ.2 := by
  have hT := P.LT_pos
  have hU : IsOpen {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} := isOpen_lt continuous_snd.norm continuous_const
  have hev : hRegChart P Fm Fm n₀ =ᶠ[nhds ξ]
      fun η => Phi P η.2 - 2 * Scales.ε P * Real.eulerMascheroniConstant := by
    filter_upwards [hU.mem_nhds hξ] with η hη using hReg_own P h23 Fm n₀ η hη
  have hX : ‖ξ.2‖ < P.LT := by linarith
  have hd := differentiableAt_Phi P hX
  have hh : HasFDerivAt (fun η : NX => Phi P η.2 - 2 * Scales.ε P * Real.eulerMascheroniConstant)
      ((fderiv ℝ (Phi P) ξ.2).comp (ContinuousLinearMap.snd ℝ E3a E3a)) ξ :=
    (hd.hasFDerivAt.comp ξ (hasFDerivAt_snd)).sub_const _
  unfold uF
  rw [hev.fderiv_eq, hh.fderiv, ContinuousLinearMap.comp_apply, vD, map_smul]
  simp only [ContinuousLinearMap.coe_snd', Prod.smul_snd, snd_v0, smul_eq_mul]
  rw [map_smul, smul_eq_mul]
  rfl

/-! ### The dictionary standard forms ↔ chart forms -/

theorem coord_coM_succ (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (a : Fin 6) (v : NX) :
    E7.coord a.succ (coM P Fm n₀ ξ v) = chartCoframe P Fm n₀ a ξ v := by
  unfold coM
  simp [map_sum, E7.coord_e, Fin.succ_inj]

theorem stdPull_apply2 (P : Params) (Fm : Fam) (n₀ : E3) (S : Existence.Alt 2) (ξ : NX) (v : Fin 2 → NX) :
    stdPull P Fm n₀ S ξ v = S (fun i => coM P Fm n₀ ξ (v i)) := rfl

theorem stdPull_e2s_succ (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (a b : Fin 6) :
    stdPull P Fm n₀ (e2s a.succ b.succ) ξ = wedgeNX (chartCoframe P Fm n₀ a ξ) (chartCoframe P Fm n₀ b ξ) := by
  ext v
  rw [stdPull_apply2, bt_e2s_ev, JFAux.wedgeNX_apply]
  simp only [coord_coM_succ]

theorem stdPull_e1s_succ (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (a : Fin 6) :
    stdPull P Fm n₀ (e1s a.succ) ξ = ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1)
      (chartCoframe P Fm n₀ a ξ) := by
  ext v
  show e1s a.succ (fun i => coM P Fm n₀ ξ (v i)) = _
  rw [bt_e1s_ev, coord_coM_succ]
  simp

theorem wedgeNX_antisymm (a b : NX →L[ℝ] ℝ) : wedgeNX b a = - wedgeNX a b := by
  ext v
  simp only [JFAux.wedgeNX_apply, ContinuousAlternatingMap.neg_apply]
  ring

/-- `Σ_{ij} evp p q i j • W i j = W p q − W q p`. -/
theorem sum_evp {V : Type*} [AddCommGroup V] [Module ℝ V] (p q : Fin 6) (W : Fin 6 → Fin 6 → V) :
    ∑ i : Fin 6, ∑ j : Fin 6, evp p q i j • W i j = W p q - W q p := by
  unfold evp
  simp only [sub_smul, Finset.sum_sub_distrib]
  have h1 : ∀ (c d : Fin 6), ∑ i : Fin 6, ∑ j : Fin 6, ((if c = i then (1:ℝ) else 0) * (if d = j then (1:ℝ) else 0)) • W i j = W c d := by
    intro c d
    simp [mul_smul, ite_smul, Finset.sum_ite_eq]
  have h2 : ∀ (c d : Fin 6), ∑ i : Fin 6, ∑ j : Fin 6, ((if c = j then (1:ℝ) else 0) * (if d = i then (1:ℝ) else 0)) • W i j = W d c := by
    intro c d
    simp [mul_smul, ite_smul, Finset.sum_ite_eq]
  rw [h1, h2]

/-- Coefficient of `starS F u` on `(E_i, E_j)`. -/
noncomputable def starSc (F : Fin 4) (u : Fin 6 → ℝ) (i j : Fin 6) : ℝ :=
  sgF F * (u (trI F 0) * evp (trI F 1) (trI F 2) i j + u (trI F 1) * evp (trI F 2) (trI F 0) i j +
    u (trI F 2) * evp (trI F 0) (trI F 1) i j)

theorem stdPull_add (P : Params) (Fm : Fam) (n₀ : E3) {k : ℕ} (S T : Existence.Alt k) (ξ : NX) :
    stdPull P Fm n₀ (S + T) ξ = stdPull P Fm n₀ S ξ + stdPull P Fm n₀ T ξ := rfl

theorem stdPull_smul (P : Params) (Fm : Fam) (n₀ : E3) {k : ℕ} (c : ℝ) (S : Existence.Alt k) (ξ : NX) :
    stdPull P Fm n₀ (c • S) ξ = c • stdPull P Fm n₀ S ξ := rfl

theorem stdPull_starS (P : Params) (Fm : Fam) (n₀ : E3) (F : Fin 4) (u : Fin 6 → ℝ) (ξ : NX) :
    stdPull P Fm n₀ (starS F u) ξ = ∑ i : Fin 6, ∑ j : Fin 6,
      ((1 / 2 : ℝ) * starSc F u i j) • wedgeNX (chartCoframe P Fm n₀ i ξ) (chartCoframe P Fm n₀ j ξ) := by
  obtain ⟨W, hW⟩ : ∃ W : Fin 6 → Fin 6 → (NX [⋀^Fin 2]→L[ℝ] ℝ),
      W = fun i j => wedgeNX (chartCoframe P Fm n₀ i ξ) (chartCoframe P Fm n₀ j ξ) := ⟨_, rfl⟩
  have hanti : ∀ i j, W j i = - W i j := fun i j => by rw [hW]; exact wedgeNX_antisymm _ _
  have key : ∀ p q : Fin 6, ∑ i : Fin 6, ∑ j : Fin 6, ((1 / 2 : ℝ) * evp p q i j) • W i j = W p q := by
    intro p q
    have h1 := sum_evp p q W
    have h2 : ∑ i : Fin 6, ∑ j : Fin 6, ((1 / 2 : ℝ) * evp p q i j) • W i j =
        (1 / 2 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6, evp p q i j • W i j := by
      simp only [Finset.smul_sum, smul_smul]
    rw [h2, h1, hanti p q]
    ext v; simp; ring
  have hexp : ∀ i j, ((1 / 2 : ℝ) * starSc F u i j) = sgF F * u (trI F 0) * ((1 / 2 : ℝ) * evp (trI F 1) (trI F 2) i j)
      + sgF F * u (trI F 1) * ((1 / 2 : ℝ) * evp (trI F 2) (trI F 0) i j)
      + sgF F * u (trI F 2) * ((1 / 2 : ℝ) * evp (trI F 0) (trI F 1) i j) := by
    intro i j; unfold starSc; ring
  have e : ∀ (c : ℝ) (p q : Fin 6), ∑ i : Fin 6, ∑ j : Fin 6, (c * ((1 / 2 : ℝ) * evp p q i j)) • W i j = c • W p q := by
    intro c p q
    rw [← key p q]
    simp only [Finset.smul_sum, smul_smul]
  have hW' : ∀ i j, wedgeNX (chartCoframe P Fm n₀ i ξ) (chartCoframe P Fm n₀ j ξ) = W i j := by
    intro i j; rw [hW]
  simp only [hW', hexp, add_smul, Finset.sum_add_distrib, e]
  unfold starS
  simp only [stdPull_smul, stdPull_add, stdPull_e2s_succ, hW', smul_add, smul_smul]

/-- The table consistency: for `u_c = s_c x_{πc}`, the coefficients of `⋆^{Fm}_⊥ u` are
`s_i s_j` times the coefficients of `⋆^{F0}_⊥ x` at `(πi, πj)`. -/
theorem starSc_perm (Fm : Fam) (x : Fin 6 → ℝ) (i j : Fin 6) :
    starSc (fidx Fm) (fun c => psiSign Fm c * x (psiPerm Fm c)) i j =
      psiSign Fm i * psiSign Fm j * (x 3 * evp 4 5 (psiPerm Fm i) (psiPerm Fm j) +
        x 4 * evp 5 3 (psiPerm Fm i) (psiPerm Fm j) + x 5 * evp 3 4 (psiPerm Fm i) (psiPerm Fm j)) := by
  cases Fm <;> fin_cases i <;> fin_cases j <;>
    simp [starSc, evp, trI, sgF, fidx, psiPerm, psiSign] <;> ring

/-- `2×2` minor of the transported frame. -/
noncomputable def Mnr (P : Params) (a b : Fin 6) (c1 c2 : Fin 3) (X : E3a) : ℝ :=
  wArr P a X c1 * wArr P b X c2 - wArr P b X c1 * wArr P a X c2

theorem Mnr_zero (P : Params) (a b : Fin 6) :
    Mnr P a b 1 2 0 = evp 4 5 a b ∧ Mnr P a b 2 0 0 = evp 5 3 a b ∧ Mnr P a b 0 1 0 = evp 3 4 a b := by
  refine ⟨?_, ?_, ?_⟩ <;> fin_cases a <;> fin_cases b <;> simp [Mnr, wArr, evp]

/-- The combined coefficient `Qown + ⋆_0(Φ')`. -/
noncomputable def rho (P : Params) (a b : Fin 6) (X : E3a) : ℝ :=
  Qown P a b X + (Phid P 3 X * evp 4 5 a b + Phid P 4 X * evp 5 3 a b + Phid P 5 X * evp 3 4 a b)

/-- **The exact cancellation** (the `h̄`-terms cancel; the `⋆_X − ⋆_⊥` terms leave the minors' increments). -/
theorem rho_eq (P : Params) {X : E3a} (hX : ‖X‖ < P.LT) (a b : Fin 6) :
    rho P a b X = 2 * Scales.mt P * Hb P (Bm P X) * (evp 1 3 a b - evp 2 4 a b) -
      (fderiv ℝ (hreg P) X (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) * (Mnr P a b 1 2 X - Mnr P a b 1 2 0) +
       fderiv ℝ (hreg P) X (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) * (Mnr P a b 2 0 X - Mnr P a b 2 0 0) +
       fderiv ℝ (hreg P) X (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) * (Mnr P a b 0 1 X - Mnr P a b 0 1 0)) := by
  obtain ⟨z1, z2, z3⟩ := Mnr_zero P a b
  unfold rho Qown
  rw [Phid_eq P hX 3, Phid_eq P hX 4, Phid_eq P hX 5, z1, z2, z3]
  have w3 : wArr P 3 X = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := rfl
  have w4 : wArr P 4 X = EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := rfl
  have w5 : wArr P 5 X = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := rfl
  rw [w3, w4, w5]
  unfold Mnr
  ring

end OwnAux
end DJet
end Approx
end EinsteinSmallDiameter
