import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesOtherAux1
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesAlgAux1
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesAlgAux2

/-!
# DJ-7 helpers, part 3: the algebra of `Rf`, `Pa` and the local formulas in the chart

* `local_other`: for `F ≠ Fm` and `ξ` in the wide tube there are `mn0` and a neighbourhood of `ξ` on which
  `otherCoef F i j (Ψ̂ ξ') = s_i s_j PhiAB mn0 (π i) (π j) (Θ̂ ξ')` and `uF F ξ' c = s_c dsig mn0 (π c) (Θ̂ ξ')`
  (`hRegChart = sigLoc ∘ Θ̂`, chain rule, `DΘ̂ = Σ α_a ⊗ (…)`, `α_a(vD c) = δ_ac`).
* `starS` pulled back to the chart is `Σ ½ starSc α_i∧α_j` (copy of the DJ-6 computation, `starSc_perm` = table check D).
* `rf_decomp`: there `Rf = Σ_{ij} ½ s_i s_j Rform(π i, π j)(Θ̂) α_i∧α_j`; `pa_decomp` for `Pa`.
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace OtherAux3

open Construction Construction.PrequantumCert Nil EndDefs Curv Curv.CM Curv.CD Curv.CS
open EinsteinSmallDiameter.Approx.GaugeExtX EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux2a
open EinsteinSmallDiameter.Approx.GaugeExtX.JFAux
open EinsteinSmallDiameter.Approx.BulkTorsion

/-! ### Algebra -/

theorem wedgeNX_antisymm' (a b : NX →L[ℝ] ℝ) : wedgeNX b a = - wedgeNX a b := by
  ext v
  simp only [JFAux.wedgeNX_apply, ContinuousAlternatingMap.neg_apply]
  ring

/-- `Σ_{ij} evp p q i j • W i j = W p q − W q p`. -/
theorem sum_evp' {V : Type*} [AddCommGroup V] [Module ℝ V] (p q : Fin 6) (W : Fin 6 → Fin 6 → V) :
    ∑ i : Fin 6, ∑ j : Fin 6, evp p q i j • W i j = W p q - W q p := by
  unfold evp
  simp only [sub_smul, Finset.sum_sub_distrib]
  have h1 : ∀ (c d : Fin 6), ∑ i : Fin 6, ∑ j : Fin 6,
      ((if c = i then (1:ℝ) else 0) * (if d = j then (1:ℝ) else 0)) • W i j = W c d := by
    intro c d
    simp [mul_smul, ite_smul, Finset.sum_ite_eq]
  have h2 : ∀ (c d : Fin 6), ∑ i : Fin 6, ∑ j : Fin 6,
      ((if c = j then (1:ℝ) else 0) * (if d = i then (1:ℝ) else 0)) • W i j = W d c := by
    intro c d
    simp [mul_smul, ite_smul, Finset.sum_ite_eq]
  rw [h1, h2]

/-- Coefficient of `starS F u` on `(E_i, E_j)`. -/
noncomputable def starSc' (F : Fin 4) (u : Fin 6 → ℝ) (i j : Fin 6) : ℝ :=
  sgF F * (u (trI F 0) * evp (trI F 1) (trI F 2) i j + u (trI F 1) * evp (trI F 2) (trI F 0) i j +
    u (trI F 2) * evp (trI F 0) (trI F 1) i j)

theorem stdPull_e2s' (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (a b : Fin 6) :
    stdPull P Fm n₀ (e2s a.succ b.succ) ξ = wedgeNX (chartCoframe P Fm n₀ a ξ) (chartCoframe P Fm n₀ b ξ) :=
  AlgAux2.stdPull_e2s P Fm n₀ ξ a b

theorem stdPull_starS' (P : Params) (Fm : Fam) (n₀ : E3) (F : Fin 4) (u : Fin 6 → ℝ) (ξ : NX) :
    stdPull P Fm n₀ (starS F u) ξ = ∑ i : Fin 6, ∑ j : Fin 6,
      ((1 / 2 : ℝ) * starSc' F u i j) • wedgeNX (chartCoframe P Fm n₀ i ξ) (chartCoframe P Fm n₀ j ξ) := by
  obtain ⟨W, hW⟩ : ∃ W : Fin 6 → Fin 6 → (NX [⋀^Fin 2]→L[ℝ] ℝ),
      W = fun i j => wedgeNX (chartCoframe P Fm n₀ i ξ) (chartCoframe P Fm n₀ j ξ) := ⟨_, rfl⟩
  have hanti : ∀ i j, W j i = - W i j := fun i j => by rw [hW]; exact wedgeNX_antisymm' _ _
  have key : ∀ p q : Fin 6, ∑ i : Fin 6, ∑ j : Fin 6, ((1 / 2 : ℝ) * evp p q i j) • W i j = W p q := by
    intro p q
    have h1 := sum_evp' p q W
    have h2 : ∑ i : Fin 6, ∑ j : Fin 6, ((1 / 2 : ℝ) * evp p q i j) • W i j =
        (1 / 2 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6, evp p q i j • W i j := by
      simp only [Finset.smul_sum, smul_smul]
    rw [h2, h1, hanti p q]
    ext v; simp; ring
  have hexp : ∀ i j, ((1 / 2 : ℝ) * starSc' F u i j) =
      sgF F * u (trI F 0) * ((1 / 2 : ℝ) * evp (trI F 1) (trI F 2) i j)
      + sgF F * u (trI F 1) * ((1 / 2 : ℝ) * evp (trI F 2) (trI F 0) i j)
      + sgF F * u (trI F 2) * ((1 / 2 : ℝ) * evp (trI F 0) (trI F 1) i j) := by
    intro i j; unfold starSc'; ring
  have e : ∀ (c : ℝ) (p q : Fin 6), ∑ i : Fin 6, ∑ j : Fin 6,
      (c * ((1 / 2 : ℝ) * evp p q i j)) • W i j = c • W p q := by
    intro c p q
    rw [← key p q]
    simp only [Finset.smul_sum, smul_smul]
  have hW' : ∀ i j, wedgeNX (chartCoframe P Fm n₀ i ξ) (chartCoframe P Fm n₀ j ξ) = W i j := by
    intro i j; rw [hW]
  simp only [hW', hexp, add_smul, Finset.sum_add_distrib, e]
  unfold starS
  simp only [AlgAux2.stdPull_smul, AlgAux2.stdPull_add, stdPull_e2s', hW', smul_add, smul_smul]

/-- The table consistency (check D): for `u_c = s_c x_{πc}`, the coefficients of `⋆^F_⊥ u` are `s_i s_j` times the
coefficients of `⋆^{F0}_⊥ x` at `(πi, πj)`. -/
theorem starSc_perm' (F : Fam) (x : Fin 6 → ℝ) (i j : Fin 6) :
    starSc' (fidx F) (fun c => psiSign F c * x (psiPerm F c)) i j =
      psiSign F i * psiSign F j * (x 3 * evp 4 5 (psiPerm F i) (psiPerm F j) +
        x 4 * evp 5 3 (psiPerm F i) (psiPerm F j) + x 5 * evp 3 4 (psiPerm F i) (psiPerm F j)) := by
  cases F <;> fin_cases i <;> fin_cases j <;>
    simp [starSc', evp, trI, sgF, fidx, psiPerm, psiSign] <;> ring

/-- The parallel part pulled back: `Σ_j u(pl_j) α_{pl_j}`. -/
theorem stdPull_parS' (P : Params) (Fm : Fam) (n₀ : E3) (F : Fin 4) (u : Fin 6 → ℝ) (ξ : NX) :
    stdPull P Fm n₀ (parS F u) ξ =
      ∑ j : Fin 3, u (plI F j) • ExtJet.ofS (chartCoframe P Fm n₀ (plI F j) ξ) := by
  unfold parS
  simp only [AlgAux2.stdPull_sum, AlgAux2.stdPull_smul, AlgAux2.stdPull_e1s]

/-! ### The local formulas in the chart -/

/-- **Local formulas** for the other families, with a common lattice point `mn0`. -/
theorem local_other (P : Params) (h23 : P.L2 = P.L3) (Fm F : Fam) (hF : F ≠ Fm) (n₀ : E3) (ξ : NX)
    (hξ : ‖ξ.2‖ < 3 * P.LT / 8) :
    ∃ mn0 : ℤ × ℤ, ‖baseUnit P (toE6.symm (psiE F (psiHat P Fm n₀ ξ))) - latPt mn0‖ < 3 / 4 ∧
      ∀ᶠ ξ' in nhds ξ, ‖ξ'.2‖ < 3 * P.LT / 8 ∧
        (∀ i j : Fin 6, otherCoef P F i j (psiHat P Fm n₀ ξ') =
          psiSign F i * psiSign F j *
            PhiAB P mn0 (psiPerm F i) (psiPerm F j) (thetaHat P Fm F mn0 n₀ ξ')) ∧
        (∀ c : Fin 6, uF P Fm n₀ F ξ' c =
          psiSign F c * dsig P mn0 (psiPerm F c) (thetaHat P Fm F mn0 n₀ ξ')) := by
  have hLT := P.LT_pos
  obtain ⟨mn0, N, hNo, hzN, hmn0, hN⟩ := OtherAux1.gsigma_local_ext P h23 (psiE F (psiHat P Fm n₀ ξ))
    (3 * P.LT / 8) (by positivity) (chart_planes_far P Fm F hF n₀ ξ hξ)
  refine ⟨mn0, hmn0, ?_⟩
  have hc : Continuous (fun ξ' : NX => psiE F (psiHat P Fm n₀ ξ')) :=
    ((contDiff_psiE F).comp (contDiff_psiHat P Fm n₀)).continuous
  set W : Set NX := {ξ' : NX | ‖ξ'.2‖ < 3 * P.LT / 8} ∩ (fun ξ' : NX => psiE F (psiHat P Fm n₀ ξ')) ⁻¹' N with hW
  have hWo : IsOpen W := (isOpen_lt continuous_snd.norm continuous_const).inter (hNo.preimage hc)
  have hξW : ξ ∈ W := ⟨hξ, hzN⟩
  have key : ∀ ξ' ∈ W, (∀ i j : Fin 6, otherCoef P F i j (psiHat P Fm n₀ ξ') =
          psiSign F i * psiSign F j *
            PhiAB P mn0 (psiPerm F i) (psiPerm F j) (thetaHat P Fm F mn0 n₀ ξ')) ∧
      hRegChart P Fm F n₀ ξ' = sigLoc P mn0 (thetaHat P Fm F mn0 n₀ ξ') := by
    intro ξ' hξ'
    obtain ⟨-, hN'⟩ := hξ'
    obtain ⟨-, -, hgs, hG⟩ := hN _ hN'
    refine ⟨fun i j => ?_, ?_⟩
    · unfold otherCoef
      rw [pullC_frame_eval, hG]
      rfl
    · unfold hRegChart
      rw [if_neg hF, add_zero, GaugeExtX.PotAux2b.hF_eq_gsig, hgs]
      rfl
  filter_upwards [hWo.mem_nhds hξW] with ξ' hξ'W
  obtain ⟨hk1, hk2⟩ := key ξ' hξ'W
  have h2 : ‖ξ'.2‖ < 3 * P.LT / 8 := hξ'W.1
  refine ⟨h2, hk1, fun c => ?_⟩
  have hev : hRegChart P Fm F n₀ =ᶠ[nhds ξ'] fun ξ'' => sigLoc P mn0 (thetaHat P Fm F mn0 n₀ ξ'') :=
    Filter.eventually_of_mem (hWo.mem_nhds hξ'W) (fun ξ'' h => (key ξ'' h).2)
  have hdist := thetaHat_charge_dist P Fm F hF mn0 n₀ ξ' h2
  have hnc : (1 / P.LT) • thetaHat P Fm F mn0 n₀ ξ' ∉ Assembly.Potentials.charges :=
    notCharge_of_pos P _ (fun j => lt_of_lt_of_le (by positivity) (hdist j))
  have hsd : DifferentiableAt ℝ (sigLoc P mn0) (thetaHat P Fm F mn0 n₀ ξ') := by
    have : ContDiffAt ℝ ∞ (sigLoc P mn0) (thetaHat P Fm F mn0 n₀ ξ') :=
      (ContDiffAt.comp (g := Hb P) (f := xOf P mn0) _ (Hb_contDiffAt P _)
        (contDiff_xOf P mn0).contDiffAt).add (contDiffAt_Tarr P _ hnc)
    exact this.differentiableAt (by simp)
  have hΘd : DifferentiableAt ℝ (thetaHat P Fm F mn0 n₀) ξ' :=
    ((contDiff_thetaHat P Fm F mn0 n₀).differentiable (by simp)) _
  have e : fderiv ℝ (fun ξ'' => sigLoc P mn0 (thetaHat P Fm F mn0 n₀ ξ'')) ξ' =
      (fderiv ℝ (sigLoc P mn0) (thetaHat P Fm F mn0 n₀ ξ')).comp (fderiv ℝ (thetaHat P Fm F mn0 n₀) ξ') :=
    fderiv_comp (g := sigLoc P mn0) (f := thetaHat P Fm F mn0 n₀) ξ' hsd hΘd
  unfold uF
  rw [hev.fderiv_eq, e, ContinuousLinearMap.comp_apply, thetaHat_fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    (AlgAux1.coframe_dual_aux P Fm n₀ ξ').1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [wv_add_Mv, map_smul, dsig, smul_eq_mul]

/-- **`Rf` in the chart** (algebra, at one point): from the two local formulas. -/
theorem rf_decomp (P : Params) (Fm F : Fam) (n₀ : E3) (mn0 : ℤ × ℤ) (ξ : NX)
    (hc : ∀ i j : Fin 6, otherCoef P F i j (psiHat P Fm n₀ ξ) =
          psiSign F i * psiSign F j *
            PhiAB P mn0 (psiPerm F i) (psiPerm F j) (thetaHat P Fm F mn0 n₀ ξ))
    (hu : ∀ c : Fin 6, uF P Fm n₀ F ξ c =
          psiSign F c * dsig P mn0 (psiPerm F c) (thetaHat P Fm F mn0 n₀ ξ)) :
    Rf P Fm n₀ F ξ = ∑ i : Fin 6, ∑ j : Fin 6,
      ((1 / 2 : ℝ) * (psiSign F i * psiSign F j *
        Rform P mn0 (psiPerm F i) (psiPerm F j) (thetaHat P Fm F mn0 n₀ ξ))) •
        wedgeNX (chartCoframe P Fm n₀ i ξ) (chartCoframe P Fm n₀ j ξ) := by
  set X := thetaHat P Fm F mn0 n₀ ξ with hX
  have hu' : uF P Fm n₀ F ξ = fun c => psiSign F c * (fun k => dsig P mn0 k X) (psiPerm F c) := funext hu
  unfold Rf
  rw [stdPull_starS', hu']
  simp only [form2]
  simp only [hc]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← add_smul]
  congr 1
  have h := starSc_perm' F (fun k => dsig P mn0 k X) i j
  beta_reduce at h
  unfold PhiAB
  linear_combination (1 / 2 : ℝ) * h

/-- **`Pa` in the chart.** -/
theorem pa_decomp (P : Params) (Fm F : Fam) (n₀ : E3) (ξ : NX) :
    Pa P Fm n₀ F ξ = ∑ j : Fin 3, uF P Fm n₀ F ξ (plI (fidx F) j) •
      ExtJet.ofS (chartCoframe P Fm n₀ (plI (fidx F) j) ξ) := by
  unfold Pa
  exact stdPull_parS' P Fm n₀ (fidx F) _ ξ

end OtherAux3
end DJet
end Approx
end EinsteinSmallDiameter
