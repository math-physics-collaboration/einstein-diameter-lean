import EinsteinSmallDiameter.Approx.CurvatureSmoothF
import EinsteinSmallDiameter.Approx.BulkTorsionDefs

/-!
# Smoothness of the potentials off the axes

`bt_hσ_smooth_offAxes`, `bt_hF_smooth_offAxes`: the Lean function `hσ` is smooth at every point whose base projection avoids
the lattice of axes (on the lattice, `green1` takes a junk value and `Real.log 0 = 0` in `osc`).
-/

open scoped ContDiff Manifold Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace BulkTorsion

open Construction Nil Assembly.Potentials Curv Curv.CS Curv.CD

/-- `h_σ` is smooth at points whose base projection avoids the lattice (the axes of the arrays).
(At the axes themselves the Lean function `hσ` has the junk value `log 0 = 0`.) -/
theorem bt_hσraw_smooth_offAxes (P : Params) (h23 : P.L2 = P.L3) (z : E6)
    (hz : ∀ mn : ℤ × ℤ, baseUnit P (toE6.symm z) ≠ latPt mn) :
    ContDiffAt ℝ ∞ (fun w : E6 => hσraw P (toE6.symm w)) z := by
  have hform : (fun w : E6 => hσraw P (toE6.symm w)) = fun w =>
      2 * Scales.ε P * green1 (baseUnit P (toE6.symm w)) +
        ∑' mn : ℤ × ℤ, faTm P (2 * mn.1) (2 * mn.2) (toE6.symm w) := by
    funext w; rfl
  rw [hform]
  refine ContDiffAt.add ?_ ?_
  · have hnl : baseUnit P (toE6.symm z) ∉ rectLattice 1 1 := by
      intro h
      obtain ⟨mn, hmn⟩ := (mem_rect_iff _).1 h
      exact hz mn hmn
    obtain ⟨C, -, -, hG, -, -⟩ := green1_spec
    have hg : ContDiffAt ℝ ∞ green1 (baseUnit P (toE6.symm z)) :=
      (hG.contDiffAt (FormsAuxGreen.isClosed_lat.isOpen_compl.mem_nhds hnl))
    exact contDiffAt_const.mul (hg.comp z (contDiff_baseUnit P).contDiffAt)
  · have hfin := finite_near (baseUnit P (toE6.symm z)) (1 / 2)
    have hs : ∀ᶠ w in nhds z, ∀ mn : ℤ × ℤ, mn ∉ hfin.toFinset →
        faTm P (2 * mn.1) (2 * mn.2) (toE6.symm w) = 0 := by
      have hop : IsOpen {w : E6 | ‖baseUnit P (toE6.symm w) - baseUnit P (toE6.symm z)‖ < 1 / 8} :=
        isOpen_lt (((contDiff_baseUnit P).continuous.sub continuous_const).norm) continuous_const
      filter_upwards [hop.mem_nhds (by simp)] with w hw mn hmn
      have hfar : 1 / 2 ≤ ‖baseUnit P (toE6.symm z) - latPt mn‖ := by
        by_contra hlt
        push_neg at hlt
        exact hmn (by simpa using hlt)
      have hc : chiB P mn (toE6.symm w) = 0 := by
        rw [chiB_eq P h23]
        apply cutoff_of_ge
        have := norm_sub_norm_le (baseUnit P (toE6.symm z) - latPt mn)
          (baseUnit P (toE6.symm z) - baseUnit P (toE6.symm w))
        have e : baseUnit P (toE6.symm z) - latPt mn - (baseUnit P (toE6.symm z) - baseUnit P (toE6.symm w)) =
            baseUnit P (toE6.symm w) - latPt mn := by abel
        rw [e] at this
        have b := norm_sub_rev (baseUnit P (toE6.symm z)) (baseUnit P (toE6.symm w))
        linarith
      show cutoff (rhoAx (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) / (P.L2 / 4)) *
        (Scales.ε P * osc ((1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w))) = 0
      have hc' : cutoff (rhoAx (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) / (P.L2 / 4)) = 0 := hc
      rw [hc', zero_mul]
    have hf : ∀ mn : ℤ × ℤ, ContDiffAt ℝ ∞ (fun w : E6 => faTm P (2 * mn.1) (2 * mn.2) (toE6.symm w)) z := by
      intro mn
      have hρ := axis_ne P h23 mn (toE6.symm z) (hz mn)
      have hX : ContDiffAt ℝ ∞ (fun w : E6 => (1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) z :=
        ((contDiff_Xarr P (2 * mn.1) (2 * mn.2)).const_smul (1 / P.LT)).contDiffAt
      have hρ' : ((1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm z)) 0 ^ 2 +
          ((1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm z)) 1 ^ 2 ≠ 0 := by
        have hLT := P.LT_pos
        simp only [PiLp.smul_apply, smul_eq_mul]
        intro h0
        apply hρ
        have : (1 / P.LT) ^ 2 * (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm z) 0 ^ 2 +
            Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm z) 1 ^ 2) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h (by positivity)
        · exact h
      have hosc := (contDiffAt_osc hρ').comp z hX
      have hchi := contDiffAt_chiB P h23 mn z
      exact hchi.mul (hosc.const_smul (Scales.ε P) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => rfl))
    exact contDiffAt_tsum_local' (fun (mn : ℤ × ℤ) (w : E6) => faTm P (2 * mn.1) (2 * mn.2) (toE6.symm w)) z hfin.toFinset hs hf

/-- `hσ = hσraw` off the axes (`hσ_eq_raw`), hence the same smoothness. -/
theorem bt_hσ_smooth_offAxes (P : Params) (h23 : P.L2 = P.L3) (z : E6)
    (hz : ∀ mn : ℤ × ℤ, baseUnit P (toE6.symm z) ≠ latPt mn) :
    ContDiffAt ℝ ∞ (fun w : E6 => hσ P (toE6.symm w)) z := by
  have hne : ∀ mn : ℤ × ℤ, baseUnit P (toE6.symm z) ≠ latPt mn := hz
  have hnl : baseUnit P (toE6.symm z) ∉ Assembly.Potentials.rectLattice 1 1 := by
    intro h; obtain ⟨mn, hmn⟩ := (Curv.mem_rect_iff _).1 h; exact hne mn hmn
  have hev : ∀ᶠ w in nhds z, baseUnit P (toE6.symm w) ∉ Assembly.Potentials.rectLattice 1 1 :=
    (contDiff_baseUnit P).continuous.continuousAt.preimage_mem_nhds
      (FormsAuxGreen.isClosed_lat.isOpen_compl.mem_nhds hnl)
  refine (bt_hσraw_smooth_offAxes P h23 z hz).congr_of_eventuallyEq ?_
  filter_upwards [hev] with w hw
  exact hσ_eq_raw P _ hw

/-- **`bt_hF_smooth` off the axes**: `h_F` is smooth at a point whose image under `Φ_F⁻¹` avoids the axes of the arrays
(in particular off the planes of `F` and of the axes). -/
theorem bt_hF_smooth_offAxes (P : Params) (h23 : P.L2 = P.L3) (F : Fin 4) (y : H)
    (hy : ∀ mn : ℤ × ℤ, baseUnit P ((Phi (famOf F))⁻¹ y) ≠ latPt mn) :
    ContDiffAt ℝ ∞ (hFi P F ∘ toE6.symm) (toE6 y) := by
  have hfun : (hFi P F ∘ toE6.symm) = (fun w : E6 => hσ P (toE6.symm w)) ∘ psiE (famOf F) := by
    funext w
    simp [hFi, hF, psiE]
  rw [hfun]
  have hpsi : psiE (famOf F) (toE6 y) = toE6 ((Phi (famOf F))⁻¹ y) := by simp [psiE]
  have hz : ∀ mn : ℤ × ℤ, baseUnit P (toE6.symm (psiE (famOf F) (toE6 y))) ≠ latPt mn := by
    intro mn
    rw [hpsi, Equiv.symm_apply_apply]
    exact hy mn
  exact (bt_hσ_smooth_offAxes P h23 _ hz).comp (toE6 y)
    (((contDiff_psiE (famOf F)).of_le (by simp)).contDiffAt)


/-- `hσ_eq_reg` without the hypothesis `0 < r_min` (not needed): for `L₂ = L₃`, `hσ` equals the regular expression
everywhere. -/
theorem hσ_eq_reg_all (P : Params) (h23 : P.L2 = P.L3) (y : H) :
    hσ P y = hbarReg P y + ∑' mn : ℤ × ℤ, chiB P mn y *
      (Scales.ε P * arrayPot ((1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) y) -
        2 * Scales.ε P * Real.eulerMascheroniConstant) := by
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hfin := finite_near (baseUnit P y) (1 / 2)
  set s := hfin.toFinset with hsdef
  have hs : ∀ mn, mn ∉ s → chiB P mn y = 0 := by
    intro mn hmn
    have hfar : 1 / 2 ≤ ‖baseUnit P y - latPt mn‖ := by
      by_contra hlt
      push_neg at hlt
      exact hmn (by simpa [hsdef] using hlt)
    rw [chiB_eq P h23]
    exact cutoff_of_ge (by linarith)
  -- termwise identity
  have hterm : ∀ mn : ℤ × ℤ, cutoff (rhoAx (Xarr P (2 * mn.1) (2 * mn.2) y) / (P.L2 / 4)) *
      (Scales.ε P * osc ((1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) y)) =
      chiB P mn y * (Scales.ε P * arrayPot ((1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) y) -
        2 * Scales.ε P * Real.eulerMascheroniConstant) - chiB P mn y * ellB P mn y := by
    intro mn
    have hr : rhoAx ((1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) y) / 4 =
        rhoB P mn y / (4 * P.LT) := by
      rw [fcC_rho_smul _ (by positivity)]
      unfold rhoB
      field_simp
    show chiB P mn y * _ = _
    unfold osc ellB
    rw [hr]
    ring
  have hLHS : hσraw P y = 2 * Scales.ε P * green1 (baseUnit P y) +
      ∑ mn ∈ s, (chiB P mn y * (Scales.ε P * arrayPot ((1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) y) -
        2 * Scales.ε P * Real.eulerMascheroniConstant) - chiB P mn y * ellB P mn y) := by
    unfold hσraw
    congr 1
    rw [tsum_eq_sum (s := s)]
    · exact Finset.sum_congr rfl (fun mn _ => hterm mn)
    · intro mn hmn
      rw [hterm mn, hs mn hmn]; ring
  have hR : ∑' mn : ℤ × ℤ, chiB P mn y *
      (Scales.ε P * arrayPot ((1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) y) -
        2 * Scales.ε P * Real.eulerMascheroniConstant) =
      ∑ mn ∈ s, chiB P mn y * (Scales.ε P * arrayPot ((1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) y) -
        2 * Scales.ε P * Real.eulerMascheroniConstant) :=
    tsum_eq_sum (fun mn hmn => by rw [hs mn hmn, zero_mul])
  unfold hσ
  rw [hR, hLHS, Finset.sum_sub_distrib]
  by_cases hl : baseUnit P y ∈ rectLattice 1 1
  · obtain ⟨mn0, hmn0⟩ := (mem_rect_iff _).1 hl
    have hcut : ∀ mn, mn ≠ mn0 → cutoff (8 * ‖baseUnit P y - latPt mn‖) = 0 := by
      intro mn hne
      have h1 := one_le_norm_latPt (mn - mn0) (sub_ne_zero.2 hne)
      have e : baseUnit P y - latPt mn = -latPt (mn - mn0) := by
        rw [hmn0, ← latPt_sub]; abel
      rw [e, norm_neg]
      exact cutoff_of_ge (by linarith)
    have hce : ∀ mn ∈ s, chiB P mn y * ellB P mn y = 0 := by
      intro mn _
      by_cases h : mn = mn0
      · subst h
        have : rhoB P mn y = 0 := by
          rw [rhoB_eq P h23, hmn0, sub_self, norm_zero, mul_zero]
        unfold ellB; rw [this]; simp
      · rw [chiB_eq P h23, hcut mn h, zero_mul]
    rw [Finset.sum_eq_zero hce]
    have hA : hσAxis P y = 2 * Scales.ε P * (greenG0 - green1 0 - Real.log (P.L2 / (2 * P.LT))) := by
      unfold hσAxis; exact if_pos hl
    have hsum : ∑' mn : ℤ × ℤ, cutoff (8 * ‖baseUnit P y - latPt mn‖) = 1 := by
      rw [tsum_eq_single mn0 (fun mn hne => hcut mn hne), hmn0, sub_self, norm_zero, mul_zero]
      exact cutoff_of_le (by norm_num)
    have hg : green1 (baseUnit P y) = green1 0 := by
      have := green1_latPt 0 mn0
      rw [zero_add] at this
      rw [hmn0]; exact this
    have hbr : hbarReg P y = 2 * Scales.ε P * (greenG0 - Real.log (P.L2 / (2 * P.LT))) := by
      unfold hbarReg greenR1
      rw [if_pos hl, hsum, mul_one]
      rfl
    rw [hA, hbr, hg]
    ring
  · have hne : ∀ mn ∈ s, baseUnit P y ≠ latPt mn := fun mn _ h => hl ((mem_rect_iff _).2 ⟨mn, h⟩)
    have hsw := total_eq P h23 s (toE6 y) (by simpa using hs) (by simpa using hne)
    simp only [Equiv.symm_apply_apply] at hsw
    have hA : hσAxis P y = 0 := by
      unfold hσAxis; exact if_neg hl
    rw [hA, add_zero]
    linarith

/-- **Lemma.** Off the planes (`r_min > 0`), for `L₂ = L₃`,
`h_σ = h̄^r + Σ_b χ_b(ε·arrayPot(X_b/L_T) − 2εγ_E)`, the regular expression of the curvature lemma, (ii); with
`hbarReg_contDiff`, `contDiffAt_arrayPot` off the charges and local finiteness this makes `h_σ` (hence `h_F`, `c_F`,
`φ_add`) smooth AT the axes too, which `bt_hF_smooth` needs. Proof plan: off the axes, `green1 = greenR1 +
Σ χ(8|x−λ|) log|x−λ|` (definition of `greenR1`), `chiB = cutoff(8|x−λ|)` and `ρ_b = 2L₂|x−λ|` (`Curv.chiB_eq`,
`rhoB_eq`), so the logarithms cancel to `−2ε log(L₂/(2L_T))` (the `log` term of `hbarReg`); on an axis `x = λ`:
`greenR1 λ = greenG0` (definition), `green1 λ = green1 0` (periodicity) and the axis correction `hσAxis` supplies
exactly `2ε(greenG0 − green1 0 − log(L₂/(2L_T)))`, while `osc` there is `arrayPot − 2γ` (`log 0 = 0`). -/
theorem hσ_eq_reg (P : Params) (h23 : P.L2 = P.L3) (y : H) (hy : 0 < rmin P.L2 P.L3 P.LT y) :
    hσ P y = hbarReg P y + ∑' mn : ℤ × ℤ, chiB P mn y *
      (Scales.ε P * arrayPot ((1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) y) -
        2 * Scales.ε P * Real.eulerMascheroniConstant) := by
  exact hσ_eq_reg_all P h23 y

/-- `h_σ` is smooth at every point of `H` that is on no plane of the arrays (including the axes). -/
theorem bt_hσ_smooth_planeFree (P : Params) (h23 : P.L2 = P.L3) (z : E6)
    (hz : ∀ a b c : ℤ, a % 2 = 0 → b % 2 = 0 → c % 2 = 0 →
      0 < Real.sqrt ((P.L2 * (toE6.symm z).y4 - P.L2 * a) ^ 2 + (P.L3 * (toE6.symm z).y5 - P.L3 * b) ^ 2 +
        (P.LT * ((toE6.symm z).y6 - c - (toE6.symm z).y2 * ((toE6.symm z).y5 - b) -
          (toE6.symm z).y3 * ((toE6.symm z).y4 - a))) ^ 2)) :
    ContDiffAt ℝ ∞ (fun w : E6 => hσ P (toE6.symm w)) z := by
  have hLT := P.LT_pos
  have heq : (fun w : E6 => hσ P (toE6.symm w)) = fun w : E6 => hbarReg P (toE6.symm w) +
      ∑' mn : ℤ × ℤ, chiB P mn (toE6.symm w) *
        (Scales.ε P * arrayPot ((1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) -
          2 * Scales.ε P * Real.eulerMascheroniConstant) :=
    funext fun w => hσ_eq_reg_all P h23 _
  rw [heq]
  refine ContDiffAt.add (hbarReg_contDiff P).contDiffAt ?_
  have hfin := finite_near (baseUnit P (toE6.symm z)) (1 / 2)
  have hs : ∀ᶠ w in nhds z, ∀ mn : ℤ × ℤ, mn ∉ hfin.toFinset →
      chiB P mn (toE6.symm w) *
        (Scales.ε P * arrayPot ((1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) -
          2 * Scales.ε P * Real.eulerMascheroniConstant) = 0 := by
    have hop : IsOpen {w : E6 | ‖baseUnit P (toE6.symm w) - baseUnit P (toE6.symm z)‖ < 1 / 8} :=
      isOpen_lt (((contDiff_baseUnit P).continuous.sub continuous_const).norm) continuous_const
    filter_upwards [hop.mem_nhds (by simp)] with w hw mn hmn
    have hfar : 1 / 2 ≤ ‖baseUnit P (toE6.symm z) - latPt mn‖ := by
      by_contra hlt
      push_neg at hlt
      exact hmn (by simpa using hlt)
    have hc : chiB P mn (toE6.symm w) = 0 := by
      rw [chiB_eq P h23]
      apply cutoff_of_ge
      have := norm_sub_norm_le (baseUnit P (toE6.symm z) - latPt mn)
        (baseUnit P (toE6.symm z) - baseUnit P (toE6.symm w))
      have e : baseUnit P (toE6.symm z) - latPt mn - (baseUnit P (toE6.symm z) - baseUnit P (toE6.symm w)) =
          baseUnit P (toE6.symm w) - latPt mn := by abel
      rw [e] at this
      have b := norm_sub_rev (baseUnit P (toE6.symm z)) (baseUnit P (toE6.symm w))
      linarith
    rw [hc, zero_mul]
  have hf : ∀ mn : ℤ × ℤ, ContDiffAt ℝ ∞ (fun w : E6 => chiB P mn (toE6.symm w) *
        (Scales.ε P * arrayPot ((1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) -
          2 * Scales.ε P * Real.eulerMascheroniConstant)) z := by
    intro mn
    have hX : ((1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm z)) ∉ charges := by
      rintro ⟨j, hj⟩
      have c0 := congrArg (fun v : Assembly.Potentials.E3 => v 0) hj
      have c1 := congrArg (fun v : Assembly.Potentials.E3 => v 1) hj
      have c2 := congrArg (fun v : Assembly.Potentials.E3 => v 2) hj
      simp only [PiLp.smul_apply, smul_eq_mul, ez] at c0 c1 c2
      simp at c0 c1 c2
      have h0 := hz (2 * mn.1) (2 * mn.2) (2 * j) (by omega) (by omega) (by omega)
      have e0 := fa_Xarr0 P (2 * mn.1) (2 * mn.2) (toE6.symm z)
      have e1 := fa_Xarr1 P (2 * mn.1) (2 * mn.2) (toE6.symm z)
      have e2 := fa_Xarr2 P (2 * mn.1) (2 * mn.2) (toE6.symm z)
      have hX0 : Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm z) 0 = 0 := by
        rcases c0 with h | h
        · exact absurd h hLT.ne'
        · exact h
      have hX1 : Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm z) 1 = 0 := by
        rcases c1 with h | h
        · exact absurd h hLT.ne'
        · exact h
      have hX2 : Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm z) 2 = 2 * j * P.LT := by
        field_simp at c2
        linarith
      have : (P.L2 * (toE6.symm z).y4 - P.L2 * ((2 * mn.1 : ℤ) : ℝ)) ^ 2 +
          (P.L3 * (toE6.symm z).y5 - P.L3 * ((2 * mn.2 : ℤ) : ℝ)) ^ 2 +
          (P.LT * ((toE6.symm z).y6 - ((2 * j : ℤ) : ℝ) - (toE6.symm z).y2 * ((toE6.symm z).y5 - ((2 * mn.2 : ℤ) : ℝ)) -
          (toE6.symm z).y3 * ((toE6.symm z).y4 - ((2 * mn.1 : ℤ) : ℝ)))) ^ 2 = 0 := by
        have a0 : P.L2 * ((toE6.symm z).y4 - ((2 * mn.1 : ℤ) : ℝ)) = 0 := by rw [← e0]; exact hX0
        have a1 : P.L3 * ((toE6.symm z).y5 - ((2 * mn.2 : ℤ) : ℝ)) = 0 := by rw [← e1]; exact hX1
        have a2 : P.LT * ((toE6.symm z).y6 - (toE6.symm z).y2 * ((toE6.symm z).y5 - ((2 * mn.2 : ℤ) : ℝ)) -
            (toE6.symm z).y3 * ((toE6.symm z).y4 - ((2 * mn.1 : ℤ) : ℝ))) = 2 * j * P.LT := by
          rw [← e2]; exact hX2
        have b0 : P.L2 * (toE6.symm z).y4 - P.L2 * ((2 * mn.1 : ℤ) : ℝ) = 0 := by linarith
        have b1 : P.L3 * (toE6.symm z).y5 - P.L3 * ((2 * mn.2 : ℤ) : ℝ) = 0 := by linarith
        have b2 : P.LT * ((toE6.symm z).y6 - ((2 * j : ℤ) : ℝ) - (toE6.symm z).y2 * ((toE6.symm z).y5 - ((2 * mn.2 : ℤ) : ℝ)) -
          (toE6.symm z).y3 * ((toE6.symm z).y4 - ((2 * mn.1 : ℤ) : ℝ))) = 0 := by
          push_cast at a2 ⊢; linarith
        rw [b0, b1, b2]; ring
      rw [this, Real.sqrt_zero] at h0
      exact lt_irrefl _ h0
    have hXs : ContDiffAt ℝ ∞ (fun w : E6 => (1 / P.LT) • Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) z :=
      ((contDiff_Xarr P (2 * mn.1) (2 * mn.2)).const_smul (1 / P.LT)).contDiffAt
    have hap := (contDiffAt_arrayPot hX).comp z hXs
    exact (contDiffAt_chiB P h23 mn z).mul (((contDiffAt_const.mul hap).sub contDiffAt_const))
  exact contDiffAt_tsum_local' _ z hfin.toFinset hs hf

end BulkTorsion
end Approx
end EinsteinSmallDiameter
