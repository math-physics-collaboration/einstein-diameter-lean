import EinsteinSmallDiameter.Approx.Gauge8

/-!
# Hypotheses of `Gauge8.gauge8_K` for the constructed input

For `I` with `HasPaperCurvature I` (whose second conjunct is `HasOddGauge I`, `Construction/PrequantumAssemblyOdd.lean`):
`A = I.N.A Fm` is smooth on `‖X‖ < r₁`, radial, vanishes on `(n,0)(u,0)` (oddness), and `dA = chartF^*F + 2g_sΩ` on
`0 < ‖X‖ < r₁`. `gauge8_K_constructed` is the radial homotopy formula `A = K(dA)` for it, with `G := dA` (so `hd` of
`gauge8_K` is trivial and `hG` follows from smoothness).
-/

open scoped ContDiff Manifold Topology
open Filter MeasureTheory

namespace EinsteinSmallDiameter
namespace Approx
namespace Gauge8

open Construction Nil

/-- `A(n,0)(u,0) = 0` for the constructed input (hypothesis `h0` of `gauge8_K`). -/
theorem gauge8_h0 {I : ConstructionInput} (hF : HasPaperCurvature I) (Fm : Fam) (n u : E3) :
    I.N.A Fm (n, 0) (u, 0) = 0 :=
  hF.odd.A_zero Fm n u

/-- The punctured-tube curvature identity `dA = chartF^*F + 2g_sΩ` (item 2), as `HasOddGauge` states it. -/
theorem gauge8_dA {I : ConstructionInput} (hF : HasPaperCurvature I) (Fm : Fam) (p : E3 × E3)
    (h0 : 0 < ‖p.2‖) (h1 : ‖p.2‖ < I.P.r1) (u v : E3 × E3) :
    fderiv ℝ (I.N.A Fm) p u v - fderiv ℝ (I.N.A Fm) p v u =
      Construction.PrequantumCert.formAt I.F (chartF I.P Fm p.1 p.2) (fderiv ℝ (Construction.PrequantumCert.chartE6 I.P Fm) p u)
          (fderiv ℝ (Construction.PrequantumCert.chartE6 I.P Fm) p v) +
        2 * I.P.gs * Construction.PrequantumCert.solidAngleT p u v :=
  hF.odd.2 Fm p h0 h1 u v

/-- **Radial homotopy formula for the constructed input**: `A(n,X)(w) = ∫₀¹ (dA)(n,tX)((0,X),(w₁,tw₂)) dt`
for `‖X‖ < r₁` (`gauge8_K` with `G = dA`). -/
theorem gauge8_K_constructed {I : ConstructionInput} (hF : HasPaperCurvature I) (Fm : Fam) (n X : E3)
    (hX : ‖X‖ < I.P.r1) (w : E3 × E3) :
    I.N.A Fm (n, X) w = ∫ t in (0:ℝ)..1,
      (fderiv ℝ (I.N.A Fm) (n, t • X) (0, X) (w.1, t • w.2) - fderiv ℝ (I.N.A Fm) (n, t • X) (w.1, t • w.2) (0, X)) := by
  have hopen : IsOpen {p : E3 × E3 | ‖p.2‖ < I.P.r1} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hsm := I.N.A_smooth Fm
  have hfd : ContinuousOn (fderiv ℝ (I.N.A Fm)) {p : E3 × E3 | ‖p.2‖ < I.P.r1} :=
    hsm.continuousOn_fderiv_of_isOpen hopen (by simp)
  refine gauge8_K (I.N.A Fm) (fun p u v => fderiv ℝ (I.N.A Fm) p u v - fderiv ℝ (I.N.A Fm) p v u) I.P.r1 hsm
    (fun n X _ => I.N.A_radial Fm n X) (gauge8_h0 hF Fm) (fun p _ u v => rfl) ?_ n X hX w
  intro n X w hX'
  have hin : ∀ t ∈ Set.Icc (0:ℝ) 1, (n, t • X) ∈ {p : E3 × E3 | ‖p.2‖ < I.P.r1} := by
    intro t ht
    show ‖t • X‖ < I.P.r1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [norm_nonneg X, ht.1, ht.2]
  have hc : ContinuousOn (fun t : ℝ => fderiv ℝ (I.N.A Fm) (n, t • X)) (Set.Icc 0 1) :=
    hfd.comp (by fun_prop) hin
  have ha : ContinuousOn (fun t : ℝ => ((w.1, t • w.2) : E3 × E3)) (Set.Icc 0 1) := by fun_prop
  exact ((hc.clm_apply continuousOn_const).clm_apply ha).sub ((hc.clm_apply ha).clm_apply continuousOn_const)

end Gauge8
end Approx
end EinsteinSmallDiameter
