import EinsteinSmallDiameter.Approx.CurvatureMonopoleAux5
import EinsteinSmallDiameter.Approx.CurvatureMonopoleAux6
import EinsteinSmallDiameter.Approx.CurvatureMonopoleAux7
import EinsteinSmallDiameter.Approx.CurvatureClosed

/-!
# `curvF_monopoleClause'`: assembly

`GlocP` is closed in the wide tube (`extDeriv_GlocP`: off the plane from `curvF_closed` (`extDeriv_curvAt`) and closedness of `X^*Ω`
(`extDeriv_monoForm`), on the plane by continuity and density, which uses surjectivity of `dX`), and the clauses of `MonopoleChart`
(`curvF_monopoleClause'`) follow with `G = cutoff(|X|²/r₁²) · GlocP`.
-/

open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace CM
open Construction Nil Assembly.Potentials Curv.CS Curv.CD Filter Construction.PrequantumCert

lemma nuP_eq_zero_of_nu2 (P : Params) (p : PlaneIdx) (w : E6) (h : nu2P P p w = 0) : nuP P p w = 0 := by
  unfold nu2P at h
  funext i
  have h0 := sq_nonneg (nuP P p w 0)
  have h1 := sq_nonneg (nuP P p w 1)
  have h2 := sq_nonneg (nuP P p w 2)
  fin_cases i
  · show nuP P p w 0 = 0; nlinarith
  · show nuP P p w 1 = 0; nlinarith
  · show nuP P p w 2 = 0; nlinarith

lemma nu2P_eq_zero_of_nuP (P : Params) (p : PlaneIdx) (w : E6) (h : nuP P p w = 0) : nu2P P p w = 0 := by
  unfold nu2P; rw [h]; simp

lemma nu2P_nonneg (P : Params) (p : PlaneIdx) (w : E6) : 0 ≤ nu2P P p w := by
  unfold nu2P; positivity

/-- Off the plane, inside the wide tube, the point is in `H°`. -/
lemma mem_Hcirc_of_tube (P : Params) (p : PlaneIdx) (w : E6) (hw : nu2P P p w < (3 * P.LT / 8) ^ 2)
    (hne : 0 < nu2P P p w) : toE6.symm w ∈ Hcirc := by
  have hT := P.LT_pos
  intro hmem
  rw [planeSet_eq_iUnion] at hmem
  obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hmem
  have hq0 : rPlane P.L2 P.L3 P.LT q (toE6.symm w) = 0 :=
    (rPlane_eq_zero_iff P.L2_pos P.L3_pos P.LT_pos q _).2 hq
  by_cases hpq : q = p
  · subst hpq
    rw [rPlane_eqP, Real.sqrt_eq_zero (nu2P_nonneg P q w)] at hq0
    linarith
  · exact tubes_disjointW P.LT_pos P.L2_ge P.L3_ge (Ne.symm hpq) _ ((tube_iffP P p w (by positivity)).2 hw)
      (by rw [hq0]; positivity)

lemma contDiffAt_monoForm (X : Fin 3 → E6 → ℝ) (hX : ∀ i, ContDiff ℝ ∞ (X i)) (w : E6) (hS : S3 X w ≠ 0) :
    ContDiffAt ℝ ∞ (monoForm X) w := by
  have hd : ∀ i, ContDiffAt ℝ ∞ (fun z => fderiv ℝ (X i) z) w := fun i =>
    ((hX i).fderiv_right (m := ∞) (by simp)).contDiffAt
  unfold monoForm
  exact (((contDiffAt_gk X hX w hS 0).smul (contDiffAt_wedge2 (hd 1) (hd 2))).add
    ((contDiffAt_gk X hX w hS 1).smul (contDiffAt_wedge2 (hd 2) (hd 0)))).add
    ((contDiffAt_gk X hX w hS 2).smul (contDiffAt_wedge2 (hd 0) (hd 1)))

/-- `GlocP` is closed off the plane (inside the wide tube). -/
lemma extDeriv_GlocP_off (P : Params) (h23 : P.L2 = P.L3)
    (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) (p : PlaneIdx) (w : E6)
    (hw : nu2P P p w < (3 * P.LT / 8) ^ 2) (hne : 0 < nu2P P p w) : extDeriv (GlocP P p) w = 0 := by
  have hT := P.LT_pos
  set X : Fin 3 → E6 → ℝ := fun i w' => nuP P p w' i with hXdef
  have hX : ∀ i, ContDiff ℝ ∞ (X i) := fun i => contDiff_nuP_i P p i
  have hS : S3 X w ≠ 0 := by
    have : S3 X w = nu2P P p w := rfl
    rw [this]; exact hne.ne'
  have hmono : ContDiffAt ℝ ∞ (monoForm X) w := contDiffAt_monoForm X hX w hS
  have hG := contDiffAt_GlocP P h23 p w hw
  have hN : IsOpen ({w' : E6 | nu2P P p w' < (3 * P.LT / 8) ^ 2} ∩ {w' : E6 | 0 < nu2P P p w'}) :=
    (isOpen_lt (contDiff_nu2P P p).continuous (continuous_const (y := (3 * P.LT / 8) ^ 2))).inter
      (isOpen_lt (continuous_const (y := (0 : ℝ))) (contDiff_nu2P P p).continuous)
  have hev : (fun w' => curvAt P (toE6.symm w')) =ᶠ[𝓝 w] fun w' => GlocP P p w' - (2 * P.gs) • monoForm X w' := by
    filter_upwards [hN.mem_nhds ⟨hw, hne⟩] with w' hw'
    have hy := mem_Hcirc_of_tube P p w' hw'.1 hw'.2
    ext x
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx]
    have := curvAt_eq_GlocP P h23 p w' hy hw'.1 (x 0) (x 1)
    rw [this]
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hm := monoVal_eq_monoForm (XplP P p) (fun i => contDiff_nuP_i P p i) w' (x 0) (x 1)
    have hXe : (fun i (w'' : E6) => XplP P p (toE6.symm w'') i) = X := rfl
    rw [hXe] at hm
    rw [hm]
  have h0 := extDeriv_curvAt P h23 hgs (toE6.symm w) (mem_Hcirc_of_tube P p w hw hne)
  simp only [Equiv.apply_symm_apply] at h0
  rw [hev.extDeriv_eq] at h0
  have e : (fun w' => GlocP P p w' - (2 * P.gs) • monoForm X w') = GlocP P p - (2 * P.gs) • monoForm X := rfl
  rw [e, TauCeti.extDeriv_sub (hG.differentiableAt (by simp)) ((hmono.differentiableAt (by simp)).const_smul _),
    TauCeti.extDeriv_smul_field, extDeriv_monoForm X hX w hS] at h0
  simpa using h0






/-- `GlocP` is closed in the wide tube: off the plane by `extDeriv_GlocP_off`, on the plane by continuity and density. -/
lemma extDeriv_GlocP (P : Params) (h23 : P.L2 = P.L3)
    (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) (p : PlaneIdx) (w : E6)
    (hw : nu2P P p w < (3 * P.LT / 8) ^ 2) : extDeriv (GlocP P p) w = 0 := by
  by_contra hne
  have hcont : ContinuousAt (extDeriv (GlocP P p)) w :=
    continuousAt_extDeriv_of_contDiffAt (contDiffAt_GlocP P h23 p w hw)
  have hs : {w' : E6 | extDeriv (GlocP P p) w' ≠ 0} ∩ {w' : E6 | nu2P P p w' < (3 * P.LT / 8) ^ 2} ∈ 𝓝 w := by
    refine Filter.inter_mem (hcont.eventually_ne hne) ?_
    exact (isOpen_lt (contDiff_nu2P P p).continuous continuous_const).mem_nhds hw
  have hex : ∃ w' ∈ {w' : E6 | extDeriv (GlocP P p) w' ≠ 0} ∩ {w' : E6 | nu2P P p w' < (3 * P.LT / 8) ^ 2}, 0 < nu2P P p w' := by
    by_contra hall
    push Not at hall
    have h0 : nuP P p =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [hs] with w' hw'
      exact nuP_eq_zero_of_nu2 P p w' (le_antisymm (hall w' hw') (nu2P_nonneg P p w'))
    have hz : fderiv ℝ (nuP P p) w = 0 := by rw [h0.fderiv_eq]; simp
    have := surj_nuP P p w ![1, 0, 0]
    obtain ⟨x, hx⟩ := this
    rw [hz] at hx
    have := congrFun hx 0
    simp at this
  obtain ⟨w', hw', hpos⟩ := hex
  exact hw'.1 (extDeriv_GlocP_off P h23 hgs p w' hw'.2 hpos)

lemma XplP_eq_zero_iff (P : Params) (p : PlaneIdx) (y : H) : XplP P p y = 0 ↔ y ∈ p.toSet := by
  rw [← rPlane_eq_zero_iff P.L2_pos P.L3_pos P.LT_pos p y]
  unfold rPlane
  rw [Real.sqrt_eq_zero']
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [XplP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.zero_apply] at h0 h1 h2
    rw [h0, h1, h2]; norm_num
  · intro h
    have s0 := sq_nonneg (Xpl P.L2 P.L3 P.LT p y).1
    have s1 := sq_nonneg (Xpl P.L2 P.L3 P.LT p y).2.1
    have s2 := sq_nonneg (Xpl P.L2 P.L3 P.LT p y).2.2
    have e0 : (Xpl P.L2 P.L3 P.LT p y).1 = 0 := by nlinarith
    have e1 : (Xpl P.L2 P.L3 P.LT p y).2.1 = 0 := by nlinarith
    have e2 : (Xpl P.L2 P.L3 P.LT p y).2.2 = 0 := by nlinarith
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2

/-- **`curvF_monopoleClause` with the charge condition `g_s = 5 m̃ L_T²/π`.** At every plane the curvature form is `G − 2g_s X^*Ω`
with `X = Xpl` of the plane, `G` smooth and closed on a ball. (Without the hypothesis on `g_s` the statement is false: `G` closed forces
`curvF` closed near the plane, which needs the charge balance.) -/
theorem curvF_monopoleClause' (P : Params) (h23 : P.L2 = P.L3)
    (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) (Fm : Fam) (a b c : ℤ) (h : Fm.par a b c)
    (y₀ : H) (hy : y₀ ∈ plane Fm a b c) : MonopoleChart P.gs (curvF P) Fm a b c y₀ := by
  obtain ⟨p, hpF, hpl⟩ := exists_planeIdx Fm a b c h
  subst hpF
  rw [hpl] at hy
  have hT := P.LT_pos
  have hr1 := P.r1_pos
  have hr1le := P.r1_le
  have hnu0 : nu2P P p (toE6 y₀) = 0 := by
    have h0 := (rPlane_eq_zero_iff P.L2_pos P.L3_pos P.LT_pos p y₀).2 hy
    have e := rPlane_eqP P p (toE6 y₀)
    simp only [Equiv.symm_apply_apply] at e
    rw [h0] at e
    exact (Real.sqrt_eq_zero (nu2P_nonneg P p _)).1 e.symm
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ w : E6, dist w (toE6 y₀) < ε → nu2P P p w < P.r1 ^ 2 := by
    have h1 : ∀ᶠ w in 𝓝 (toE6 y₀), nu2P P p w < P.r1 ^ 2 :=
      (contDiff_nu2P P p).continuous.continuousAt.eventually
        (gt_mem_nhds (show nu2P P p (toE6 y₀) < P.r1 ^ 2 by rw [hnu0]; positivity))
    exact Metric.eventually_nhds_iff.1 h1
  have hwide : ∀ w : E6, nu2P P p w < P.r1 ^ 2 → nu2P P p w < (3 * P.LT / 8) ^ 2 := by
    intro w hn
    refine lt_of_lt_of_le hn ?_
    have h1 : P.r1 ^ 2 ≤ (P.LT / 4) ^ 2 := pow_le_pow_left₀ hr1.le hr1le 2
    have h2 : 0 < P.LT ^ 2 := by positivity
    nlinarith
  have hχ : ∀ w : E6, nu2P P p w < P.r1 ^ 2 → cutoff (nu2P P p w / P.r1 ^ 2) = 1 := fun w hn =>
    cutoff_of_le (by rw [div_le_one (by positivity)]; exact le_of_lt hn)
  unfold MonopoleChart
  simp only [hpl]
  refine ⟨ε, hε, XplP P p, fun w => (cutoff (nu2P P p w / P.r1 ^ 2)) • GlocP P p w, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_pi.2 fun i => contDiff_nuP_i P p i
  · rw [contDiff_iff_contDiffAt]
    intro w0
    by_cases hh : nu2P P p w0 < (3 * P.LT / 8) ^ 2
    · exact (cutoff_contDiff.comp ((contDiff_nu2P P p).div_const _)).contDiffAt.smul
        (contDiffAt_GlocP P h23 p w0 hh)
    · push Not at hh
      have hU : IsOpen {w | 2 * P.r1 ^ 2 < nu2P P p w} :=
        isOpen_lt continuous_const (contDiff_nu2P P p).continuous
      have hw0 : w0 ∈ {w | 2 * P.r1 ^ 2 < nu2P P p w} := by
        simp only [Set.mem_setOf_eq]
        have h1 : P.r1 ^ 2 ≤ (P.LT / 4) ^ 2 := pow_le_pow_left₀ hr1.le hr1le 2
        have h2 : 0 < P.LT ^ 2 := by positivity
        generalize nu2P P p w0 = N at hh ⊢
        nlinarith
      have hev : (fun w => cutoff (nu2P P p w / P.r1 ^ 2) • GlocP P p w) =ᶠ[𝓝 w0] fun _ => 0 := by
        filter_upwards [hU.mem_nhds hw0] with w hw
        have : cutoff (nu2P P p w / P.r1 ^ 2) = 0 :=
          cutoff_of_ge (by rw [le_div_iff₀ (by positivity)]; exact le_of_lt hw)
        simp [this]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro y hyε
    have hn : nu2P P p (toE6 y) < P.r1 ^ 2 := hball _ hyε
    refine ⟨XplP_eq_zero_iff P p y, ?_, surj_nuP P p (toE6 y)⟩
    have hU : IsOpen {w | nu2P P p w < P.r1 ^ 2} := isOpen_lt (contDiff_nu2P P p).continuous continuous_const
    have hev : (fun w => cutoff (nu2P P p w / P.r1 ^ 2) • GlocP P p w) =ᶠ[𝓝 (toE6 y)] GlocP P p := by
      filter_upwards [hU.mem_nhds hn] with w hw
      simp [hχ w hw]
    rw [hev.extDeriv_eq]
    exact extDeriv_GlocP P h23 hgs p _ (hwide _ hn)
  · intro y hy' _ u v t
    exact orient_P P p (toE6 y) (by simpa using hy') u v t
  · intro y hy' hyε u v
    have hyw : toE6.symm (toE6 y) = y := by simp
    have hn : nu2P P p (toE6 y) < P.r1 ^ 2 := hball _ hyε
    have key := curvAt_eq_GlocP P h23 p (toE6 y) (by rw [hyw]; exact hy') (hwide _ hn) u v
    rw [hyw] at key
    rw [curvF_val' P h23]
    show curvAt P y ![u, v] = _
    beta_reduce
    rw [key]
    simp [hχ _ hn]

end CM
end Curv
end Approx
end EinsteinSmallDiameter
