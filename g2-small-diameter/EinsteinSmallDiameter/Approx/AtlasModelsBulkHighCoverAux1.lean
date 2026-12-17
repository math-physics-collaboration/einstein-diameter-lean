import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCtx
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighWeightAux1
import EinsteinSmallDiameter.Approx.AtlasBulkAux9
import EinsteinSmallDiameter.Approx.VolumeBaseAux1

/-!
# `hiV_cover`, auxiliary 1: relative position in `H` and exponential coordinates

* `hcv_rel h₀ h`: some `γ ∈ Γ` and a point `x ∈ H` with `h₀ · x = γ · h`, all six coordinates of `x` bounded by `100`
  (reduce both points into the `Γ`-fundamental box `volBoxG` by `Γ` only and take `x = f₀⁻¹ f₁`);
* `hcvW P x ∈ ℝ⁶`: the horizontal vector with `toE6 (h₀ · x) = abxCFt P (hcvW P x) (toE6 h₀) 1` for EVERY `h₀`
  (coordinates `Lᵢ xⁱ` in the base, `L_T (x¹ − ½(x³x² + x⁵x⁴))`, `L_T (x⁶ − ½(x⁴x³ + x⁵x²))` in the fibre directions);
* `hcvVec`: the chart vector `v = (θ g_s/s, hcvW/s)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

namespace CoverAux

/-- `Γ`-translates cover `H` by the box `volBoxG` (copy of `vb_box_cover'` with the translation kept in `Γ`). -/
theorem box_gamma (y : H) : ∃ γ ∈ Gamma, γ * y ∈ volBoxG := by
  obtain ⟨m, hm1, hm2⟩ := vbx_round1 y.y2
  obtain ⟨p, hp1, hp2⟩ := vbx_round1 y.y3
  obtain ⟨n, hn, hn1, hn2⟩ := vbx_round4 y.y4 m
  obtain ⟨r, hr, hr1, hr2⟩ := vbx_round4 y.y5 p
  obtain ⟨v, hv1, hv2⟩ := vbx_round1 (y.y6 + 2 * m * y.y5 + 2 * p * y.y4)
  obtain ⟨u, hu, hu1, hu2⟩ := vbx_round4 (y.y1 + 2 * m * y.y3 + 2 * n * y.y5) v
  have hγ : gam u v m n p r ∈ Gamma := gam_mem (by omega) (by omega) (by omega)
  refine ⟨gam u v m n p r, hγ, ?_⟩
  simp only [volBoxG, Set.mem_setOf_eq, H.mul_y1, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5,
    H.mul_y6, gam]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem prod_bd {a b A B : ℝ} (ha : 0 ≤ a) (ha' : a ≤ A) (hb : 0 ≤ b) (hb' : b ≤ B) :
    0 ≤ a * b ∧ a * b ≤ A * B :=
  ⟨mul_nonneg ha hb, mul_le_mul ha' hb' hb (by linarith)⟩

/-- Coordinates of `f₀⁻¹ f₁` for two points of the box are bounded by `100`. -/
theorem box_quot (a b : H) (ha : a ∈ volBoxG) (hb : b ∈ volBoxG) :
    |(a⁻¹ * b).y1| ≤ 100 ∧ |(a⁻¹ * b).y2| ≤ 100 ∧ |(a⁻¹ * b).y3| ≤ 100 ∧ |(a⁻¹ * b).y4| ≤ 100 ∧
      |(a⁻¹ * b).y5| ≤ 100 ∧ |(a⁻¹ * b).y6| ≤ 100 := by
  obtain ⟨a1, a1', a2, a2', a3, a3', a4, a4', a5, a5', a6, a6'⟩ := ha
  obtain ⟨b1, b1', b2, b2', b3, b3', b4, b4', b5, b5', b6, b6'⟩ := hb
  have p1 := prod_bd a2 a2' a3 a3'
  have p2 := prod_bd a4 a4' a5 a5'
  have p3 := prod_bd a2 a2' b3 b3'
  have p4 := prod_bd a4 a4' b5 b5'
  have p5 := prod_bd a2 a2' a5 a5'
  have p6 := prod_bd a3 a3' a4 a4'
  have p7 := prod_bd a2 a2' b5 b5'
  have p8 := prod_bd a3 a3' b4 b4'
  simp only [H.mul_y1, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6, H.inv_y1, H.inv_y2, H.inv_y3, H.inv_y4,
    H.inv_y5, H.inv_y6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2,
    p5.1, p5.2, p6.1, p6.2, p7.1, p7.2, p8.1, p8.2]

/-- **Relative position**: `h₀ · x = γ · h` with `γ ∈ Γ` and `x` of bounded coordinates. -/
theorem rel (h0 h : H) : ∃ γ ∈ Gamma, ∃ x : H, h0 * x = γ * h ∧
    |x.y1| ≤ 100 ∧ |x.y2| ≤ 100 ∧ |x.y3| ≤ 100 ∧ |x.y4| ≤ 100 ∧ |x.y5| ≤ 100 ∧ |x.y6| ≤ 100 := by
  obtain ⟨g0, hg0, hb0⟩ := box_gamma h0
  obtain ⟨g1, hg1, hb1⟩ := box_gamma h
  refine ⟨g0⁻¹ * g1, mul_mem (inv_mem hg0) hg1, (g0 * h0)⁻¹ * (g1 * h), ?_, box_quot _ _ hb0 hb1⟩
  group

/-- The horizontal vector (coframe units) with `toE6 (h₀ · x) = abxCFt P w (toE6 h₀) 1`. -/
noncomputable def W (P : Params) (x : H) : E6 :=
  WithLp.toLp 2 ![P.LT * (x.y1 - (x.y3 * x.y2 + x.y5 * x.y4) / 2), P.L2 * x.y2, P.L3 * x.y3, P.L2 * x.y4,
    P.L3 * x.y5, P.LT * (x.y6 - (x.y4 * x.y3 + x.y5 * x.y2) / 2)]

theorem toE6_0 (y : H) : (toE6 y) 0 = y.y1 := rfl
theorem toE6_1 (y : H) : (toE6 y) 1 = y.y2 := rfl
theorem toE6_2 (y : H) : (toE6 y) 2 = y.y3 := rfl
theorem toE6_3 (y : H) : (toE6 y) 3 = y.y4 := rfl
theorem toE6_4 (y : H) : (toE6 y) 4 = y.y5 := rfl
theorem toE6_5 (y : H) : (toE6 y) 5 = y.y6 := rfl

theorem W_eq (P : Params) (h0 x : H) : toE6 (h0 * x) = abxCFt P (W P x) (toE6 h0) 1 := by
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  have hT := P.LT_pos.ne'
  ext i
  fin_cases i <;> simp [abxCFt, W, toE6_0, toE6_1, toE6_2, toE6_3, toE6_4, toE6_5, H.mul_y1, H.mul_y2, H.mul_y3,
    H.mul_y4, H.mul_y5, H.mul_y6] <;> field_simp <;> ring

theorem hExpAt_W (P : Params) (h0 x : H) : hExpAt P h0 (W P x) = h0 * x := by
  unfold hExpAt
  rw [← W_eq, Equiv.symm_apply_apply]

/-- The chart vector with circle component `θ g_s/s` and horizontal part `W/s`. -/
noncomputable def vec (P : Params) (x : H) (θ s : ℝ) : E7 :=
  E7.ofFun (Fin.cons (θ * P.gs / s) (fun a : Fin 6 => W P x a / s))

theorem vec_coord0 (P : Params) (x : H) (θ s : ℝ) : E7.coord 0 (vec P x θ s) = θ * P.gs / s := by
  simp [vec]

theorem vec_coord_succ (P : Params) (x : H) (θ s : ℝ) (a : Fin 6) :
    E7.coord a.succ (vec P x θ s) = W P x a / s := by
  simp [vec]

theorem vec_v16 (P : Params) (x : H) (θ s : ℝ) (hs : s ≠ 0) : s • v16 (vec P x θ s) = W P x := by
  ext a
  simp only [v16, PiLp.smul_apply, smul_eq_mul]
  rw [vec_coord_succ]
  field_simp

theorem norm_le_sum_abs (v : E7) : ‖v‖ ≤ ∑ i, |E7.coord i v| := by
  conv_lhs => rw [E7.eq_sum_e v]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have : ‖E7.e i‖ = 1 := by
    have h : ‖E7.e i‖ ^ 2 = 1 := by
      rw [E7.norm_sq_eq]; simp [E7.coord_e, Finset.sum_ite_eq]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h]; norm_num)
  rw [this, mul_one]

/-- Norm of the chart vector: `‖v‖ ≤ (2π g_s + 61000 L)/s` when `L₂ = L₃ = L ≥ L_T`, `|θ| ≤ 2π`, `|xⁱ| ≤ 100`. -/
theorem vec_norm_le (P : Params) (x : H) (θ s : ℝ) (hs : 0 < s) (hθ : |θ| ≤ 2 * Real.pi)
    (hP : P.L2 = P.L3)
    (hx : |x.y1| ≤ 100 ∧ |x.y2| ≤ 100 ∧ |x.y3| ≤ 100 ∧ |x.y4| ≤ 100 ∧ |x.y5| ≤ 100 ∧ |x.y6| ≤ 100) :
    ‖vec P x θ s‖ ≤ (2 * Real.pi * P.gs + 61000 * P.L2) / s := by
  have hLT : P.LT ≤ P.L2 := by linarith [P.L2_ge, P.LT_pos]
  have hL2 := P.L2_pos
  have hLT0 := P.LT_pos
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hx
  have hW : ∀ a : Fin 6, |W P x a| ≤ 10100 * P.L2 := by
    intro a
    have h32 : |x.y3 * x.y2| ≤ 10000 := by
      rw [abs_mul]; nlinarith [abs_nonneg x.y3, abs_nonneg x.y2]
    have h54 : |x.y5 * x.y4| ≤ 10000 := by
      rw [abs_mul]; nlinarith [abs_nonneg x.y5, abs_nonneg x.y4]
    have h43 : |x.y4 * x.y3| ≤ 10000 := by
      rw [abs_mul]; nlinarith [abs_nonneg x.y4, abs_nonneg x.y3]
    have h52 : |x.y5 * x.y2| ≤ 10000 := by
      rw [abs_mul]; nlinarith [abs_nonneg x.y5, abs_nonneg x.y2]
    have e1 : |x.y1 - (x.y3 * x.y2 + x.y5 * x.y4) / 2| ≤ 10100 := by
      rw [abs_le] at h32 h54 x1 ⊢; constructor <;> linarith [h32.1, h32.2, h54.1, h54.2, x1.1, x1.2]
    have e6 : |x.y6 - (x.y4 * x.y3 + x.y5 * x.y2) / 2| ≤ 10100 := by
      rw [abs_le] at h43 h52 x6 ⊢; constructor <;> linarith [h43.1, h43.2, h52.1, h52.2, x6.1, x6.2]
    fin_cases a
    · simp only [W, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      show |P.LT * (x.y1 - (x.y3 * x.y2 + x.y5 * x.y4) / 2)| ≤ _
      rw [abs_mul, abs_of_pos hLT0]
      nlinarith [abs_nonneg (x.y1 - (x.y3 * x.y2 + x.y5 * x.y4) / 2)]
    · show |P.L2 * x.y2| ≤ _
      rw [abs_mul, abs_of_pos hL2]; nlinarith
    · show |P.L3 * x.y3| ≤ _
      rw [abs_mul, abs_of_pos (hP ▸ hL2)]; nlinarith
    · show |P.L2 * x.y4| ≤ _
      rw [abs_mul, abs_of_pos hL2]; nlinarith
    · show |P.L3 * x.y5| ≤ _
      rw [abs_mul, abs_of_pos (hP ▸ hL2)]; nlinarith
    · show |P.LT * (x.y6 - (x.y4 * x.y3 + x.y5 * x.y2) / 2)| ≤ _
      rw [abs_mul, abs_of_pos hLT0]
      nlinarith [abs_nonneg (x.y6 - (x.y4 * x.y3 + x.y5 * x.y2) / 2)]
  refine (norm_le_sum_abs _).trans ?_
  rw [Fin.sum_univ_succ]
  simp only [vec_coord0, vec_coord_succ]
  have hc0 : |θ * P.gs / s| ≤ 2 * Real.pi * P.gs / s := by
    rw [abs_div, abs_mul, abs_of_pos P.gs_pos, abs_of_pos hs]
    exact div_le_div_of_nonneg_right (by nlinarith [P.gs_pos]) hs.le
  have hsum : ∑ a : Fin 6, |W P x a / s| ≤ 60600 * P.L2 / s := by
    calc ∑ a : Fin 6, |W P x a / s| ≤ ∑ _a : Fin 6, 10100 * P.L2 / s := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          rw [abs_div, abs_of_pos hs]
          exact div_le_div_of_nonneg_right (hW a) hs.le
      _ = 60600 * P.L2 / s := by simp; ring
  have : 60600 * P.L2 / s ≤ 61000 * P.L2 / s :=
    div_le_div_of_nonneg_right (by nlinarith) hs.le
  calc _ ≤ 2 * Real.pi * P.gs / s + 61000 * P.L2 / s := by linarith
    _ = _ := by ring

/-! ### The circle action and the lift -/

theorem rot_step (I : ConstructionInput) (u : ℝ) (c : I.D.P) : I.D.rot (u + 2 * Real.pi) c = I.D.rot u c := by
  rw [I.D.rot_add, I.D.rot_two_pi]

theorem rot_int (I : ConstructionInput) (c : I.D.P) (a : ℝ) (n : ℤ) :
    I.D.rot (a + 2 * Real.pi * n) c = I.D.rot a c := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have e : a + 2 * Real.pi * ((n + 1 : ℤ) : ℝ) = (a + 2 * Real.pi * (n : ℝ)) + 2 * Real.pi := by push_cast; ring
    rw [e, rot_step]; exact ih
  | pred n ih =>
    have e : a + 2 * Real.pi * ((-(n : ℤ) - 1 : ℤ) : ℝ) + 2 * Real.pi = a + 2 * Real.pi * ((-(n : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [← ih, ← e, rot_step]

theorem rot_reduce (I : ConstructionInput) (t : ℝ) (c : I.D.P) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 2 * Real.pi ∧ I.D.rot θ c = I.D.rot t c := by
  have hpi := Real.pi_pos
  refine ⟨t - 2 * Real.pi * (⌈t / (2 * Real.pi)⌉ - 1 : ℤ), ?_, ?_, ?_⟩
  · have h := Int.ceil_lt_add_one (t / (2 * Real.pi))
    push_cast
    have : t / (2 * Real.pi) * (2 * Real.pi) = t := by field_simp
    nlinarith
  · have h := Int.le_ceil (t / (2 * Real.pi))
    push_cast
    have : t / (2 * Real.pi) * (2 * Real.pi) = t := by field_simp
    nlinarith
  · have := rot_int I c t (-(⌈t / (2 * Real.pi)⌉ - 1 : ℤ))
    rw [← this]
    congr 1; push_cast; ring

theorem bulkLift_spec (I : ConstructionInput) (d : BulkCover I.D) (y : H) (h : ∃ c : BulkCover I.D, bulkProj I.D c = y) :
    bulkProj I.D (bulkLift I d y) = y := by
  unfold bulkLift
  rw [dif_pos h]
  exact h.choose_spec

/-- **The covering lemma upstairs.** For every `q` there is a chart vector `v` (norm `≤ (2πg_s + 61000 L)/s`) whose
centre is a lift of the same point of `M` as `q`, and a point `y'` of `H` with base coordinates `Lᵢ y'ⁱ = Lᵢ yⁱ + s vⁱ`
and `rmin y' = r_M (bulkMap q)`. -/
theorem main (I : ConstructionInput) (hP : I.P.L2 = I.P.L3) (p₀ q : BulkCover I.D) (s : ℝ) (hs : 0 < s) :
    ∃ v : E7, ‖v‖ ≤ (2 * Real.pi * I.P.gs + 61000 * I.P.L2) / s ∧
      bulkMap I (mdlCentre I p₀ s v) = bulkMap I q ∧
      ∃ y' : H, WhBase I.P (bulkProj I.D p₀) y' s v ∧ rmin I.P.L2 I.P.L3 I.P.LT y' = I.rM (bulkMap I q) := by
  obtain ⟨γ, hγ, x, hxy, hx⟩ := rel (bulkProj I.D p₀) (bulkProj I.D q)
  let g : Pihat := ⟨L γ, Pi_le_Pihat (GammaP_le_Pi (L_mem_GammaP hγ))⟩
  have hq' : bulkProj I.D (g • q) = bulkProj I.D p₀ * x := by
    rw [abx_bulkProj_smul, hxy]; rfl
  set y0 := bulkProj I.D p₀ with hy0
  have hex : ∃ c : BulkCover I.D, bulkProj I.D c = y0 * x := ⟨g • q, hq'⟩
  set c' := bulkLift I p₀ (y0 * x) with hc'
  have hc'p : bulkProj I.D c' = y0 * x := bulkLift_spec I p₀ _ hex
  obtain ⟨t, ht⟩ := I.D.fibre_orbit c'.1 (g • q).1 (Subtype.ext (by
    have := hc'p.trans hq'.symm
    exact this))
  obtain ⟨θ, hθ0, hθ1, hθt⟩ := rot_reduce I t c'.1
  set v := vec I.P x θ s with hv
  have hv0 : v ≠ 0 := by
    intro h
    have hpos : 0 < E7.coord 0 v := by
      rw [hv, vec_coord0]; have := I.P.gs_pos; positivity
    rw [h] at hpos
    simp at hpos
  have hv16 : s • v16 v = W I.P x := vec_v16 I.P x θ s hs.ne'
  have hcent : mdlCentre I p₀ s v = g • q := by
    unfold mdlCentre
    rw [if_neg hv0, hv16, hExpAt_W]
    have h0 : s * E7.coord 0 v / I.P.gs = θ := by
      have := I.P.gs_pos.ne'
      rw [hv, vec_coord0]; field_simp
    rw [h0]
    apply Subtype.ext
    show I.D.rot θ c'.1 = (g • q).1
    rw [hθt, ht]
  refine ⟨v, ?_, ?_, y0 * x, ?_, ?_⟩
  · exact vec_norm_le I.P x θ s hs (by rw [abs_of_pos hθ0]; exact hθ1) hP hx
  · rw [hcent, bulkMap_invariant]
  · have c2 : E7.coord 2 v = I.P.L2 * x.y2 / s := by
      have := vec_coord_succ I.P x θ s 1
      simpa [W] using this
    have c3 : E7.coord 3 v = I.P.L3 * x.y3 / s := by
      have := vec_coord_succ I.P x θ s 2
      simpa [W] using this
    have c4 : E7.coord 4 v = I.P.L2 * x.y4 / s := by
      have := vec_coord_succ I.P x θ s 3
      simpa [W] using this
    have c5 : E7.coord 5 v = I.P.L3 * x.y5 / s := by
      have := vec_coord_succ I.P x θ s 4
      simpa [W] using this
    have h2 := I.P.L2_pos.ne'
    have h3 := I.P.L3_pos.ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [c2]; simp only [H.mul_y2]; field_simp
    · rw [c3]; simp only [H.mul_y3]; field_simp
    · rw [c4]; simp only [H.mul_y4]; field_simp
    · rw [c5]; simp only [H.mul_y5]; field_simp
  · rw [← hq', ← bulkMap_radius, bulkMap_invariant]

end CoverAux

end Approx
end EinsteinSmallDiameter
