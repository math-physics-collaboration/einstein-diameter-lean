import EinsteinSmallDiameter.Construction.NearPlaneDoubled2
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux2

/-!
# Lemma `nu_inj`: helper lemmas

Injectivity of `ν` modulo `Π_σ` (`NearPlaneDoubled3.nu_inj`) from the chart system. Steps: `nph_chartF_inj`
(`chartF` is injective), `nph_hopf_fibre` (fibres of the Hopf map are circles), `nph_lift_inj` (injectivity of
`lift` modulo `⟨i⟩`), `nph_same_family` (two tube points related by `Π̂` lie over the same family and `h`
preserves the radius), `nph_mem_coreGroup` (such an `h ∈ Π` is `Φ g Φ⁻¹` with `g ∈ Π_σ`), `nph_reduce`
(reduction of `Π̂` to `Π` by absorbing the reflection into `J`), and the core `nph_nuinj_core`.
-/

open scoped ContDiff Manifold
open Topology
open scoped Pointwise

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel



/-- `rPlane_Pihat` with the family of the image plane. -/
theorem nph_rPlane_Pihat {L2 L3 LT : ℝ} {π : Equiv.Perm H} (hπ : π ∈ Pihat) (p : PlaneIdx) :
    ∃ p' : PlaneIdx, p'.F = p.F ∧ ∀ y, rPlane L2 L3 LT p' ((π : H → H) y) = rPlane L2 L3 LT p y := by
  obtain ⟨ha, hb, hc⟩ := p.par
  obtain ⟨a', b', c', ha', hb', hc', hcore⟩ := Pihat_core (Phi_conj_mem hπ p.F) ha hb hc
  refine ⟨⟨p.F, a', b', c', ⟨ha', hb', hc'⟩⟩, rfl, fun y => ?_⟩
  have hw : (Phi p.F)⁻¹ (π y) = ((Phi p.F)⁻¹ * π * Phi p.F) ((Phi p.F)⁻¹ y) := by
    simp [Equiv.Perm.mul_apply]
  unfold rPlane
  congr 1
  rw [Xpl_fst, Xpl_snd, Xpl_thd, Xpl_fst, Xpl_snd, Xpl_thd]
  simp only []
  rw [hw]
  obtain ⟨h4, h5, h6⟩ := hcore ((Phi p.F)⁻¹ y)
  set z := (Phi p.F)⁻¹ y
  set w := ((Phi p.F)⁻¹ * π * Phi p.F) z
  have e4 : (L2 * w.y4 - L2 * (a' : ℝ)) ^ 2 = (L2 * z.y4 - L2 * (p.a : ℝ)) ^ 2 := by
    calc _ = (L2 * (w.y4 - a')) ^ 2 := by ring
      _ = (L2 * (z.y4 - p.a)) ^ 2 := by rcases h4 with h | h <;> rw [h] <;> ring
      _ = _ := by ring
  have e5 : (L3 * w.y5 - L3 * (b' : ℝ)) ^ 2 = (L3 * z.y5 - L3 * (p.b : ℝ)) ^ 2 := by
    calc _ = (L3 * (w.y5 - b')) ^ 2 := by ring
      _ = (L3 * (z.y5 - p.b)) ^ 2 := by rcases h5 with h | h <;> rw [h] <;> ring
      _ = _ := by ring
  have e6 : (LT * (w.y6 - c' - w.y2 * (w.y5 - b') - w.y3 * (w.y4 - a'))) ^ 2 =
      (LT * (z.y6 - p.c - z.y2 * (z.y5 - p.b) - z.y3 * (z.y4 - p.a))) ^ 2 := by
    rcases h6 with h | h <;> rw [h] <;> ring
  rw [e4, e5, e6]

/-- `chartF` is injective in `(n, X)`. -/
theorem nph_chartF_inj (P : Params) (Fm : Fam) {n X n' X' : E3} (h : chartF P Fm n X = chartF P Fm n' X') :
    n = n' ∧ X = X' := by
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have hT := P.LT_pos
  have h1 := (Phi Fm).injective h
  simp only [prodChart, H.ext_iff] at h1
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h1
  have f0 : X 0 = X' 0 := by field_simp at e4; linarith
  have f1 : X 1 = X' 1 := by field_simp at e5; linarith
  have e4' : X 0 / P.L2 = X' 0 / P.L2 := e4
  have e5' : X 1 / P.L3 = X' 1 / P.L3 := e5
  have f2' : X 2 / P.LT = X' 2 / P.LT := by
    rw [e2, e3, ← e4', ← e5'] at e6; linarith
  have f2 : X 2 = X' 2 := by field_simp at f2'; linarith
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp_all




theorem nph_unit_exp {w : ℂ} (hw : Complex.normSq w = 1) : ∃ α : ℝ, w = Complex.exp (α * Complex.I) := by
  have hn : ‖w‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at hw
    have := norm_nonneg w
    nlinarith
  refine ⟨Complex.arg w, ?_⟩
  have := Complex.norm_mul_exp_arg_mul_I w
  rw [hn] at this
  simpa using this.symm

theorem nph_hopf_aux {u v u' v' : ℂ} (hu : Complex.normSq u = Complex.normSq u')
    (hv : Complex.normSq v = Complex.normSq v') (huv : u * (starRingEnd ℂ) v = u' * (starRingEnd ℂ) v')
    (hne : u ≠ 0 ∨ v ≠ 0) :
    ∃ α : ℝ, u' = Complex.exp (α * Complex.I) * u ∧ v' = Complex.exp (α * Complex.I) * v := by
  rcases hne with h | h
  · set w := u' / u with hw
    have hu0 : Complex.normSq u ≠ 0 := by simpa using h
    have hu0' : u' ≠ 0 := by
      intro h0; rw [h0] at hu; simp at hu; exact h hu
    have hwn : Complex.normSq w = 1 := by
      rw [hw, map_div₀, ← hu, div_self hu0]
    obtain ⟨α, hα⟩ := nph_unit_exp hwn
    have e1 : u' = w * u := by rw [hw]; field_simp
    refine ⟨α, by rw [← hα]; exact e1, ?_⟩
    rw [← hα]
    have hc : (starRingEnd ℂ) v = w * (starRingEnd ℂ) v' := by
      have : u * (starRingEnd ℂ) v = u * (w * (starRingEnd ℂ) v') := by
        rw [huv, e1]; ring
      exact mul_left_cancel₀ h this
    have hwc : w * (starRingEnd ℂ) w = 1 := by
      rw [Complex.mul_conj]; exact_mod_cast hwn
    have : (starRingEnd ℂ) v' = (starRingEnd ℂ) w * (starRingEnd ℂ) v := by
      calc (starRingEnd ℂ) v' = (starRingEnd ℂ) w * (w * (starRingEnd ℂ) v') := by
            rw [← mul_assoc, mul_comm _ w, hwc, one_mul]
        _ = _ := by rw [← hc]
    have h2 := congrArg (starRingEnd ℂ) this
    simpa using h2
  · set w := v' / v with hw
    have hv0 : Complex.normSq v ≠ 0 := by simpa using h
    have hwn : Complex.normSq w = 1 := by
      rw [hw, map_div₀, ← hv, div_self hv0]
    obtain ⟨α, hα⟩ := nph_unit_exp hwn
    have e1 : v' = w * v := by rw [hw]; field_simp
    refine ⟨α, ?_, by rw [← hα]; exact e1⟩
    rw [← hα]
    have hvc : (starRingEnd ℂ) v ≠ 0 := by simpa using h
    have hc : u * (starRingEnd ℂ) v = (u' * (starRingEnd ℂ) w) * (starRingEnd ℂ) v := by
      rw [huv, e1]; simp only [map_mul]; ring
    have h3 : u = u' * (starRingEnd ℂ) w := mul_right_cancel₀ hvc hc
    have hwc : w * (starRingEnd ℂ) w = 1 := by
      rw [Complex.mul_conj]; exact_mod_cast hwn
    calc u' = u' * (starRingEnd ℂ) w * w := by rw [mul_assoc, mul_comm _ w, hwc, mul_one]
      _ = w * u := by rw [← h3]; ring

/-- The fibres of the Hopf map `xh` on `ℂ² ∖ 0` are the `U(1)`-orbits. -/
theorem nph_hopf_fibre {z z' : C2} (h : xh z = xh z') (hz : z ≠ 0) :
    ∃ α : ℝ, z' = Complex.exp (α * Complex.I) • z := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [xh, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have h2' : Complex.normSq z.1 - Complex.normSq z.2 = Complex.normSq z'.1 - Complex.normSq z'.2 := by
    simpa [xh] using h2
  have huv : z.1 * (starRingEnd ℂ) z.2 = z'.1 * (starRingEnd ℂ) z'.2 := by
    apply Complex.ext
    · linarith
    · linarith
  have hsq : Complex.normSq z.1 * Complex.normSq z.2 = Complex.normSq z'.1 * Complex.normSq z'.2 := by
    have := congrArg Complex.normSq huv
    simpa [map_mul] using this
  -- (a + b)^2 = (a - b)^2 + 4ab
  have hs : (Complex.normSq z.1 + Complex.normSq z.2) ^ 2 = (Complex.normSq z'.1 + Complex.normSq z'.2) ^ 2 := by
    linear_combination (Complex.normSq z.1 - Complex.normSq z.2 + (Complex.normSq z'.1 - Complex.normSq z'.2)) * h2' + 4 * hsq
  have hs' : Complex.normSq z.1 + Complex.normSq z.2 = Complex.normSq z'.1 + Complex.normSq z'.2 := by
    have a1 := Complex.normSq_nonneg z.1
    have a2 := Complex.normSq_nonneg z.2
    have b1 := Complex.normSq_nonneg z'.1
    have b2 := Complex.normSq_nonneg z'.2
    nlinarith
  have hu : Complex.normSq z.1 = Complex.normSq z'.1 := by linarith
  have hv : Complex.normSq z.2 = Complex.normSq z'.2 := by linarith
  have hne : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hz (Prod.ext hc.1 hc.2)
  obtain ⟨α, h1', h2''⟩ := nph_hopf_aux hu hv huv hne
  exact ⟨α, Prod.ext (by simpa using h1') (by simpa using h2'')⟩




theorem nph_I_pow (k : ℕ) :
    Complex.I ^ k = Complex.exp (((k : ℝ) * (Real.pi / 2) : ℝ) * Complex.I) := by
  have h : Complex.I ^ k = Complex.exp (Real.pi / 2 * Complex.I) ^ k := by
    rw [Complex.exp_pi_div_two_mul_I]
  rw [h, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem nph_exp_quarter (m : ℤ) : ∃ k : ℕ, Complex.exp (((m : ℝ) * (Real.pi / 2) : ℝ) * Complex.I) = Complex.I ^ k := by
  refine ⟨(m % 4).toNat, ?_⟩
  have h4 : 0 ≤ m % 4 := Int.emod_nonneg _ (by norm_num)
  have hk : (((m % 4).toNat : ℕ) : ℤ) = m % 4 := Int.toNat_of_nonneg h4
  rw [nph_I_pow]
  have hm : m = 4 * (m / 4) + m % 4 := by omega
  have hr : ((m : ℝ)) = 4 * ((m / 4 : ℤ) : ℝ) + (((m % 4).toNat : ℕ) : ℝ) := by
    have h5 : (m : ℤ) = 4 * (m / 4) + (((m % 4).toNat : ℕ) : ℤ) := by rw [hk]; exact hm
    exact_mod_cast h5
  have : (((m : ℝ) * (Real.pi / 2) : ℝ) * Complex.I) =
      (((m % 4).toNat : ℕ) : ℝ) * (Real.pi / 2) * Complex.I + ((m / 4 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hr]; push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  push_cast; rfl


/-- injectivity of the chart modulo `⟨i⟩`. -/
theorem nph_lift_inj {P : Params} {F' : Form2} (D : BulkDatum P F') (C : PreChart P D) (Fm : Fam)
    {n n2 : E3} {z z2 : C2} (hq : (n, z) ∈ tubeDom P) (hq2 : (n2, z2) ∈ tubeDom P)
    (h : C.lift Fm (n, z) = C.lift Fm (n2, z2)) : n = n2 ∧ ∃ k : ℕ, z2 = Complex.I ^ k • z := by
  have hg := P.gs_pos
  have p1 := C.lift_proj Fm _ hq
  have p2 := C.lift_proj Fm _ hq2
  have hc : chartF P Fm n (P.gs • Xt z) = chartF P Fm n2 (P.gs • Xt z2) := by
    rw [← p1, ← p2, h]
  obtain ⟨hn, hX⟩ := nph_chartF_inj P Fm hc
  subst hn
  refine ⟨rfl, ?_⟩
  have hXt : Xt z = Xt z2 := smul_right_injective _ hg.ne' hX
  have hxh : xh z = xh z2 := by
    have a0 := congrArg (fun v : E3 => v 0) hXt
    have a1 := congrArg (fun v : E3 => v 1) hXt
    have a2 := congrArg (fun v : E3 => v 2) hXt
    simp only [Xt] at a0 a1 a2
    ext i; fin_cases i
    · simpa using a2
    · simpa using a0
    · simpa using (neg_inj.1 a1)
  have hz0 : z ≠ 0 := by
    intro h0
    have := hq.1
    rw [h0] at this
    simp [sqNorm] at this
  obtain ⟨α, hα⟩ := nph_hopf_fibre hxh hz0
  have hrot : D.rot (4 * α) (C.lift Fm (n, z)) = C.lift Fm (n, z) := by
    rw [← C.lift_circle Fm (n, z) α hq]
    simp only []
    rw [← hα]; exact h.symm
  obtain ⟨m, hm⟩ := D.rot_free _ _ hrot
  have hα' : α = (m : ℝ) * (Real.pi / 2) := by linarith
  obtain ⟨k, hk⟩ := nph_exp_quarter m
  exact ⟨k, by rw [hα, hα', hk]⟩




/-- two points in tubes of base planes related by `h ∈ Π̂` force the same family and `h` to preserve the radius. -/
theorem nph_same_family (P : Params) {Fm Fm' : Fam} {n n' X X' : E3} (hX : ‖X‖ < P.r1) (hX' : ‖X'‖ < P.r1)
    {h : Equiv.Perm H} (hh : h ∈ Pihat) (he : chartF P Fm n X = h (chartF P Fm' n' X')) :
    Fm = Fm' ∧ ∀ y, rPlane P.L2 P.L3 P.LT (npdBase Fm) (h y) = rPlane P.L2 P.L3 P.LT (npdBase Fm) y := by
  obtain ⟨p', hF, hp'⟩ := nph_rPlane_Pihat (L2 := P.L2) (L3 := P.L3) (LT := P.LT) hh (npdBase Fm')
  have h1 : rPlane P.L2 P.L3 P.LT p' (chartF P Fm n X) = ‖X'‖ := by
    rw [he, hp', npdBase, npd_rPlane_chartF]
  have h2 : rPlane P.L2 P.L3 P.LT (npdBase Fm) (chartF P Fm n X) = ‖X‖ := npd_rPlane_chartF P Fm n X
  have hle := P.r1_le
  have hT := P.LT_pos
  have hpb : p' = npdBase Fm := by
    by_contra hne
    exact tubes_disjoint hT P.L2_ge P.L3_ge hne (chartF P Fm n X) (by rw [h1]; linarith) (by rw [h2]; linarith)
  have hFF : Fm = Fm' := by
    have : (npdBase Fm).F = (npdBase Fm').F := by rw [← hpb]; exact hF
    exact this
  subst hFF
  refine ⟨rfl, fun y => ?_⟩
  rw [hpb] at hp'
  exact hp' y

theorem nph_maps_plane (P : Params) (F : Fam) {h : Equiv.Perm H}
    (hr : ∀ y, rPlane P.L2 P.L3 P.LT (npdBase F) (h y) = rPlane P.L2 P.L3 P.LT (npdBase F) y)
    {x : H} (hx : x ∈ plane Fam.F0 0 0 0) : ((Phi F)⁻¹ * h * Phi F) x ∈ plane Fam.F0 0 0 0 := by
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have hT := P.LT_pos
  have hmem : ∀ y, y ∈ (npdBase F).toSet ↔ (Phi F)⁻¹ y ∈ plane Fam.F0 0 0 0 := by
    intro y
    constructor
    · rintro ⟨x', hx', rfl⟩
      have hx'' : x' ∈ plane Fam.F0 0 0 0 := hx'
      show (Phi F)⁻¹ (Phi F x') ∈ _
      simpa using hx''
    · intro h'
      exact ⟨_, h', Equiv.apply_symm_apply (Phi F) y⟩
  have e1 : Phi F x ∈ (npdBase F).toSet := (hmem _).2 (by simpa using hx)
  have e2 := (rPlane_eq_zero_iff h2 h3 hT (npdBase F) _).2 e1
  have e3 : rPlane P.L2 P.L3 P.LT (npdBase F) (h (Phi F x)) = 0 := by rw [hr, e2]
  have e4 := (rPlane_eq_zero_iff h2 h3 hT (npdBase F) _).1 e3
  have := (hmem _).1 e4
  simpa [Equiv.Perm.mul_apply] using this

theorem nph_mem_coreGroup (P : Params) (F : Fam) {h : Equiv.Perm H} (hPi : h ∈ Pi)
    (hr : ∀ y, rPlane P.L2 P.L3 P.LT (npdBase F) (h y) = rPlane P.L2 P.L3 P.LT (npdBase F) y) :
    (Phi F)⁻¹ * h * Phi F ∈ coreGroup := by
  have hr' : ∀ y, rPlane P.L2 P.L3 P.LT (npdBase F) (h⁻¹ y) = rPlane P.L2 P.L3 P.LT (npdBase F) y := by
    intro y
    have := hr (h⁻¹ y)
    rw [show h (h⁻¹ y) = y from by simp] at this
    exact this.symm
  refine Subgroup.mem_inf.2 ⟨nearPlane_phiConj_mem_Pi hPi F, ?_⟩
  rw [MulAction.mem_stabilizer_iff]
  have hinv : ((Phi F)⁻¹ * h * Phi F)⁻¹ = (Phi F)⁻¹ * h⁻¹ * Phi F := by group
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact nph_maps_plane P F hr hx
  · intro x hx
    refine ⟨((Phi F)⁻¹ * h⁻¹ * Phi F) x, nph_maps_plane P F hr' hx, ?_⟩
    show ((Phi F)⁻¹ * h * Phi F) (((Phi F)⁻¹ * h⁻¹ * Phi F) x) = x
    rw [← hinv]
    simp




theorem nph_norm_tube (P : Params) {n : E3} {z : C2} (hq : (n, z) ∈ tubeDom P) : ‖P.gs • Xt z‖ < P.r1 := by
  rw [norm_smul, npd_norm_Xt, Real.norm_of_nonneg P.gs_pos.le]; exact hq.2

theorem nph_tube_J (P : Params) {n : E3} {z : C2} (hq : (n, z) ∈ tubeDom P) : (n, Jq z) ∈ tubeDom P := by
  refine ⟨?_, ?_⟩ <;> simp only [npd_sqNorm_Jq0] <;> [exact hq.1; exact hq.2]

/-- the base point of `lift` is determined by the equation of lifts. -/
theorem nph_base_eq {P : Params} {F' : Form2} (D : BulkDatum P F') (C : PreChart P D) {Fm Fm' : Fam}
    {n n' : E3} {z z' : C2} (hq : (n, z) ∈ tubeDom P) (hq' : (n', z') ∈ tubeDom P) (h : Pihat)
    (hh : C.lift Fm (n, z) = D.lift h (C.lift Fm' (n', z'))) :
    chartF P Fm n (P.gs • Xt z) = h.1 (chartF P Fm' n' (P.gs • Xt z')) := by
  have h1 := congrArg (fun p => ((D.proj p : HcircOpens) : H)) hh
  simp only [D.proj_lift, actPihat_apply_coe] at h1
  rw [C.lift_proj Fm _ hq, C.lift_proj Fm' _ hq'] at h1
  exact h1

/-- reduction of the element `h ∈ Π̂` to `Π`, absorbing the reflection in `J`. -/
theorem nph_reduce {P : Params} {F' : Form2} (D : BulkDatum P F') (C : ChartSystem P D) {Fm Fm' : Fam}
    {n n' : E3} {z z' : C2} (hq' : (n', z') ∈ tubeDom P) (h : Pihat)
    (hh : C.lift Fm (n, z) = D.lift h (C.lift Fm' (n', z'))) :
    ∃ (z'' : C2) (h1 : Pihat), (z'' = z' ∨ z'' = Jq z') ∧ h1.1 ∈ Pi ∧
      C.lift Fm (n, z) = D.lift h1 (C.lift Fm' (n', z'')) := by
  by_cases hPi : h.1 ∈ Pi
  · exact ⟨z', h, Or.inl rfl, hPi, hh⟩
  · obtain ⟨g0, hw0, hg0⟩ := exists_reflection P Fm'
    have hg0n : g0.1 ∉ Pi := by
      intro hin
      have : wPihat g0 = 1 := by simp [wPihat, hin]
      rw [hw0] at this
      exact absurd this (by decide)
    have hg0i : (g0⁻¹).1 ∉ Pi := by
      intro hin
      apply hg0n
      have := inv_mem hin
      simpa using this
    have hPi1 : (h * g0⁻¹).1 ∈ Pi := by
      have := (mem_Pi_mul_iff h.2 (g0⁻¹).2).2 (iff_of_false hPi hg0i)
      exact this
    refine ⟨Jq z', h * g0⁻¹, Or.inr rfl, hPi1, ?_⟩
    rw [C.lift_sigma Fm' g0 hg0 (n', z') hq', ← D.lift_mul, hh]
    simp

/-- **Core of `nu_inj`.** -/
theorem nph_nuinj_core {P : Params} {F' : Form2} (D : BulkDatum P F') (C : ChartSystem P D) {Fm Fm' : Fam}
    {n n' : E3} {z z' : C2} (hq : (n, z) ∈ tubeDom P) (hq' : (n', z') ∈ tubeDom P) (h : Pihat)
    (hh : C.lift Fm (n, z) = D.lift h (C.lift Fm' (n', z'))) :
    Fm = Fm' ∧ ∃ (g : coreGroup) (L : C2 →L[ℝ] C2), (∀ w, sqNorm (L w) = sqNorm w) ∧
      (∀ w, L (Complex.I • w) = Complex.I • L w) ∧ (∀ w, L (Jq w) = Jq (L w)) ∧
      (∀ w, xh (L w) = Matrix.mulVec ((rho g : SO3) : Matrix (Fin 3) (Fin 3) ℝ) (xh w)) ∧
      coreN g.1 n' = n ∧ ∃ z'' : C2, (z'' = z' ∨ z'' = Jq z') ∧ ∃ k : ℕ, z = Complex.I ^ k • L z'' := by
  obtain ⟨z'', h1, hz'', hPi1, hh1⟩ := nph_reduce D C hq' h hh
  have hq'' : (n', z'') ∈ tubeDom P := by
    rcases hz'' with rfl | rfl
    · exact hq'
    · exact nph_tube_J P hq'
  have he := nph_base_eq D C.toPreChart hq hq'' h1 hh1
  obtain ⟨hF, hr⟩ := nph_same_family P (nph_norm_tube P hq) (nph_norm_tube P hq'') h1.2 he
  subst hF
  refine ⟨rfl, ?_⟩
  have hg := nph_mem_coreGroup P Fm hPi1 hr
  let g : coreGroup := ⟨_, hg⟩
  obtain ⟨L, hL1, hL2, hL3, hL4⟩ := npd_exists_L g
  obtain ⟨h2, hh2, hlift⟩ := C.lift_pi Fm g L hL1 hL2 hL3 hL4 (n', z'') hq''
  have hh2' : h2 = h1 := by
    apply Subtype.ext
    rw [hh2]
    show Phi Fm * ((Phi Fm)⁻¹ * h1.1 * Phi Fm) * (Phi Fm)⁻¹ = h1.1
    group
  subst hh2'
  have hqL : (coreN g.1 n', L z'') ∈ tubeDom P := by
    refine ⟨?_, ?_⟩
    · show 0 < sqNorm (L z''); rw [hL1]; exact hq''.1
    · show P.gs * sqNorm (L z'') < P.r1; rw [hL1]; exact hq''.2
  obtain ⟨hn, k, hk⟩ := nph_lift_inj D C.toPreChart Fm hqL hq (hlift.trans hh1.symm)
  exact ⟨g, L, hL1, hL2, hL3, hL4, hn, z'', hz'', k, hk⟩


end EinsteinSmallDiameter.Construction.PrequantumCert
