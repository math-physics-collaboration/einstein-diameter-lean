import EinsteinSmallDiameter.Construction.NearPlane
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Topology of the punctured tube `{0 < g_s |z|² < r₁} ⊂ ℝ³ × ℂ²`: two star-convex pieces

The tube is the union of `Wpos` (`z ∉ ℝ_{≤0}·e`) and `Wneg` (`z ∉ ℝ_{≥0}·e`), `e = (1,0)`; each is star-convex
(centres `(0, ±a e)`), hence contractible, hence simply connected; the intersection `{z ∉ ℝ e}` is preconnected.
This replaces the (unavailable) simple connectedness of the tube.
-/

open scoped ContDiff Manifold
open Topology
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel

namespace EinsteinSmallDiameter.Construction.PrequantumCert

theorem nph1_sqNorm_eq (z : C2) :
    sqNorm z = z.1.re ^ 2 + z.1.im ^ 2 + z.2.re ^ 2 + z.2.im ^ 2 := by
  simp [sqNorm, Complex.normSq_apply]; ring

theorem nph1_continuous_sqNorm : Continuous sqNorm := by
  unfold sqNorm
  fun_prop

theorem nph1_sqNorm_pos {z : C2} (h : z ≠ 0) : 0 < sqNorm z := by
  rcases lt_or_eq_of_le (show 0 ≤ sqNorm z by rw [nph1_sqNorm_eq]; positivity) with h' | h'
  · exact h'
  · exfalso; apply h
    rw [nph1_sqNorm_eq] at h'
    have h1 : z.1.re = 0 := by nlinarith [sq_nonneg z.1.re, sq_nonneg z.1.im, sq_nonneg z.2.re, sq_nonneg z.2.im]
    have h2 : z.1.im = 0 := by nlinarith [sq_nonneg z.1.re, sq_nonneg z.1.im, sq_nonneg z.2.re, sq_nonneg z.2.im]
    have h3 : z.2.re = 0 := by nlinarith [sq_nonneg z.1.re, sq_nonneg z.1.im, sq_nonneg z.2.re, sq_nonneg z.2.im]
    have h4 : z.2.im = 0 := by nlinarith [sq_nonneg z.1.re, sq_nonneg z.1.im, sq_nonneg z.2.re, sq_nonneg z.2.im]
    exact Prod.ext (Complex.ext h1 h2) (Complex.ext h3 h4)

/-- `z ∈ ℝ_{≤0}·e`. -/
def NphBadNeg (z : C2) : Prop := z.2 = 0 ∧ z.1.im = 0 ∧ z.1.re ≤ 0
/-- `z ∈ ℝ_{≥0}·e`. -/
def NphBadPos (z : C2) : Prop := z.2 = 0 ∧ z.1.im = 0 ∧ 0 ≤ z.1.re

/-- the piece `z ∉ ℝ_{≤0} e` of the tube -/
def nphWpos (P : Params) : Set (E3 × C2) := {q | q ∈ tubeDom P ∧ ¬ NphBadNeg q.2}
/-- the piece `z ∉ ℝ_{≥0} e` of the tube -/
def nphWneg (P : Params) : Set (E3 × C2) := {q | q ∈ tubeDom P ∧ ¬ NphBadPos q.2}

theorem nph1_isOpen_tube (P : Params) : IsOpen (tubeDom P) := by
  have hc : Continuous (fun q : E3 × C2 => sqNorm q.2) := nph1_continuous_sqNorm.comp continuous_snd
  exact IsOpen.inter (isOpen_lt (f := fun _ : E3 × C2 => (0 : ℝ)) (g := fun q : E3 × C2 => sqNorm q.2)
      continuous_const hc)
    (isOpen_lt (f := fun q : E3 × C2 => P.gs * sqNorm q.2) (g := fun _ : E3 × C2 => P.r1)
      (continuous_const.mul hc) continuous_const)

theorem nph1_isClosed_badNeg : IsClosed {q : E3 × C2 | NphBadNeg q.2} := by
  unfold NphBadNeg
  refine (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const).inter
    ((isClosed_eq (Complex.continuous_im.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
      (isClosed_le (Complex.continuous_re.comp (continuous_fst.comp continuous_snd)) continuous_const))

theorem nph1_isClosed_badPos : IsClosed {q : E3 × C2 | NphBadPos q.2} := by
  unfold NphBadPos
  refine (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const).inter
    ((isClosed_eq (Complex.continuous_im.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_fst.comp continuous_snd))))

theorem nph1_isOpen_Wpos (P : Params) : IsOpen (nphWpos P) :=
  (nph1_isOpen_tube P).inter nph1_isClosed_badNeg.isOpen_compl

theorem nph1_isOpen_Wneg (P : Params) : IsOpen (nphWneg P) :=
  (nph1_isOpen_tube P).inter nph1_isClosed_badPos.isOpen_compl

theorem nph1_union (P : Params) : tubeDom P = nphWpos P ∪ nphWneg P := by
  ext q
  constructor
  · intro hq
    by_cases h : NphBadNeg q.2
    · right
      refine ⟨hq, fun h' => ?_⟩
      have : q.2.1 = 0 := Complex.ext (by simp; linarith [h.2.2, h'.2.2]) h.2.1
      have h0 : q.2 = 0 := Prod.ext this h.1
      have := hq.1
      rw [h0] at this
      simp [sqNorm] at this
    · exact Or.inl ⟨hq, h⟩
  · rintro (h | h) <;> exact h.1

theorem nph1_inter (P : Params) :
    nphWpos P ∩ nphWneg P = Set.univ ×ˢ {z : C2 | P.gs * sqNorm z < P.r1 ∧ ¬ (z.2 = 0 ∧ z.1.im = 0)} := by
  ext ⟨n, z⟩
  simp only [nphWpos, nphWneg, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and,
    tubeDom, NphBadNeg, NphBadPos]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, ⟨-, h4⟩⟩
    refine ⟨h2, fun ⟨a, b⟩ => ?_⟩
    rcases le_total z.1.re 0 with h | h
    · exact h3 ⟨a, b, h⟩
    · exact h4 ⟨a, b, h⟩
  · rintro ⟨h2, h3⟩
    have hz : z ≠ 0 := by
      rintro rfl; exact h3 ⟨rfl, rfl⟩
    have hpos := nph1_sqNorm_pos hz
    refine ⟨⟨⟨hpos, h2⟩, fun ⟨a, b, c⟩ => h3 ⟨a, b⟩⟩, ⟨hpos, h2⟩, fun ⟨a, b, c⟩ => h3 ⟨a, b⟩⟩

/-- convexity of `sqNorm` along a chord. -/
theorem nph1_sqNorm_convex (y c : C2) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α + β = 1) :
    sqNorm (α • c + β • y) ≤ α * sqNorm c + β * sqNorm y := by
  rw [nph1_sqNorm_eq, nph1_sqNorm_eq, nph1_sqNorm_eq]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have hα' : α = 1 - β := by linarith
  subst hα'
  nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (c.1.re - y.1.re)),
    mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (c.1.im - y.1.im)),
    mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (c.2.re - y.2.re)),
    mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (c.2.im - y.2.im))]

theorem nph1_tube_bound {gs r a2 S s α β : ℝ} (hg : 0 < gs) (ha : gs * a2 < r) (hy : gs * S < r)
    (hconv : s ≤ α * a2 + β * S) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α + β = 1) : gs * s < r := by
  have h1 : gs * s ≤ gs * (α * a2 + β * S) := mul_le_mul_of_nonneg_left hconv hg.le
  set m := min (r - gs * a2) (r - gs * S) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  have hm1 : m ≤ r - gs * a2 := min_le_left _ _
  have hm2 : m ≤ r - gs * S := min_le_right _ _
  have e1 : α * m ≤ α * (r - gs * a2) := mul_le_mul_of_nonneg_left hm1 hα
  have e2 : β * m ≤ β * (r - gs * S) := mul_le_mul_of_nonneg_left hm2 hβ
  have e3 : α * m + β * m = m := by rw [← add_mul, hab, one_mul]
  have e4 : α * r + β * r = r := by rw [← add_mul, hab, one_mul]
  have e5 : gs * (α * a2 + β * S) = α * (gs * a2) + β * (gs * S) := by ring
  nlinarith

theorem nph1_star_Wpos (P : Params) {a : ℝ} (ha : 0 < a) (ha' : P.gs * a ^ 2 < P.r1) :
    StarConvex ℝ ((0 : E3), (((a : ℝ) : ℂ), (0 : ℂ))) (nphWpos P) := by
  have hg := P.gs_pos
  rintro ⟨n, y⟩ ⟨⟨hy1, hy2⟩, hy3⟩ α β hα hβ hab
  have hc : sqNorm (((a : ℝ) : ℂ), (0 : ℂ)) = a ^ 2 := by simp [nph1_sqNorm_eq]
  have hconv := nph1_sqNorm_convex y (((a : ℝ) : ℂ), (0 : ℂ)) hα hβ hab
  rw [hc] at hconv
  have hcomp : (α • ((0 : E3), (((a : ℝ) : ℂ), (0 : ℂ))) + β • ((n, y) : E3 × C2)).2 =
      α • (((a : ℝ) : ℂ), (0 : ℂ)) + β • y := by simp
  have hnb : ¬ NphBadNeg (α • (((a : ℝ) : ℂ), (0 : ℂ)) + β • y) := by
    rintro ⟨h1, h2, h3⟩
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_zero, zero_add,
      Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re, Complex.ofReal_im, Complex.ofReal_re,
      smul_eq_mul, mul_zero] at h1 h2 h3
    rcases eq_or_lt_of_le hβ with hb | hb
    · have : α = 1 := by linarith
      subst this; rw [← hb] at h3; simp at h3; linarith
    · have e1 : y.2 = 0 := by
        rcases (smul_eq_zero.1 h1) with h | h
        · exact absurd h hb.ne'
        · exact h
      have e2 : y.1.im = 0 := by
        have : β * y.1.im = 0 := by simpa using h2
        exact (mul_eq_zero.1 this).resolve_left hb.ne'
      refine hy3 ⟨e1, e2, ?_⟩
      nlinarith [mul_pos ha hb, mul_nonneg hα ha.le]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := nph1_sqNorm_pos (z := α • (((a : ℝ) : ℂ), (0 : ℂ)) + β • y) (by
      intro h0; apply hnb; rw [h0]; simp [NphBadNeg])
    rw [hcomp]; exact this
  · rw [hcomp]
    exact nph1_tube_bound hg ha' hy2 hconv hα hβ hab
  · rw [hcomp]; exact hnb

theorem nph1_star_Wneg (P : Params) {a : ℝ} (ha : 0 < a) (ha' : P.gs * a ^ 2 < P.r1) :
    StarConvex ℝ ((0 : E3), (((-a : ℝ) : ℂ), (0 : ℂ))) (nphWneg P) := by
  have hg := P.gs_pos
  rintro ⟨n, y⟩ ⟨⟨hy1, hy2⟩, hy3⟩ α β hα hβ hab
  have hc : sqNorm (((-a : ℝ) : ℂ), (0 : ℂ)) = a ^ 2 := by simp [nph1_sqNorm_eq]
  have hconv := nph1_sqNorm_convex y (((-a : ℝ) : ℂ), (0 : ℂ)) hα hβ hab
  rw [hc] at hconv
  have hcomp : (α • ((0 : E3), (((-a : ℝ) : ℂ), (0 : ℂ))) + β • ((n, y) : E3 × C2)).2 =
      α • (((-a : ℝ) : ℂ), (0 : ℂ)) + β • y := by simp
  have hnb : ¬ NphBadPos (α • (((-a : ℝ) : ℂ), (0 : ℂ)) + β • y) := by
    rintro ⟨h1, h2, h3⟩
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_zero, zero_add,
      Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re, Complex.ofReal_im, Complex.ofReal_re,
      smul_eq_mul, mul_zero] at h1 h2 h3
    rcases eq_or_lt_of_le hβ with hb | hb
    · have : α = 1 := by linarith
      subst this; rw [← hb] at h3; simp at h3; linarith
    · have e1 : y.2 = 0 := by
        rcases (smul_eq_zero.1 h1) with h | h
        · exact absurd h hb.ne'
        · exact h
      have e2 : y.1.im = 0 := by
        have : β * y.1.im = 0 := by simpa using h2
        exact (mul_eq_zero.1 this).resolve_left hb.ne'
      refine hy3 ⟨e1, e2, ?_⟩
      nlinarith [mul_pos ha hb, mul_nonneg hα ha.le]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := nph1_sqNorm_pos (z := α • (((-a : ℝ) : ℂ), (0 : ℂ)) + β • y) (by
      intro h0; apply hnb; rw [h0]; simp [NphBadPos])
    rw [hcomp]; exact this
  · rw [hcomp]
    exact nph1_tube_bound hg ha' hy2 hconv hα hβ hab
  · rw [hcomp]; exact hnb

/-- a good radius `a` -/
theorem nph1_exists_a (P : Params) : ∃ a : ℝ, 0 < a ∧ P.gs * a ^ 2 < P.r1 := by
  have hg := P.gs_pos
  have h1 := P.r1_pos
  refine ⟨Real.sqrt (P.r1 / (2 * P.gs)), Real.sqrt_pos.2 (by positivity), ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  linarith

theorem nph1_Wpos_simplyConnected (P : Params) : SimplyConnectedSpace (nphWpos P) := by
  obtain ⟨a, ha, ha'⟩ := nph1_exists_a P
  have hne : (nphWpos P).Nonempty := by
    refine ⟨((0 : E3), (((a : ℝ) : ℂ), (0 : ℂ))), ⟨⟨?_, ?_⟩, ?_⟩⟩
    · simp [nph1_sqNorm_eq, ha]
    · simp [nph1_sqNorm_eq]; exact ha'
    · rintro ⟨-, -, h⟩; simp at h; linarith
  have := (nph1_star_Wpos P ha ha').contractibleSpace hne
  infer_instance

theorem nph1_Wneg_simplyConnected (P : Params) : SimplyConnectedSpace (nphWneg P) := by
  obtain ⟨a, ha, ha'⟩ := nph1_exists_a P
  have hne : (nphWneg P).Nonempty := by
    refine ⟨((0 : E3), (((-a : ℝ) : ℂ), (0 : ℂ))), ⟨⟨?_, ?_⟩, ?_⟩⟩
    · simp [nph1_sqNorm_eq, ha]
    · simp [nph1_sqNorm_eq]; exact ha'
    · rintro ⟨-, -, h⟩; simp at h; linarith
  have := (nph1_star_Wneg P ha ha').contractibleSpace hne
  infer_instance

theorem nph1_disc_preconnected {ρ : ℝ} :
    IsPreconnected {w : ℂ | w ≠ 0 ∧ Complex.normSq w < ρ} := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · have : {w : ℂ | w ≠ 0 ∧ Complex.normSq w < ρ} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _; exact hρ.trans (Complex.normSq_nonneg w)
    rw [this]; exact isPreconnected_empty
  have hs := Real.sqrt_pos.2 hρ
  have hcont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) := by fun_prop
  have himg := ((isPreconnected_Ioo (a := (0 : ℝ)) (b := Real.sqrt ρ)).prod
    (isPreconnected_univ (α := ℝ))).image _ hcont.continuousOn
  convert himg using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Ioo, Set.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨hw, hlt⟩
    refine ⟨‖w‖, Complex.arg w, ⟨norm_pos_iff.2 hw, ?_⟩, ?_⟩
    · rw [Complex.normSq_eq_norm_sq] at hlt
      exact Real.lt_sqrt (norm_nonneg _) |>.2 hlt
    · exact Complex.norm_mul_exp_arg_mul_I w
  · rintro ⟨r, θ, ⟨h0, h1⟩, rfl⟩
    have hn : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
    refine ⟨?_, ?_⟩
    · intro h; rw [h] at hn; simp at hn; linarith
    · rw [Complex.normSq_eq_norm_sq, hn]
      exact (Real.lt_sqrt h0.le).1 h1

/-- the slice `Y = {z ∈ ℂ² : g_s |z|² < r₁, z ∉ ℝ e}` of the intersection is preconnected. -/
theorem nph1_Y_preconnected (P : Params) :
    IsPreconnected {z : C2 | P.gs * sqNorm z < P.r1 ∧ ¬ (z.2 = 0 ∧ z.1.im = 0)} := by
  have hg := P.gs_pos
  obtain ⟨a, ha, ha'⟩ := nph1_exists_a P
  set ρ : ℝ := P.r1 / P.gs with hρ
  have hρ' : ∀ S : ℝ, P.gs * S < P.r1 ↔ S < ρ := fun S => by
    rw [hρ, lt_div_iff₀ hg, mul_comm]
  -- the line `{0} × (ℂ ∖ 0)`
  set T : Set C2 := (fun w : ℂ => ((0 : ℂ), w)) '' {w : ℂ | w ≠ 0 ∧ Complex.normSq w < ρ} with hT
  have hTpc : IsPreconnected T := nph1_disc_preconnected.image _ (by fun_prop)
  have hTY : ∀ w : ℂ, w ≠ 0 → Complex.normSq w < ρ →
      ((0 : ℂ), w) ∈ {z : C2 | P.gs * sqNorm z < P.r1 ∧ ¬ (z.2 = 0 ∧ z.1.im = 0)} := by
    intro w hw hlt
    refine ⟨(hρ' _).2 ?_, fun h => hw h.1⟩
    simpa [sqNorm] using hlt
  have hbase : ((0 : ℂ), (a : ℂ)) ∈ T := ⟨(a : ℂ), ⟨by exact_mod_cast ha.ne', by
    rw [Complex.normSq_ofReal]; have := (hρ' (a * a)).1 (by nlinarith); simpa using this⟩, rfl⟩
  refine isPreconnected_of_forall ((0 : ℂ), (a : ℂ)) fun y hy => ?_
  obtain ⟨hy1, hy2⟩ := hy
  have hnorm : ∀ z : C2, sqNorm z = Complex.normSq z.1 + Complex.normSq z.2 := fun z => rfl
  have hsmul : ∀ (α β : ℝ) (a b c d : ℂ), α • ((a, b) : C2) + β • ((c, d) : C2) =
      (α * a + β * c, α * b + β * d) := by
    intro α β a b c d
    simp [Prod.smul_mk, Complex.real_smul]
  by_cases h2 : y.2 = 0
  · -- y.2 = 0, y.1 not real
    obtain ⟨y1, y2⟩ := y
    simp only at h2 hy1 hy2
    subst h2
    have him : y1.im ≠ 0 := fun h => hy2 ⟨rfl, h⟩
    have hlt : Complex.normSq y1 < ρ := by
      have := (hρ' _).1 hy1; rw [hnorm] at this; simpa using this
    set δ : ℝ := Real.sqrt ((ρ - Complex.normSq y1) / 2) with hδ
    have hδpos : 0 < δ := Real.sqrt_pos.2 (by linarith)
    have hδsq : δ ^ 2 = (ρ - Complex.normSq y1) / 2 := Real.sq_sqrt (by linarith)
    have hn1 : 0 ≤ Complex.normSq y1 := Complex.normSq_nonneg _
    have hseg1 : segment ℝ ((y1, 0) : C2) (y1, (δ : ℂ)) ⊆
        {z : C2 | P.gs * sqNorm z < P.r1 ∧ ¬ (z.2 = 0 ∧ z.1.im = 0)} := by
      rintro z ⟨α, β, hα, hβ, hab, rfl⟩
      rw [hsmul]
      have hβ1 : β ≤ 1 := by linarith
      refine ⟨(hρ' _).2 ?_, fun h => ?_⟩
      · rw [hnorm]
        simp only [Complex.normSq_ofReal]
        have e : (α : ℂ) * y1 + β * y1 = y1 := by rw [← add_mul, ← Complex.ofReal_add, hab]; simp
        rw [e]
        simp only [mul_zero, add_zero, zero_add, Complex.normSq_ofReal, Complex.normSq_mul]
        nlinarith [mul_nonneg hβ hβ, sq_nonneg δ, mul_le_mul hβ1 hβ1 hβ zero_le_one]
      · have e : (α : ℂ) * y1 + β * y1 = y1 := by rw [← add_mul, ← Complex.ofReal_add, hab]; simp
        simp only at h
        rw [e] at h
        exact him h.2
    have hseg2 : segment ℝ ((y1, (δ : ℂ)) : C2) ((0 : ℂ), (δ : ℂ)) ⊆
        {z : C2 | P.gs * sqNorm z < P.r1 ∧ ¬ (z.2 = 0 ∧ z.1.im = 0)} := by
      rintro z ⟨α, β, hα, hβ, hab, rfl⟩
      rw [hsmul]
      have hα1 : α ≤ 1 := by linarith
      have e : (α : ℂ) * (δ : ℂ) + β * (δ : ℂ) = δ := by rw [← add_mul, ← Complex.ofReal_add, hab]; simp
      refine ⟨(hρ' _).2 ?_, fun h => ?_⟩
      · rw [hnorm]
        simp only
        rw [e]
        simp only [Complex.normSq_ofReal, mul_zero, add_zero, zero_add, Complex.normSq_mul]
        nlinarith [mul_nonneg hα hα, mul_le_mul hα1 hα1 hα zero_le_one, mul_nonneg hn1 (mul_nonneg hα hα)]
      · simp only at h
        rw [e] at h
        exact hδpos.ne' (by exact_mod_cast h.1)
    have hpT : ((0 : ℂ), (δ : ℂ)) ∈ T := ⟨(δ : ℂ), ⟨by exact_mod_cast hδpos.ne', by
      rw [Complex.normSq_ofReal]; nlinarith⟩, rfl⟩
    have hmseg1 : (y1, (δ : ℂ)) ∈ segment ℝ ((y1, 0) : C2) (y1, (δ : ℂ)) := right_mem_segment _ _ _
    have hmseg2 : (y1, (δ : ℂ)) ∈ segment ℝ ((y1, (δ : ℂ)) : C2) ((0 : ℂ), (δ : ℂ)) := left_mem_segment _ _ _
    have hpseg2 : ((0 : ℂ), (δ : ℂ)) ∈ segment ℝ ((y1, (δ : ℂ)) : C2) ((0 : ℂ), (δ : ℂ)) := right_mem_segment _ _ _
    refine ⟨T ∪ (segment ℝ ((y1, (δ : ℂ)) : C2) ((0 : ℂ), (δ : ℂ)) ∪ segment ℝ ((y1, 0) : C2) (y1, (δ : ℂ))), ?_,
      Or.inl hbase, Or.inr (Or.inr (left_mem_segment _ _ _)), ?_⟩
    · rintro z (⟨w, ⟨hw, hlt'⟩, rfl⟩ | hz | hz)
      · exact hTY w hw hlt'
      · exact hseg2 hz
      · exact hseg1 hz
    · have h21 : IsPreconnected (segment ℝ ((y1, (δ : ℂ)) : C2) ((0 : ℂ), (δ : ℂ)) ∪
          segment ℝ ((y1, 0) : C2) (y1, (δ : ℂ))) :=
        IsPreconnected.union _ hmseg2 hmseg1 (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected
      exact IsPreconnected.union _ hpT (Or.inl hpseg2) hTpc h21
  · obtain ⟨y1, y2⟩ := y
    simp only at h2 hy1 hy2
    have hn1 : 0 ≤ Complex.normSq y1 := Complex.normSq_nonneg _
    have hn2 : 0 ≤ Complex.normSq y2 := Complex.normSq_nonneg _
    have hlt2 : Complex.normSq y2 < ρ := by
      have := (hρ' _).1 hy1; rw [hnorm] at this; simp only at this; linarith
    have hseg : segment ℝ ((y1, y2) : C2) ((0 : ℂ), y2) ⊆
        {z : C2 | P.gs * sqNorm z < P.r1 ∧ ¬ (z.2 = 0 ∧ z.1.im = 0)} := by
      rintro z ⟨α, β, hα, hβ, hab, rfl⟩
      rw [hsmul]
      have hα1 : α ≤ 1 := by linarith
      have e : (α : ℂ) * y2 + β * y2 = y2 := by rw [← add_mul, ← Complex.ofReal_add, hab]; simp
      refine ⟨(hρ' _).2 ?_, fun h => ?_⟩
      · rw [hnorm]
        simp only
        rw [e]
        have := (hρ' _).1 hy1
        rw [hnorm] at this
        simp only [mul_zero, add_zero, Complex.normSq_mul, Complex.normSq_ofReal] at this ⊢
        nlinarith [mul_nonneg hα hα, mul_le_mul hα1 hα1 hα zero_le_one, mul_nonneg hn1 (mul_nonneg hα hα)]
      · simp only at h
        rw [e] at h
        exact h2 h.1
    have hpT : ((0 : ℂ), y2) ∈ T := ⟨y2, ⟨h2, hlt2⟩, rfl⟩
    refine ⟨T ∪ segment ℝ ((y1, y2) : C2) ((0 : ℂ), y2), ?_, Or.inl hbase, Or.inr (left_mem_segment _ _ _), ?_⟩
    · rintro z (⟨w, ⟨hw, hlt'⟩, rfl⟩ | hz)
      · exact hTY w hw hlt'
      · exact hseg hz
    · exact IsPreconnected.union _ hpT (right_mem_segment _ _ _) hTpc (convex_segment _ _).isPreconnected

theorem nph1_inter_preconnected (P : Params) : IsPreconnected (nphWpos P ∩ nphWneg P) := by
  rw [nph1_inter]
  exact isPreconnected_univ.prod (nph1_Y_preconnected P)

end EinsteinSmallDiameter.Construction.PrequantumCert
