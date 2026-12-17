import EinsteinSmallDiameter.Nil.Free

/-!
# The fixed loci and the lemma on the planes (the table and the parity table)
-/

namespace EinsteinSmallDiameter.Nil

open H Ix

/-- Families: `F0 = σ`, `F3 = σθ₃`, `F1 = σθ₁`, `F2 = σθ₂`. -/
inductive Fam | F0 | F3 | F1 | F2
  deriving DecidableEq

open Fam

/-- Table of the lemma on the planes: the plane of family `F` with labels `(a,b,c)`:
`σ`: `y⁴=a, y⁵=b, y⁶=c`; `σθ₃`: `y²=a, y³=b, y⁶=c+a y⁵+b y⁴`;
`σθ₁`: `y²=a, y⁵=b, y¹=c+a y³`; `σθ₂`: `y³=a, y⁴=b, y¹=c+b y⁵`. -/
def plane : Fam → ℤ → ℤ → ℤ → Set H
  | F0, a, b, c => {y | y.y4 = a ∧ y.y5 = b ∧ y.y6 = c}
  | F3, a, b, c => {y | y.y2 = a ∧ y.y3 = b ∧ y.y6 = c + a * y.y5 + b * y.y4}
  | F1, a, b, c => {y | y.y2 = a ∧ y.y5 = b ∧ y.y1 = c + a * y.y3}
  | F2, a, b, c => {y | y.y3 = a ∧ y.y4 = b ∧ y.y1 = c + b * y.y5}

/-- Table of the lemma on the planes, column "parities of `(a,b,c)`":
`σ`: even, even, even; `σθ₃`: odd, odd, odd; `σθ₁`, `σθ₂`: even, odd, even. -/
def Fam.par : Fam → ℤ → ℤ → ℤ → Prop
  | F0, a, b, c => a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0
  | F3, a, b, c => a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1
  | F1, a, b, c => a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 0
  | F2, a, b, c => a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 0

/-- The family of fixed point set of the element `L_γ ∘ Q_k` for `k = i4,…,i7`
(`σ`, `σθ₁`, `σθ₂`, `σθ₃`, respectively). -/
def Fam.ofIx : Ix → Fam
  | i4 => F0 | i5 => F1 | i6 => F2 | i7 => F3 | _ => F0

/-- The fixed point set of a bijection. -/
def Fix (τ : Equiv.Perm H) : Set H := {y | τ y = y}

/-- Fixed points of `L_γ ∘ Q_{i4}`, `γ = gam u v m n p r` (family `σ`): the coordinate equations
`γ² = γ³ = 0`, `2γ¹ = γ⁴γ⁵`. -/
theorem fix_i4 {u v m n p r : ℤ} :
    (Fix (L (gam u v m n p r) * Q i4)).Nonempty → m = 0 ∧ p = 0 ∧ u = n * r := by
  rintro ⟨y, h⟩
  have e1 := congrArg H.y1 h
  have e2 := congrArg H.y2 h
  have e3 := congrArg H.y3 h
  have e4 := congrArg H.y4 h
  have e5 := congrArg H.y5 h
  simp [Fix, Q, sv, gA, gam] at e1 e2 e3 e4 e5
  have hm : (m : ℝ) = 0 := by first | exact_mod_cast e2 | linarith
  have hp : (p : ℝ) = 0 := by first | exact_mod_cast e3 | linarith
  have y5 : y.y5 = r := by linarith
  refine ⟨by exact_mod_cast hm, by exact_mod_cast hp, ?_⟩
  have : (u : ℝ) = n * r := by linear_combination (1 / 2) * e1 - y.y3 * hm + n * y5
  exact_mod_cast this

theorem fix_i4_eq {u v n r : ℤ} (hu : u = n * r) :
    Fix (L (gam u v 0 n 0 r) * Q i4) = plane F0 n r v := by
  ext y
  simp only [Fix, plane, Set.mem_ofPred_eq]
  have hu' : (u : ℝ) = n * r := by exact_mod_cast hu
  constructor
  · intro h
    have e4 := congrArg H.y4 h
    have e5 := congrArg H.y5 h
    have e6 := congrArg H.y6 h
    simp [Q, sv, gA, gam] at e4 e5 e6
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h4, h5, h6⟩
    ext <;> simp [Q, sv, gA, gam, h4, h5, h6]
    all_goals first | ring1 | linear_combination 2 * hu'

/-- Fixed points of `L_γ ∘ Q_{i5}` (family `σθ₁`): `p = -1`, `n = 0`, `v = m r`. -/
theorem fix_i5 {u v m n p r : ℤ} :
    (Fix (L (gam u v m n p r) * Q i5)).Nonempty → p = -1 ∧ n = 0 ∧ v = m * r := by
  rintro ⟨y, h⟩
  have e2 := congrArg H.y2 h
  have e3 := congrArg H.y3 h
  have e4 := congrArg H.y4 h
  have e5 := congrArg H.y5 h
  have e6 := congrArg H.y6 h
  simp [Q, sv, gA, gam, sv1] at e2 e3 e4 e5 e6
  have y5 : y.y5 = r := by linarith
  have hp : (p : ℝ) = -1 := by linarith
  have hn : (n : ℝ) = 0 := by first | exact_mod_cast e4 | linarith
  refine ⟨by exact_mod_cast hp, by exact_mod_cast hn, ?_⟩
  have : (v : ℝ) = m * r := by
    linear_combination (1 / 2) * e6 - y.y4 * hp + m * y5
  exact_mod_cast this

theorem fix_i5_eq {u v m r : ℤ} (hv : v = m * r) :
    Fix (L (gam u v m 0 (-1) r) * Q i5) = plane F1 m r (u + 2 * m) := by
  ext y
  simp only [Fix, plane, Set.mem_ofPred_eq]
  have hv' : (v : ℝ) = m * r := by exact_mod_cast hv
  constructor
  · intro h
    have e1 := congrArg H.y1 h
    have e2 := congrArg H.y2 h
    have e5 := congrArg H.y5 h
    simp [Q, sv, gA, gam, sv1] at e1 e2 e5
    have y2 : y.y2 = m := by linarith
    refine ⟨y2, by linarith, ?_⟩
    push_cast
    linarith
  · rintro ⟨h2, h5, h1⟩
    push_cast at h1
    ext <;> simp [Q, sv, gA, gam, sv1, h2, h5, h1]
    all_goals first | ring1 | linear_combination 2 * hv'

/-- Fixed points of `L_γ ∘ Q_{i6}` (family `σθ₂`): `m = -1`, `r = 0`, `v = p n`. -/
theorem fix_i6 {u v m n p r : ℤ} :
    (Fix (L (gam u v m n p r) * Q i6)).Nonempty → m = -1 ∧ r = 0 ∧ v = p * n := by
  rintro ⟨y, h⟩
  have e2 := congrArg H.y2 h
  have e3 := congrArg H.y3 h
  have e4 := congrArg H.y4 h
  have e5 := congrArg H.y5 h
  have e6 := congrArg H.y6 h
  simp [Q, sv, gA, gam, sv2] at e2 e3 e4 e5 e6
  have y3 : y.y3 = p := by linarith
  have y4 : y.y4 = n := by linarith
  have hm : (m : ℝ) = -1 := by linarith
  have hr : (r : ℝ) = 0 := by first | exact_mod_cast e5 | linarith
  refine ⟨by exact_mod_cast hm, by exact_mod_cast hr, ?_⟩
  have : (v : ℝ) = p * n := by
    linear_combination (1 / 2) * e6 - y.y5 * hm + p * y4 - y.y3 * 0
  exact_mod_cast this

theorem fix_i6_eq {u v p n : ℤ} (hv : v = p * n) :
    Fix (L (gam u v (-1) n p 0) * Q i6) = plane F2 p n u := by
  ext y
  simp only [Fix, plane, Set.mem_ofPred_eq]
  have hv' : (v : ℝ) = p * n := by exact_mod_cast hv
  constructor
  · intro h
    have e1 := congrArg H.y1 h
    have e3 := congrArg H.y3 h
    have e4 := congrArg H.y4 h
    simp [Q, sv, gA, gam, sv2] at e1 e3 e4
    have y3 : y.y3 = p := by linarith
    refine ⟨y3, by linarith, ?_⟩
    rw [y3] at e1
    linarith
  · rintro ⟨h3, h4, h1⟩
    ext <;> simp [Q, sv, gA, gam, sv2, h3, h4, h1]
    all_goals first | ring1 | linear_combination 2 * hv'

/-- Fixed points of `L_γ ∘ Q_{i7}` (family `σθ₃`): `n = 0`, `r = 0`, `u = (m-1)(p+1) - 2m`. -/
theorem fix_i7 {u v m n p r : ℤ} :
    (Fix (L (gam u v m n p r) * Q i7)).Nonempty →
      n = 0 ∧ r = 0 ∧ u = (m - 1) * (p + 1) - 2 * m := by
  rintro ⟨y, h⟩
  have e1 := congrArg H.y1 h
  have e2 := congrArg H.y2 h
  have e3 := congrArg H.y3 h
  have e4 := congrArg H.y4 h
  have e5 := congrArg H.y5 h
  simp [Q, sv, gA, gam, sv3] at e1 e2 e3 e4 e5
  have y3 : y.y3 = p + 1 := by linarith
  have hn : (n : ℝ) = 0 := by first | exact_mod_cast e4 | linarith
  have hr : (r : ℝ) = 0 := by first | exact_mod_cast e5 | linarith
  refine ⟨by exact_mod_cast hn, by exact_mod_cast hr, ?_⟩
  have : (u : ℝ) = (m - 1) * (p + 1) - 2 * m := by
    linear_combination (1 / 2) * e1 - (1 - m) * y3 - y.y5 * hn
  exact_mod_cast this

theorem fix_i7_eq {u v m p : ℤ} (hu : u = (m - 1) * (p + 1) - 2 * m) :
    Fix (L (gam u v m 0 p 0) * Q i7) = plane F3 (m - 1) (p + 1) v := by
  ext y
  simp only [Fix, plane, Set.mem_ofPred_eq]
  have hu' : (u : ℝ) = (m - 1) * (p + 1) - 2 * m := by exact_mod_cast hu
  constructor
  · intro h
    have e2 := congrArg H.y2 h
    have e3 := congrArg H.y3 h
    have e6 := congrArg H.y6 h
    simp [Q, sv, gA, gam, sv3] at e2 e3 e6
    have y2 : y.y2 = m - 1 := by linarith
    have y3 : y.y3 = p + 1 := by linarith
    refine ⟨by push_cast; linarith, by push_cast; linarith, ?_⟩
    push_cast
    linarith
  · rintro ⟨h2, h3, h6⟩
    push_cast at h2 h3
    ext <;> simp [Q, sv, gA, gam, sv3, h2, h3, h6]
    all_goals first | ring1 | linear_combination 2 * hu'


/-- The index `k` (among the last four pairs) belonging to a family. -/
def Fam.ix : Fam → Ix
  | F0 => i4 | F1 => i5 | F2 => i6 | F3 => i7

/-- Elements `L_γ ∘ Q_k` with `k` among the last four pairs lie in `Π̂ ∖ Π`. -/
theorem LQ_mem_high {γ : H} (hγ : γ ∈ Gamma) {k : Ix} (hk : k.low = false) :
    L γ * Q k ∈ Pihat ∧ L γ * Q k ∉ Pi := by
  have := lem_groups_c_decomposition.2.2.2.2 γ hγ k hk
  simpa [Q, mul_assoc] using this

/-- Lemma on the planes (table), first half, for a fixed element: if `L_γ ∘ Q_k` (`k` among the last
four pairs, `γ ∈ Γ`) has a fixed point then its fixed point set is a plane of the family
`Fam.ofIx k`, with labels of the stated parities. -/
theorem fix_LQ {γ : H} (hγ : γ ∈ Gamma) {k : Ix} (hk : k.low = false)
    (hne : (Fix (L γ * Q k)).Nonempty) :
    ∃ a b c : ℤ, (Fam.ofIx k).par a b c ∧ Fix (L γ * Q k) = plane (Fam.ofIx k) a b c := by
  obtain ⟨u, v, m, n, p, r, rfl, h1, h2, h3⟩ := hγ
  cases k
  all_goals first | (exfalso; revert hk; decide) | skip
  · obtain ⟨hm, hp, hu⟩ := fix_i4 hne
    subst hm hp
    obtain ⟨s, hs⟩ : ∃ s, n = 2 * s := ⟨n / 2, by omega⟩
    have hu2 : u = 2 * (s * r) := by rw [hu, hs]; ring
    refine ⟨n, r, v, by simp only [Fam.ofIx, Fam.par]; omega, fix_i4_eq hu⟩
  · obtain ⟨hp, hn, hv⟩ := fix_i5 hne
    subst hp hn
    obtain ⟨s, hs⟩ : ∃ s, m = 2 * s := ⟨m / 2, by omega⟩
    have hv2 : v = 2 * (s * r) := by rw [hv, hs]; ring
    exact ⟨m, r, u + 2 * m, by simp only [Fam.ofIx, Fam.par]; omega, fix_i5_eq hv⟩
  · obtain ⟨hm, hr, hv⟩ := fix_i6 hne
    subst hm hr
    obtain ⟨s, hs⟩ : ∃ s, p = 2 * s := ⟨p / 2, by omega⟩
    have hv2 : v = 2 * (s * n) := by rw [hv, hs]; ring
    exact ⟨p, n, u, by simp only [Fam.ofIx, Fam.par]; omega, fix_i6_eq hv⟩
  · obtain ⟨hn, hr, hu⟩ := fix_i7 hne
    subst hn hr
    obtain ⟨s, hs⟩ : ∃ s, m = 2 * s := ⟨m / 2, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t, p = 2 * t := ⟨p / 2, by omega⟩
    have hu2 : u = 2 * (2 * (s * t) + s - t - 2 * s) - 1 := by rw [hu, hs, ht]; ring
    exact ⟨m - 1, p + 1, v, by simp only [Fam.ofIx, Fam.par]; omega, fix_i7_eq hu⟩

/-- Lemma on the planes (table), converse half: every plane of the table, with labels of the stated
parities, is the fixed point set of an element `L_γ ∘ Q_k`, `k` among the last four pairs, with
`γ ∈ Γ`; this element is in `Π̂ ∖ Π`. -/
theorem fix_LQ_surj (F : Fam) (a b c : ℤ) (h : F.par a b c) :
    ∃ γ ∈ Gamma, Fix (L γ * Q F.ix) = plane F a b c := by
  cases F <;> simp only [Fam.par] at h
  · obtain ⟨ha, hb, hc⟩ := h
    obtain ⟨s, hs⟩ : ∃ s, a = 2 * s := ⟨a / 2, by omega⟩
    have hab : a * b = 2 * (s * b) := by rw [hs]; ring
    refine ⟨gam (a * b) c 0 a 0 b, gam_mem (by omega) (by omega) (by omega), ?_⟩
    exact fix_i4_eq rfl
  · obtain ⟨ha, hb, hc⟩ := h
    obtain ⟨s, hs⟩ : ∃ s, a = 2 * s + 1 := ⟨a / 2, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t, b = 2 * t + 1 := ⟨b / 2, by omega⟩
    have hab : a * b = 2 * (2 * (s * t) + s + t) + 1 := by rw [hs, ht]; ring
    refine ⟨gam (a * b - 2 * (a + 1)) c (a + 1) 0 (b - 1) 0,
      gam_mem (by omega) (by omega) (by omega), ?_⟩
    have := fix_i7_eq (u := a * b - 2 * (a + 1)) (v := c) (m := a + 1) (p := b - 1) (by ring)
    simpa [Fam.ix] using this
  · obtain ⟨ha, hb, hc⟩ := h
    obtain ⟨s, hs⟩ : ∃ s, a = 2 * s := ⟨a / 2, by omega⟩
    have hab : a * b = 2 * (s * b) := by rw [hs]; ring
    refine ⟨gam (c - 2 * a) (a * b) a 0 (-1) b, gam_mem (by omega) (by omega) (by omega), ?_⟩
    have := fix_i5_eq (u := c - 2 * a) (v := a * b) (m := a) (r := b) rfl
    simpa [Fam.ix] using this
  · obtain ⟨ha, hb, hc⟩ := h
    obtain ⟨s, hs⟩ : ∃ s, a = 2 * s := ⟨a / 2, by omega⟩
    have hab : a * b = 2 * (s * b) := by rw [hs]; ring
    refine ⟨gam c (a * b) (-1) b a 0, gam_mem (by omega) (by omega) (by omega), ?_⟩
    exact fix_i6_eq (u := c) (v := a * b) (p := a) (n := b) rfl

end EinsteinSmallDiameter.Nil
