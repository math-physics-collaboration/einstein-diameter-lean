import EinsteinSmallDiameter.Construction.PrequantumGroupDefs
import EinsteinSmallDiameter.Construction.PrequantumGroupAuxTables
import EinsteinSmallDiameter.Nil.Groups

/-!
# Normal words in `Perm H` (lemma `presentation_lift`, stage 3)

Every element of `Π` is a normal word `t₁^p t₂^q a^{x₀} ⋯ w^{x₅}` with `p, q ∈ {0,1}` (`exists_normal`), and
distinct normal vectors give distinct permutations (`WH_injective`).  The elements `L_γ` of the lattice are
written in the generators by `gam_as_hxn`; uniqueness uses the linear parts `Q k` of `Nil/Lattice.lean`.
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert
namespace GroupAux

open EinsteinSmallDiameter.Nil
open EinsteinSmallDiameter.Nil.Ix

/-- The normal word of `n` as a permutation of `H` (generators `piGen`). -/
def WH (n : Nrm) : Equiv.Perm H :=
  Nrm.W (piGen 0) (piGen 1) (piGen 2) (piGen 3) (piGen 4) (piGen 5) (piGen 6) (piGen 7) n 1

/-- The tables `WH n * piGen i = WH (rm_i n)` in `Perm H` (the relators hold in `Π`). -/
theorem tabW (i : Fin 8) (n : Nrm) (hn : n.IsN) : WH n * piGen i = WH (Nrm.rm i n) :=
  tabE piGen relators_trivial i n hn

theorem L_zpow_eq (h : ℤ → H) (h0 : h 0 = 1) (hs : ∀ k, h (k + 1) = h k * h 1) (k : ℤ) :
    L (h 1) ^ k = L (h k) := by
  refine Int.induction_on k ?_ ?_ ?_
  · rw [zpow_zero, h0, L_one]
  · intro i ih
    rw [zpow_add_one, ih, ← L_mul, ← hs]
  · intro i ih
    have e := hs (-(i : ℤ) - 1)
    rw [sub_add_cancel] at e
    rw [zpow_sub_one, ih, ← L_inv, ← L_mul]
    congr 1
    rw [e]; group

theorem zpow_of_L (g : Equiv.Perm H) (h : ℤ → H) (hg : g = L (h 1)) (h0 : h 0 = 1)
    (hs : ∀ k, h (k + 1) = h k * h 1) (k : ℤ) : g ^ k = L (h k) := by
  rw [hg]; exact L_zpow_eq h h0 hs k

theorem piGen_zpow2 (k : ℤ) : piGen 2 ^ k = L ⟨0, 2 * k, 0, 2 * k, 0, 0⟩ :=
  zpow_of_L _ (fun k : ℤ => (⟨0, 2 * (k : ℝ), 0, 2 * (k : ℝ), 0, 0⟩ : H))
    (by rw [show piGen 2 = L ⟨0, 2, 0, 2, 0, 0⟩ from rfl]; congr 1; ext <;> simp)
    (by ext <;> simp) (fun k => by ext <;> simp <;> ring) k

theorem piGen_zpow3 (k : ℤ) : piGen 3 ^ k = L ⟨0, 2 * k, 0, -2 * k, 0, 0⟩ :=
  zpow_of_L _ (fun k : ℤ => (⟨0, 2 * (k : ℝ), 0, -2 * (k : ℝ), 0, 0⟩ : H))
    (by rw [show piGen 3 = L ⟨0, 2, 0, -2, 0, 0⟩ from rfl]; congr 1; ext <;> simp)
    (by ext <;> simp) (fun k => by ext <;> simp <;> ring) k

theorem piGen_zpow4 (k : ℤ) : piGen 4 ^ k = L ⟨0, 0, 2 * k, 0, 2 * k, 0⟩ :=
  zpow_of_L _ (fun k : ℤ => (⟨0, 0, 2 * (k : ℝ), 0, 2 * (k : ℝ), 0⟩ : H))
    (by rw [show piGen 4 = L ⟨0, 0, 2, 0, 2, 0⟩ from rfl]; congr 1; ext <;> simp)
    (by ext <;> simp) (fun k => by ext <;> simp <;> ring) k

theorem piGen_zpow5 (k : ℤ) : piGen 5 ^ k = L ⟨0, 0, 2 * k, 0, -2 * k, 0⟩ :=
  zpow_of_L _ (fun k : ℤ => (⟨0, 0, 2 * (k : ℝ), 0, -2 * (k : ℝ), 0⟩ : H))
    (by rw [show piGen 5 = L ⟨0, 0, 2, 0, -2, 0⟩ from rfl]; congr 1; ext <;> simp)
    (by ext <;> simp) (fun k => by ext <;> simp <;> ring) k

theorem piGen_zpow6 (k : ℤ) : piGen 6 ^ k = L ⟨2 * k, 0, 0, 0, 0, 2 * k⟩ :=
  zpow_of_L _ (fun k : ℤ => (⟨2 * (k : ℝ), 0, 0, 0, 0, 2 * (k : ℝ)⟩ : H))
    (by rw [show piGen 6 = L ⟨2, 0, 0, 0, 0, 2⟩ from rfl]; congr 1; ext <;> simp)
    (by ext <;> simp) (fun k => by ext <;> simp <;> ring) k

theorem piGen_zpow7 (k : ℤ) : piGen 7 ^ k = L ⟨2 * k, 0, 0, 0, 0, -2 * k⟩ :=
  zpow_of_L _ (fun k : ℤ => (⟨2 * (k : ℝ), 0, 0, 0, 0, -2 * (k : ℝ)⟩ : H))
    (by rw [show piGen 7 = L ⟨2, 0, 0, 0, 0, -2⟩ from rfl]; congr 1; ext <;> simp)
    (by ext <;> simp) (fun k => by ext <;> simp <;> ring) k

/-- The lattice element `a^{x₀} b^{x₁} c^{x₂} d^{x₃} z^{x₄} w^{x₅}` of the normal vector, as `gam u v m n p r`. -/
def hxn (x0 x1 x2 x3 x4 x5 : ℤ) : H :=
  gam (4 * (x0 * x2 + x1 * x3) + x4 + x5) (2 * ((x0 + x1) * (x2 - x3)) + x4 - x5)
    (x0 + x1) (x0 - x1) (x2 + x3) (x2 - x3)

theorem hxn_mem (x0 x1 x2 x3 x4 x5 : ℤ) : hxn x0 x1 x2 x3 x4 x5 ∈ Gamma :=
  gam_mem (by omega) (by omega) (by omega)

theorem GG_piGen (x0 x1 x2 x3 x4 x5 : ℤ) :
    (piGen 2) ^ x0 * ((piGen 3) ^ x1 * ((piGen 4) ^ x2 * ((piGen 5) ^ x3 *
      ((piGen 6) ^ x4 * ((piGen 7) ^ x5 * 1))))) = L (hxn x0 x1 x2 x3 x4 x5) := by
  simp only [piGen_zpow2, piGen_zpow3, piGen_zpow4, piGen_zpow5, piGen_zpow6, piGen_zpow7, mul_one,
    ← L_mul]
  congr 1
  ext <;> simp [hxn, gam] <;> ring

theorem WH_eq (n : Nrm) (hn : n.IsN) : ∃ k : Ix,
    ((k = i0 ∧ n.p = 0 ∧ n.q = 0) ∨ (k = i1 ∧ n.p = 1 ∧ n.q = 0) ∨ (k = i2 ∧ n.p = 0 ∧ n.q = 1) ∨
      (k = i3 ∧ n.p = 1 ∧ n.q = 1)) ∧
    WH n = Q k * L (hxn n.x0 n.x1 n.x2 n.x3 n.x4 n.x5) := by
  obtain ⟨p, q, x0, x1, x2, x3, x4, x5⟩ := n
  simp only [Nrm.IsN] at hn
  obtain ⟨hp, hq⟩ := hn
  have hG := GG_piGen x0 x1 x2 x3 x4 x5
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · refine ⟨i0, Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
    simp only [WH, Nrm.W, zpow_zero, one_mul]
    rw [hG, Q_i0, one_mul]
  · refine ⟨i2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), ?_⟩
    simp only [WH, Nrm.W, zpow_zero, zpow_one, one_mul]
    rw [hG, Q_i2]; rfl
  · refine ⟨i1, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), ?_⟩
    simp only [WH, Nrm.W, zpow_zero, zpow_one, one_mul]
    rw [hG, Q_i1]; rfl
  · refine ⟨i3, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), ?_⟩
    simp only [WH, Nrm.W, zpow_one]
    rw [hG, Q_i3, mul_assoc]; rfl

theorem gam_inj {u v m n p r u' v' m' n' p' r' : ℤ}
    (h : gam u v m n p r = gam u' v' m' n' p' r') :
    u = u' ∧ v = v' ∧ m = m' ∧ n = n' ∧ p = p' ∧ r = r' := by
  have h1 : (u : ℝ) = u' := by have := congrArg H.y1 h; simp only [gam] at this; linarith
  have h2 : (m : ℝ) = m' := by have := congrArg H.y2 h; simp only [gam] at this; linarith
  have h3 : (p : ℝ) = p' := by have := congrArg H.y3 h; simp only [gam] at this; linarith
  have h4 : (n : ℝ) = n' := by have := congrArg H.y4 h; simp only [gam] at this; linarith
  have h5 : (r : ℝ) = r' := by have := congrArg H.y5 h; simp only [gam] at this; linarith
  have h6 : (v : ℝ) = v' := by have := congrArg H.y6 h; simp only [gam] at this; linarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h6, by exact_mod_cast h2, by exact_mod_cast h4,
    by exact_mod_cast h3, by exact_mod_cast h5⟩

theorem hxn_inj {x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : ℤ}
    (h : hxn x0 x1 x2 x3 x4 x5 = hxn y0 y1 y2 y3 y4 y5) :
    x0 = y0 ∧ x1 = y1 ∧ x2 = y2 ∧ x3 = y3 ∧ x4 = y4 ∧ x5 = y5 := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := gam_inj h
  obtain rfl : x0 = y0 := by omega
  obtain rfl : x1 = y1 := by omega
  obtain rfl : x2 = y2 := by omega
  obtain rfl : x3 = y3 := by omega
  refine ⟨rfl, rfl, rfl, rfl, by omega, by omega⟩

/-- Normal words are distinct permutations. -/
theorem WH_injective {n n' : Nrm} (hn : n.IsN) (hn' : n'.IsN) (h : WH n = WH n') : n = n' := by
  obtain ⟨k, hk, e⟩ := WH_eq n hn
  obtain ⟨k', hk', e'⟩ := WH_eq n' hn'
  have conj : ∀ (k : Ix) (x0 x1 x2 x3 x4 x5 : ℤ), ∃ γ ∈ Gamma,
      Q k * L (hxn x0 x1 x2 x3 x4 x5) = L γ * Q k := by
    intro k x0 x1 x2 x3 x4 x5
    obtain ⟨γ, hγ, e1⟩ := (mem_GammaP_iff _).mp (CC_Q k _ (hxn_mem x0 x1 x2 x3 x4 x5))
    exact ⟨γ, hγ, by rw [← e1]; group⟩
  obtain ⟨γ1, -, c1⟩ := conj k n.x0 n.x1 n.x2 n.x3 n.x4 n.x5
  obtain ⟨γ2, -, c2⟩ := conj k' n'.x0 n'.x1 n'.x2 n'.x3 n'.x4 n'.x5
  have hkk : k = k' := LQ_eq_index (by rw [← c1, ← c2, ← e, ← e', h])
  subst hkk
  have hpq : n.p = n'.p ∧ n.q = n'.q := by
    rcases hk with ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ <;>
    rcases hk' with ⟨h5, a', b'⟩ | ⟨h5, a', b'⟩ | ⟨h5, a', b'⟩ | ⟨h5, a', b'⟩ <;>
    first | exact ⟨by omega, by omega⟩ | cases h5
  have hL : L (hxn n.x0 n.x1 n.x2 n.x3 n.x4 n.x5) = L (hxn n'.x0 n'.x1 n'.x2 n'.x3 n'.x4 n'.x5) :=
    mul_left_cancel (a := Q k) (by rw [← e, ← e', h])
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hxn_inj (L_injective hL)
  obtain ⟨p, q, x0, x1, x2, x3, x4, x5⟩ := n
  obtain ⟨p', q', y0, y1, y2, y3, y4, y5⟩ := n'
  simp only at hpq a0 a1 a2 a3 a4 a5
  obtain ⟨rfl, rfl⟩ := hpq
  subst a0 a1 a2 a3 a4 a5
  rfl


theorem gam_congr {a b c d e f a' b' c' d' e' f' : ℤ} (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (h4 : d = d') (h5 : e = e') (h6 : f = f') : gam a b c d e f = gam a' b' c' d' e' f' := by
  subst h1 h2 h3 h4 h5 h6; rfl

/-- Every element `gam u v m n p r` of the lattice is `a^{x₀} ⋯ w^{x₅}` (`hxn`). -/
theorem gam_as_hxn {u v m n p r : ℤ} (h1 : (u - v) % 2 = 0) (h2 : (m - n) % 2 = 0)
    (h3 : (p - r) % 2 = 0) :
    ∃ x0 x1 x2 x3 x4 x5 : ℤ, hxn x0 x1 x2 x3 x4 x5 = gam u v m n p r := by
  obtain ⟨y1, hy1⟩ : ∃ y1 : ℤ, m - n = 2 * y1 := ⟨(m - n) / 2, by omega⟩
  obtain ⟨y3, hy3⟩ : ∃ y3 : ℤ, p - r = 2 * y3 := ⟨(p - r) / 2, by omega⟩
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = (n + y1) * (r + y3) + y1 * y3 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = (n + y1 + y1) * (r + y3 - y3) := ⟨_, rfl⟩
  obtain ⟨y5, hy5⟩ : ∃ y5 : ℤ, (u - 4 * K) - (v - 2 * M) = 2 * y5 :=
    ⟨((u - 4 * K) - (v - 2 * M)) / 2, by omega⟩
  refine ⟨n + y1, y1, r + y3, y3, u - 4 * K - y5, y5, ?_⟩
  exact gam_congr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- **Normal form (existence).** Every element of `Π` is a normal word. -/
theorem exists_normal {π : Equiv.Perm H} (hπ : π ∈ Pi) : ∃ n : Nrm, n.IsN ∧ π = WH n := by
  obtain ⟨γ, hγ, k, hk, rfl⟩ := Pi_subset_AsetPi hπ
  obtain ⟨u, v, m, n, p, r, rfl, h1, h2, h3⟩ := hγ
  obtain ⟨x0, x1, x2, x3, x4, x5, hx⟩ := gam_as_hxn h1 h2 h3
  rw [← hx]
  have hN0 : (⟨0, 0, x0, x1, x2, x3, x4, x5⟩ : Nrm).IsN := ⟨Or.inl rfl, Or.inl rfl⟩
  have hL : L (hxn x0 x1 x2 x3 x4 x5) = WH ⟨0, 0, x0, x1, x2, x3, x4, x5⟩ := by
    obtain ⟨k0, hk0, e0⟩ := WH_eq _ hN0
    rcases hk0 with ⟨rfl, -, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
    · rw [e0, Q_i0, one_mul]
    all_goals exact absurd h (by simp)
  rcases k with _ | _ | _ | _ | _ | _ | _ | _
  · exact ⟨_, hN0, by rw [hL, Q_i0, mul_one]⟩
  · exact ⟨_, Nrm.rm_isN 0 _ hN0, by rw [hL, Q_i1]; exact tabW 0 _ hN0⟩
  · exact ⟨_, Nrm.rm_isN 1 _ hN0, by rw [hL, Q_i2]; exact tabW 1 _ hN0⟩
  · exact ⟨_, Nrm.rm_isN 1 _ (Nrm.rm_isN 0 _ hN0), by
      rw [hL, Q_i3, ← mul_assoc, show theta1 = piGen 0 from rfl, tabW 0 _ hN0,
        show theta2 = piGen 1 from rfl]
      exact tabW 1 _ (Nrm.rm_isN 0 _ hN0)⟩
  all_goals simp [Ix.low] at hk

end GroupAux
end EinsteinSmallDiameter.Construction.PrequantumCert
