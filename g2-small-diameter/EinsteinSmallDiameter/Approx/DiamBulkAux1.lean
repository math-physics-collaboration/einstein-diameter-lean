import EinsteinSmallDiameter.Assembly.DiameterH
import EinsteinSmallDiameter.Nil.Lattice

/-!
# Helpers for `bulk_chain`: moves in `H` with bounded coordinates

* `dbx_gamma_box`: every `y ∈ H` has a left translate `γ·y` (`γ ∈ Γ`) with all coordinates in `[-3,3]`;
* `dbx_escape_box`: after at most four moves of size `≤ 1/2` all coordinates stay in `[-20,20]`;
* `dbx_grid_moves`: the six grid moves of `Assembly.grid_moves` with explicit size bound `2048`
  (the proof of `Assembly.grid_moves` copied, the move list being part of the statement).
-/

namespace EinsteinSmallDiameter
namespace Approx
open Assembly Nil Construction

open Assembly

/-- All six coordinates of `y` are bounded by `N` in absolute value. -/
def DbxBox (N : ℝ) (y : Nil.H) : Prop :=
  |y.y1| ≤ N ∧ |y.y2| ≤ N ∧ |y.y3| ≤ N ∧ |y.y4| ≤ N ∧ |y.y5| ≤ N ∧ |y.y6| ≤ N

theorem dbx_box_mono {N N' : ℝ} {y : Nil.H} (h : DbxBox N y) (hN : N ≤ N') : DbxBox N' y :=
  ⟨h.1.trans hN, h.2.1.trans hN, h.2.2.1.trans hN, h.2.2.2.1.trans hN, h.2.2.2.2.1.trans hN,
    h.2.2.2.2.2.trans hN⟩

theorem dbx_ite_abs {τ t : ℝ} (c : Prop) [Decidable c] (h : |t| ≤ τ) :
    |(if c then t else 0)| ≤ τ := by
  split_ifs
  · exact h
  · simpa using (abs_nonneg t).trans h

theorem dbx_mul_ite_abs {τ t a N : ℝ} (c : Prop) [Decidable c] (h : |t| ≤ τ) (ha : |a| ≤ N) :
    |a * (if c then t else 0)| ≤ N * τ := by
  rw [abs_mul]
  exact mul_le_mul ha (dbx_ite_abs c h) (abs_nonneg _) ((abs_nonneg a).trans ha)

theorem dbx_move_box {N τ t : ℝ} {y : Nil.H} (h : DbxBox N y) (ht : |t| ≤ τ) (i : Fin 6) :
    DbxBox (N + τ + N * τ) (move y i t) := by
  have hN : 0 ≤ N := (abs_nonneg _).trans h.1
  have hτ : 0 ≤ τ := (abs_nonneg _).trans ht
  have hNτ : 0 ≤ N * τ := mul_nonneg hN hτ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have e0 := dbx_ite_abs (i = 0) ht
  have e1 := dbx_ite_abs (i = 1) ht
  have e2 := dbx_ite_abs (i = 2) ht
  have e3 := dbx_ite_abs (i = 3) ht
  have e4 := dbx_ite_abs (i = 4) ht
  have e5 := dbx_ite_abs (i = 5) ht
  have m2a := dbx_mul_ite_abs (i = 2) ht h2
  have m4a := dbx_mul_ite_abs (i = 4) ht h4
  have m2b := dbx_mul_ite_abs (i = 4) ht h2
  have m3b := dbx_mul_ite_abs (i = 3) ht h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mv_y1]
    have : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
      calc |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
        _ ≤ |a + b| + |c| + |d| := by gcongr; exact abs_add_le _ _
        _ ≤ |a| + |b| + |c| + |d| := by gcongr; exact abs_add_le _ _
    refine (this _ _ _ _).trans ?_
    by_cases hi2 : i = 2
    · by_cases hi4 : i = 4
      · simp [hi2] at hi4
      · have : |y.y4 * (if i = 4 then t else 0)| = 0 := by simp [hi4]
        have h0' : |(if i = 0 then t else 0)| = 0 := by simp [hi2]
        linarith
    · have : |y.y2 * (if i = 2 then t else 0)| = 0 := by simp [hi2]
      linarith
  · rw [mv_y2]; exact (abs_add_le _ _).trans (by linarith)
  · rw [mv_y3]; exact (abs_add_le _ _).trans (by linarith)
  · rw [mv_y4]; exact (abs_add_le _ _).trans (by linarith)
  · rw [mv_y5]; exact (abs_add_le _ _).trans (by linarith)
  · rw [mv_y6]
    have : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
      calc |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
        _ ≤ |a + b| + |c| + |d| := by gcongr; exact abs_add_le _ _
        _ ≤ |a| + |b| + |c| + |d| := by gcongr; exact abs_add_le _ _
    refine (this _ _ _ _).trans ?_
    by_cases hi4 : i = 4
    · by_cases hi3 : i = 3
      · simp [hi4] at hi3
      · have : |y.y3 * (if i = 3 then t else 0)| = 0 := by simp [hi3]
        have h0' : |(if i = 5 then t else 0)| = 0 := by simp [hi4]
        linarith
    · have : |y.y2 * (if i = 4 then t else 0)| = 0 := by simp [hi4]
      linarith

/-- Box bound along a list of moves of size `≤ 1/2`. -/
theorem dbx_run_box (ms : List (Fin 6 × ℝ)) (hms : ∀ m ∈ ms, |m.2| ≤ 1 / 2) :
    ∀ (N : ℝ) (y : Nil.H), DbxBox N y → DbxBox ((N + 1) * (3 / 2) ^ ms.length - 1) (runMoves y ms) := by
  induction ms with
  | nil => intro N y h; rw [runMoves_nil]; simpa using h
  | cons m ms ih =>
    intro N y h
    rw [runMoves_cons]
    have h1 := dbx_move_box h (hms m (by simp)) m.1
    have h2 := ih (fun m' hm' => hms m' (by simp [hm'])) _ _ h1
    refine dbx_box_mono h2 (le_of_eq ?_)
    simp only [List.length_cons, pow_succ]
    ring

theorem dbx_escape_box (ms : List (Fin 6 × ℝ)) (hl : ms.length ≤ 4) (hms : ∀ m ∈ ms, |m.2| ≤ 1 / 2)
    {y : Nil.H} (h : DbxBox 3 y) : DbxBox 20 (runMoves y ms) := by
  refine dbx_box_mono (dbx_run_box ms hms 3 y h) ?_
  have : (3 / 2 : ℝ) ^ ms.length ≤ (3 / 2) ^ 4 := pow_le_pow_right₀ (by norm_num) hl
  nlinarith


theorem dbx_round (a : ℝ) (par : ℤ) : ∃ n : ℤ, (n - par) % 2 = 0 ∧ |2 * (n : ℝ) + a| ≤ 3 := by
  have h := abs_sub_round (-a / 2)
  set n0 := round (-a / 2) with hn0
  by_cases hp : (n0 - par) % 2 = 0
  · refine ⟨n0, hp, ?_⟩
    have : 2 * (n0 : ℝ) + a = -2 * (-a / 2 - n0) := by ring
    rw [this, abs_mul]; norm_num; linarith
  · refine ⟨n0 + 1, by omega, ?_⟩
    have h2 := abs_le.1 h
    rw [abs_le]; push_cast
    constructor <;> nlinarith [h2.1, h2.2]

theorem dbx_round1 (a : ℝ) : ∃ n : ℤ, |2 * (n : ℝ) + a| ≤ 1 := by
  have h := abs_le.1 (abs_sub_round (-a / 2))
  refine ⟨round (-a / 2), ?_⟩
  rw [abs_le]; constructor <;> nlinarith [h.1, h.2]

theorem dbx_gamma_box (y : Nil.H) : ∃ γ ∈ Nil.Gamma, DbxBox 3 (γ * y) := by
  obtain ⟨m, hm⟩ := dbx_round1 y.y2
  obtain ⟨n, hn, hn'⟩ := dbx_round y.y4 m
  obtain ⟨p, hp⟩ := dbx_round1 y.y3
  obtain ⟨r, hr, hr'⟩ := dbx_round y.y5 p
  obtain ⟨u, hu⟩ := dbx_round1 (y.y1 + 2 * m * y.y3 + 2 * n * y.y5)
  obtain ⟨v, hv, hv'⟩ := dbx_round (y.y6 + 2 * m * y.y5 + 2 * p * y.y4) u
  refine ⟨Nil.gam u v m n p r, Nil.gam_mem (by omega) (by omega) (by omega), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Nil.H.mul_y1, Nil.H.mul_y2, Nil.H.mul_y3, Nil.H.mul_y4,
    Nil.H.mul_y5, Nil.H.mul_y6, Nil.gam]
  · refine (le_of_eq (by ring_nf)).trans (hu.trans (by norm_num))
  · linarith
  · linarith
  · linarith
  · linarith
  · refine (le_of_eq (by ring_nf)).trans hv'


theorem dbx_bnd {a b c d e A B C D E : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C)
    (hd : |d| ≤ D) (he : |e| ≤ E) : |a + b * c + d * e| ≤ A + B * C + D * E := by
  calc |a + b * c + d * e| ≤ |a + b * c| + |d * e| := abs_add_le _ _
    _ ≤ |a| + |b * c| + |d * e| := by gcongr; exact abs_add_le _ _
    _ ≤ A + B * C + D * E := by
      rw [abs_mul, abs_mul]
      have := mul_le_mul hb hc (abs_nonneg _) ((abs_nonneg _).trans hb)
      have := mul_le_mul hd he (abs_nonneg _) ((abs_nonneg _).trans hd)
      linarith

theorem dbx_grid_moves {L2 L3 LT : ℝ} (h2 : 0 < L2) (h3 : 0 < L3) {y y' : Nil.H} (hy : AllGood y)
    (hy' : AllGood y') (bx : DbxBox 20 y) (bx' : DbxBox 20 y') :
    ∃ ms : List (Fin 6 × ℝ), ms.length = 6 ∧ (∀ m ∈ ms, |m.2| ≤ 2048) ∧ runMoves y ms = y' ∧
      MovesStayIn {z | min L2 L3 / 4 ≤ rmin L2 L3 LT z} y ms := by
  obtain ⟨z4, hz4⟩ : ∃ z, z = move (move (move (move y 1 (y'.y2 - y.y2)) 2 (y'.y3 - y.y3)) 3 (y'.y4 - y.y4)) 4 (y'.y5 - y.y5) := ⟨_, rfl⟩
  obtain ⟨z5, hz5⟩ : ∃ z, z = move z4 0 (y'.y1 - z4.y1) := ⟨_, rfl⟩
  have f2 : z4.y2 = y'.y2 := by simp [hz4, mv_y2, mv_y3, mv_y4, mv_y5]
  have f3 : z4.y3 = y'.y3 := by simp [hz4, mv_y2, mv_y3, mv_y4, mv_y5]
  have f4 : z4.y4 = y'.y4 := by simp [hz4, mv_y2, mv_y3, mv_y4, mv_y5]
  have f5 : z4.y5 = y'.y5 := by simp [hz4, mv_y2, mv_y3, mv_y4, mv_y5]
  have g2 : z5.y2 = y'.y2 := by simp [hz5, mv_y2, f2]
  have g3 : z5.y3 = y'.y3 := by simp [hz5, mv_y3, f3]
  have g4 : z5.y4 = y'.y4 := by simp [hz5, mv_y4, f4]
  have g5 : z5.y5 = y'.y5 := by simp [hz5, mv_y5, f5]
  have g1 : z5.y1 = y'.y1 := by simp [hz5, mv_y1]
  have c4 : ∀ j : Fin 6, (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) → Good (bc j z4) := by
    intro j hj
    rcases hj with rfl | rfl | rfl | rfl <;> simp [bc, f2, f3, f4, f5] <;>
      first | exact hy'.1 | exact hy'.2.1 | exact hy'.2.2.1 | exact hy'.2.2.2
  have c5 : ∀ j : Fin 6, (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) → Good (bc j z5) := by
    intro j hj
    rw [hz5, bc_move j 0 hj]
    rcases hj with rfl | rfl | rfl | rfl <;> simpa using c4 _ (by simp)
  refine ⟨[(1, y'.y2 - y.y2), (2, y'.y3 - y.y3), (3, y'.y4 - y.y4), (4, y'.y5 - y.y5),
    (0, y'.y1 - z4.y1), (5, y'.y6 - z5.y6)], rfl, ?_, ?_, ?_⟩
  · have z1y : z4.y1 = y.y1 + y'.y2 * (y'.y3 - y.y3) + y'.y4 * (y'.y5 - y.y5) := by
      simp [hz4, mv_y1, mv_y2, mv_y3, mv_y4, mv_y5]
    have z6y : z5.y6 = y.y6 + y'.y3 * (y'.y4 - y.y4) + y'.y2 * (y'.y5 - y.y5) := by
      simp [hz5, hz4, mv_y6, mv_y2, mv_y3, mv_y4, mv_y5]
    have d : ∀ a b : ℝ, |a| ≤ 20 → |b| ≤ 20 → |a - b| ≤ 40 := fun a b ha hb => by
      have := abs_sub a b; linarith
    have t2 := d _ _ bx'.2.1 bx.2.1
    have t3 := d _ _ bx'.2.2.1 bx.2.2.1
    have t4 := d _ _ bx'.2.2.2.1 bx.2.2.2.1
    have t5 := d _ _ bx'.2.2.2.2.1 bx.2.2.2.2.1
    have B1 := dbx_bnd bx.1 bx'.2.1 t3 bx'.2.2.2.1 t5
    have B6 := dbx_bnd bx.2.2.2.2.2 bx'.2.2.1 t4 bx'.2.1 t5
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · linarith
    · linarith
    · show |y'.y1 - z4.y1| ≤ 2048
      rw [z1y]
      have := abs_sub y'.y1 (y.y1 + y'.y2 * (y'.y3 - y.y3) + y'.y4 * (y'.y5 - y.y5))
      linarith [bx'.1]
    · show |y'.y6 - z5.y6| ≤ 2048
      rw [z6y]
      have := abs_sub y'.y6 (y.y6 + y'.y3 * (y'.y4 - y.y4) + y'.y2 * (y'.y5 - y.y5))
      linarith [bx'.2.2.2.2.2]
  · simp only [runMoves_cons, runMoves_nil]
    rw [← hz4, ← hz5]
    ext
    · simp [mv_y1, g1]
    · simp [mv_y2, g2]
    · simp [mv_y3, g3]
    · simp [mv_y4, g4]
    · simp [mv_y5, g5]
    · simp [mv_y6]
  · simp only [MovesStayIn_cons_iff, MovesStayIn_nil, and_true]
    rw [← hz4, ← hz5]
    have hS : ∀ (i : Fin 6) (w : Nil.H), (∀ j : Fin 6, (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) → j ≠ i → Good (bc j w)) →
        w ∈ {z | min L2 L3 / 4 ≤ rmin L2 L3 LT z} := fun i w hw => rmin_ge_of_good_except h2 h3 i hw
    refine ⟨fun s hs => hS 1 _ ?_, fun s hs => hS 2 _ ?_, fun s hs => hS 3 _ ?_, fun s hs => hS 4 _ ?_,
      fun s hs => hS 0 _ ?_, fun s hs => hS 5 _ ?_⟩ <;> intro j hj hne <;>
      rw [bc_move j _ hj, if_neg (Ne.symm hne), add_zero]
    all_goals first | exact c4 j hj | exact c5 j hj | skip
    all_goals
      rcases hj with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hne
        | (simp [bc, mv_y2, mv_y3, mv_y4, mv_y5]
           first | exact hy.1 | exact hy.2.1 | exact hy.2.2.1 | exact hy.2.2.2
                 | exact hy'.1 | exact hy'.2.1 | exact hy'.2.2.1 | exact hy'.2.2.2)


end Approx
end EinsteinSmallDiameter
