import EinsteinSmallDiameter.Approx.AtlasTransLiftAux1

/-!
# Path lifting through a raw chart, part 2 (R3; lemma `raw_lift`)

The lift on `B(p', r')` is obtained by growing balls: base (local inverse at `p'`), supremum (gluing the lifts on smaller
balls, unique on connected sets) and extension past the sphere `∂B(p', R)` (the lift has speed `≤ 1 + 4A⁵`, so `η(z_n)`
stays in a compact set; a cluster point `l` gives a local inverse `ν` of `ry` agreeing with `η` near the sphere).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The setting of the lift. -/
structure AtlSetup (c₀ A : ℝ) (D : G2Datum) (x y : D.M) (Φx Φy rx ry : E7 → D.M) (p' : E7) : Prop where
  hc : 0 < c₀
  hA : 0 < A
  hx : RawChart D c₀ A x Φx rx
  hy : RawChart D c₀ A y Φy ry
  hρ1 : D.ρ x / 2 ≤ D.ρ y
  hρ2 : D.ρ y ≤ 2 * D.ρ x
  hp : ‖p'‖ ≤ 3 / 2 * c₀
  hxp : rx p' = y

/-- Speed constant. -/
noncomputable def atlK (A : ℝ) : ℝ := 1 + 4 * A ^ 5

/-- Radius. -/
noncomputable def atlR (c₀ A : ℝ) : ℝ := c₀ / (4 * atlK A)

theorem atlK_ge {A : ℝ} (hA : 0 < A) : 1 ≤ atlK A := by
  unfold atlK; have := pow_pos hA 5; linarith

theorem atlR_pos {c₀ A : ℝ} (hc : 0 < c₀) (hA : 0 < A) : 0 < atlR c₀ A := by
  unfold atlR; have := atlK_ge hA; positivity

theorem atlR_le {c₀ A : ℝ} (hc : 0 < c₀) (hA : 0 < A) : atlR c₀ A ≤ c₀ / 4 := by
  unfold atlR
  have := atlK_ge hA
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem atlK_mul_R {c₀ A : ℝ} (hc : 0 < c₀) (hA : 0 < A) : atlK A * atlR c₀ A = c₀ / 4 := by
  unfold atlR
  have := atlK_ge hA
  field_simp

theorem AtlLift.mono {N : Type*} {c₀ : ℝ} {rx ry : E7 → N} {p' : E7} {ρ ρ' : ℝ} {η : E7 → E7}
    (h : AtlLift c₀ rx ry p' ρ η) (hρ : ρ' ≤ ρ) (hpos : 0 < ρ') : AtlLift c₀ rx ry p' ρ' η :=
  ⟨h.1.mono (ball_subset_ball hρ), fun q hq => h.2.1 q (ball_subset_ball hρ hq), h.2.2⟩

theorem atl_ballsub {c₀ A : ℝ} {D : G2Datum} {x y : D.M} {Φx Φy rx ry : E7 → D.M} {p' : E7}
    (S : AtlSetup c₀ A D x y Φx Φy rx ry p') {ρ : ℝ} (hρ : ρ ≤ c₀ / 4) :
    closedBall p' ρ ⊆ ball (0 : E7) (2 * c₀) := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  rw [mem_ball_zero_iff]
  have h1 : ‖z‖ ≤ ‖z - p'‖ + ‖p'‖ := by
    have := norm_add_le (z - p') p'; simpa using this
  have := S.hc; have := S.hp
  linarith

/-- Base: a lift on a small ball around `p'`. -/
theorem atl_base {c₀ A : ℝ} {D : G2Datum} {x y : D.M} {Φx Φy rx ry : E7 → D.M} {p' : E7}
    (S : AtlSetup c₀ A D x y Φx Φy rx ry p') :
    ∃ ρ > 0, ρ ≤ atlR c₀ A ∧ ∃ η, AtlLift c₀ rx ry p' ρ η := by
  have hR := atlR_pos S.hc S.hA
  have hRle := atlR_le S.hc S.hA
  have hp0 : p' ∈ ball (0 : E7) (2 * c₀) := atl_ballsub S hRle (mem_closedBall_self hR.le)
  have h00 : (0 : E7) ∈ ball (0 : E7) (2 * c₀) := mem_ball_self (by linarith [S.hc])
  obtain ⟨V, hV, hVsub, hinj, δ, hδ, hδsub, ν, hν, hν0, hνV⟩ :=
    atl_locinv S.hx S.hy h00 hp0 (by rw [S.hxp, S.hy.zero])
  refine ⟨min δ (atlR c₀ A), lt_min hδ hR, min_le_right _ _, ν, ?_, ?_, ?_⟩
  · exact hν.mono (ball_subset_ball (min_le_left _ _))
  · intro q hq
    have := hνV q (ball_subset_ball (min_le_left _ _) hq)
    exact ⟨hVsub this.1, this.2⟩
  · exact hν0

/-- Supremum: lifts on all smaller balls glue to a lift on `B(p', R)`. -/
theorem atl_sup {c₀ A : ℝ} {D : G2Datum} {x y : D.M} {Φx Φy rx ry : E7 → D.M} {p' : E7}
    (S : AtlSetup c₀ A D x y Φx Φy rx ry p') {R : ℝ} (hR : 0 < R)
    (h : ∀ ρ, 0 < ρ → ρ < R → ∃ η, AtlLift c₀ rx ry p' ρ η) :
    ∃ η, AtlLift c₀ rx ry p' R η := by
  classical
  have hex : ∀ i : Set.Ioo (0 : ℝ) R, ∃ η, AtlLift c₀ rx ry p' i.1 η := fun i => h i.1 i.2.1 i.2.2
  choose ν hν using hex
  have hag : ∀ i j : Set.Ioo (0 : ℝ) R, ∀ z, z ∈ ball p' i.1 → z ∈ ball p' j.1 → ν i z = ν j z := by
    intro i j z hzi hzj
    have hm : 0 < min i.1 j.1 := lt_min i.2.1 j.2.1
    have hi := (hν i).mono (min_le_left _ _) hm
    have hj := (hν j).mono (min_le_right _ _) hm
    refine atl_uniq S.hy (U := ball p' (min i.1 j.1)) isOpen_ball (convex_ball _ _).isPreconnected
      hi.1.continuousOn hj.1.continuousOn (fun w hw => (hi.2.1 w hw).1) (fun w hw => (hj.2.1 w hw).1)
      (fun w hw => by rw [(hi.2.1 w hw).2, (hj.2.1 w hw).2]) (mem_ball_self hm)
      (by rw [hi.2.2, hj.2.2]) z ?_
    rw [mem_ball] at hzi hzj ⊢
    exact lt_min hzi hzj
  obtain ⟨η, hη, hηe⟩ := atl_glue (fun i : Set.Ioo (0 : ℝ) R => ball p' i.1) (fun _ => isOpen_ball) ν
    (fun i => (hν i).1) hag
  have hU : (⋃ i : Set.Ioo (0 : ℝ) R, ball p' i.1) = ball p' R := by
    ext z
    simp only [Set.mem_iUnion, mem_ball]
    constructor
    · rintro ⟨i, hi⟩; exact hi.trans i.2.2
    · intro hz
      have h0 : 0 ≤ dist z p' := dist_nonneg
      refine ⟨⟨(dist z p' + R) / 2, by linarith, by linarith⟩, by simp only; linarith⟩
  rw [hU] at hη
  have hp0 : p' ∈ ball p' R := mem_ball_self hR
  refine ⟨η, hη, fun q hq => ?_, ?_⟩
  · have hq' : q ∈ ⋃ i : Set.Ioo (0 : ℝ) R, ball p' i.1 := by rw [hU]; exact hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hq'
    rw [hηe i q hi]
    exact (hν i).2.1 q hi
  · have hq' : p' ∈ ⋃ i : Set.Ioo (0 : ℝ) R, ball p' i.1 := by rw [hU]; exact hp0
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hq'
    rw [hηe i p' hi]
    exact (hν i).2.2

end Approx
end EinsteinSmallDiameter
