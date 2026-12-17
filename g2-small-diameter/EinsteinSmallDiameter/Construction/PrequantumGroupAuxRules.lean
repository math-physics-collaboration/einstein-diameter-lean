import EinsteinSmallDiameter.Construction.PrequantumGroupDefs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Collection rules for the presentation of `Π` (lemma `presentation_lift`, stage 1)

(Generated file.)  The 30 relators of
`PrequantumCert.relWord` are equivalent to the 30 rewriting rules of the polycyclic presentation
(`Rules`: 28 conjugation rules `g_j g_i = g_i u` and 2 power rules `t₁² = cd`, `t₂² = ab`), and the rules
give the "tail" swap lemmas `y^m * (x^n * r) = x^n * (y^m * ⋯ * r)` used by the collection proofs.
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert
namespace GroupAux

variable {E : Type*} [Group E]

/-- The 30 relators as rewriting rules (generators `t₁ t₂ a b c d z w`). -/
structure Rules (t1 t2 a b c d z w : E) : Prop where
  p1 : t1 * t1 = c * d
  p2 : t2 * t2 = a * b
  t21 : t2 * t1 = t1 * (t2 * (a ^ (-1:ℤ) * (b ^ (-1:ℤ) * (c * (d * (z * w))))))
  at1 : a * t1 = t1 * (a ^ (-1:ℤ) * w ^ (-2:ℤ))
  bt1 : b * t1 = t1 * (b ^ (-1:ℤ) * z ^ (-2:ℤ))
  ct1 : c * t1 = t1 * c
  dt1 : d * t1 = t1 * d
  zt1 : z * t1 = t1 * z ^ (-1:ℤ)
  wt1 : w * t1 = t1 * w ^ (-1:ℤ)
  at2 : a * t2 = t2 * a
  bt2 : b * t2 = t2 * b
  ct2 : c * t2 = t2 * (c ^ (-1:ℤ) * z ^ (2:ℤ))
  dt2 : d * t2 = t2 * (d ^ (-1:ℤ) * w ^ (2:ℤ))
  zt2 : z * t2 = t2 * z ^ (-1:ℤ)
  wt2 : w * t2 = t2 * w ^ (-1:ℤ)
  ba : b * a = a * b
  ca : c * a = a * (c * (z ^ (-2:ℤ) * w ^ (-2:ℤ)))
  da : d * a = a * (d * (z ^ (2:ℤ) * w ^ (-2:ℤ)))
  cb : c * b = b * (c * (z ^ (-2:ℤ) * w ^ (2:ℤ)))
  db : d * b = b * (d * (z ^ (-2:ℤ) * w ^ (-2:ℤ)))
  dc : d * c = c * d
  za : z * a = a * z
  zb : z * b = b * z
  zc : z * c = c * z
  zd : z * d = d * z
  wa : w * a = a * w
  wb : w * b = b * w
  wc : w * c = c * w
  wd : w * d = d * w
  wz : w * z = z * w

/-- The 30 relators imply the 30 rules. -/
theorem rules_of_relators (f : Fin 8 → E) (hf : ∀ j, evalWord f (relWord j) = 1) :
    Rules (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) := by
  have h0 : (f 0) * ((f 0) * ((f 5)⁻¹ * (f 4)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 0
  have h1 : (f 1) * ((f 1) * ((f 3)⁻¹ * (f 2)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 1
  have h2 : (f 1) * ((f 0) * ((f 7)⁻¹ * ((f 6)⁻¹ * ((f 5)⁻¹ * ((f 4)⁻¹ * ((f 3) * ((f 2) * ((f 1)⁻¹ * (f 0)⁻¹)))))))) = 1 := by simpa [evalWord, relWord] using hf 2
  have h3 : (f 2) * ((f 0) * ((f 7) * ((f 7) * ((f 2) * (f 0)⁻¹)))) = 1 := by simpa [evalWord, relWord] using hf 3
  have h4 : (f 3) * ((f 0) * ((f 6) * ((f 6) * ((f 3) * (f 0)⁻¹)))) = 1 := by simpa [evalWord, relWord] using hf 4
  have h5 : (f 4) * ((f 0) * ((f 4)⁻¹ * (f 0)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 5
  have h6 : (f 5) * ((f 0) * ((f 5)⁻¹ * (f 0)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 6
  have h7 : (f 0) * ((f 6)⁻¹ * ((f 0)⁻¹ * (f 6)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 7
  have h8 : (f 0) * ((f 7)⁻¹ * ((f 0)⁻¹ * (f 7)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 8
  have h9 : (f 2) * ((f 1) * ((f 2)⁻¹ * (f 1)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 9
  have h10 : (f 3) * ((f 1) * ((f 3)⁻¹ * (f 1)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 10
  have h11 : (f 4) * ((f 1) * ((f 6)⁻¹ * ((f 6)⁻¹ * ((f 4) * (f 1)⁻¹)))) = 1 := by simpa [evalWord, relWord] using hf 11
  have h12 : (f 5) * ((f 1) * ((f 7)⁻¹ * ((f 7)⁻¹ * ((f 5) * (f 1)⁻¹)))) = 1 := by simpa [evalWord, relWord] using hf 12
  have h13 : (f 1) * ((f 6)⁻¹ * ((f 1)⁻¹ * (f 6)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 13
  have h14 : (f 1) * ((f 7)⁻¹ * ((f 1)⁻¹ * (f 7)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 14
  have h15 : (f 2) * ((f 3) * ((f 2)⁻¹ * (f 3)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 15
  have h16 : (f 2) * ((f 4) * ((f 6)⁻¹ * ((f 6)⁻¹ * ((f 7)⁻¹ * ((f 7)⁻¹ * ((f 2)⁻¹ * (f 4)⁻¹)))))) = 1 := by simpa [evalWord, relWord] using hf 16
  have h17 : (f 2) * ((f 5) * ((f 6) * ((f 6) * ((f 7)⁻¹ * ((f 7)⁻¹ * ((f 2)⁻¹ * (f 5)⁻¹)))))) = 1 := by simpa [evalWord, relWord] using hf 17
  have h18 : (f 3) * ((f 4) * ((f 6)⁻¹ * ((f 6)⁻¹ * ((f 7) * ((f 7) * ((f 3)⁻¹ * (f 4)⁻¹)))))) = 1 := by simpa [evalWord, relWord] using hf 18
  have h19 : (f 3) * ((f 5) * ((f 6)⁻¹ * ((f 6)⁻¹ * ((f 7)⁻¹ * ((f 7)⁻¹ * ((f 3)⁻¹ * (f 5)⁻¹)))))) = 1 := by simpa [evalWord, relWord] using hf 19
  have h20 : (f 4) * ((f 5) * ((f 4)⁻¹ * (f 5)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 20
  have h21 : (f 2) * ((f 6) * ((f 2)⁻¹ * (f 6)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 21
  have h22 : (f 2) * ((f 7) * ((f 2)⁻¹ * (f 7)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 22
  have h23 : (f 3) * ((f 6) * ((f 3)⁻¹ * (f 6)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 23
  have h24 : (f 3) * ((f 7) * ((f 3)⁻¹ * (f 7)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 24
  have h25 : (f 4) * ((f 6) * ((f 4)⁻¹ * (f 6)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 25
  have h26 : (f 4) * ((f 7) * ((f 4)⁻¹ * (f 7)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 26
  have h27 : (f 5) * ((f 6) * ((f 5)⁻¹ * (f 6)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 27
  have h28 : (f 5) * ((f 7) * ((f 5)⁻¹ * (f 7)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 28
  have h29 : (f 6) * ((f 7) * ((f 6)⁻¹ * (f 7)⁻¹)) = 1 := by simpa [evalWord, relWord] using hf 29
  clear hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have key : (f 0) * (f 0) = ((f 0) * ((f 0) * ((f 5)⁻¹ * (f 4)⁻¹))) * ((f 4) * (f 5)) := by group
    rw [key, h0]; group
  · have key : (f 1) * (f 1) = ((f 1) * ((f 1) * ((f 3)⁻¹ * (f 2)⁻¹))) * ((f 2) * (f 3)) := by group
    rw [key, h1]; group
  · have key : (f 1) * (f 0) = ((f 1) * ((f 0) * ((f 7)⁻¹ * ((f 6)⁻¹ * ((f 5)⁻¹ * ((f 4)⁻¹ * ((f 3) * ((f 2) * ((f 1)⁻¹ * (f 0)⁻¹))))))))) * ((f 0) * ((f 1) * ((f 2) ^ (-1:ℤ) * ((f 3) ^ (-1:ℤ) * ((f 4) * ((f 5) * ((f 6) * (f 7)))))))) := by group
    rw [key, h2]; group
  · have key : (f 2) * (f 0) = ((f 2) * ((f 0) * ((f 7) * ((f 7) * ((f 2) * (f 0)⁻¹))))) * ((f 0) * ((f 2) ^ (-1:ℤ) * (f 7) ^ (-2:ℤ))) := by group
    rw [key, h3]; group
  · have key : (f 3) * (f 0) = ((f 3) * ((f 0) * ((f 6) * ((f 6) * ((f 3) * (f 0)⁻¹))))) * ((f 0) * ((f 3) ^ (-1:ℤ) * (f 6) ^ (-2:ℤ))) := by group
    rw [key, h4]; group
  · have key : (f 4) * (f 0) = ((f 4) * ((f 0) * ((f 4)⁻¹ * (f 0)⁻¹))) * ((f 0) * (f 4)) := by group
    rw [key, h5]; group
  · have key : (f 5) * (f 0) = ((f 5) * ((f 0) * ((f 5)⁻¹ * (f 0)⁻¹))) * ((f 0) * (f 5)) := by group
    rw [key, h6]; group
  · have key : (f 6) * (f 0) = ((f 0) * ((f 6)⁻¹ * ((f 0)⁻¹ * (f 6)⁻¹)))⁻¹ * ((f 0) * (f 6) ^ (-1:ℤ)) := by group
    rw [key, h7]; group
  · have key : (f 7) * (f 0) = ((f 0) * ((f 7)⁻¹ * ((f 0)⁻¹ * (f 7)⁻¹)))⁻¹ * ((f 0) * (f 7) ^ (-1:ℤ)) := by group
    rw [key, h8]; group
  · have key : (f 2) * (f 1) = ((f 2) * ((f 1) * ((f 2)⁻¹ * (f 1)⁻¹))) * ((f 1) * (f 2)) := by group
    rw [key, h9]; group
  · have key : (f 3) * (f 1) = ((f 3) * ((f 1) * ((f 3)⁻¹ * (f 1)⁻¹))) * ((f 1) * (f 3)) := by group
    rw [key, h10]; group
  · have key : (f 4) * (f 1) = ((f 4) * ((f 1) * ((f 6)⁻¹ * ((f 6)⁻¹ * ((f 4) * (f 1)⁻¹))))) * ((f 1) * ((f 4) ^ (-1:ℤ) * (f 6) ^ (2:ℤ))) := by group
    rw [key, h11]; group
  · have key : (f 5) * (f 1) = ((f 5) * ((f 1) * ((f 7)⁻¹ * ((f 7)⁻¹ * ((f 5) * (f 1)⁻¹))))) * ((f 1) * ((f 5) ^ (-1:ℤ) * (f 7) ^ (2:ℤ))) := by group
    rw [key, h12]; group
  · have key : (f 6) * (f 1) = ((f 1) * ((f 6)⁻¹ * ((f 1)⁻¹ * (f 6)⁻¹)))⁻¹ * ((f 1) * (f 6) ^ (-1:ℤ)) := by group
    rw [key, h13]; group
  · have key : (f 7) * (f 1) = ((f 1) * ((f 7)⁻¹ * ((f 1)⁻¹ * (f 7)⁻¹)))⁻¹ * ((f 1) * (f 7) ^ (-1:ℤ)) := by group
    rw [key, h14]; group
  · have key : (f 3) * (f 2) = ((f 2) * ((f 3) * ((f 2)⁻¹ * (f 3)⁻¹)))⁻¹ * ((f 2) * (f 3)) := by group
    rw [key, h15]; group
  · have key : (f 4) * (f 2) = ((f 2) * ((f 4) * ((f 6)⁻¹ * ((f 6)⁻¹ * ((f 7)⁻¹ * ((f 7)⁻¹ * ((f 2)⁻¹ * (f 4)⁻¹)))))))⁻¹ * ((f 2) * ((f 4) * ((f 6) ^ (-2:ℤ) * (f 7) ^ (-2:ℤ)))) := by group
    rw [key, h16]; group
  · have key : (f 5) * (f 2) = ((f 2) * ((f 5) * ((f 6) * ((f 6) * ((f 7)⁻¹ * ((f 7)⁻¹ * ((f 2)⁻¹ * (f 5)⁻¹)))))))⁻¹ * ((f 2) * ((f 5) * ((f 6) ^ (2:ℤ) * (f 7) ^ (-2:ℤ)))) := by group
    rw [key, h17]; group
  · have key : (f 4) * (f 3) = ((f 3) * ((f 4) * ((f 6)⁻¹ * ((f 6)⁻¹ * ((f 7) * ((f 7) * ((f 3)⁻¹ * (f 4)⁻¹)))))))⁻¹ * ((f 3) * ((f 4) * ((f 6) ^ (-2:ℤ) * (f 7) ^ (2:ℤ)))) := by group
    rw [key, h18]; group
  · have key : (f 5) * (f 3) = ((f 3) * ((f 5) * ((f 6)⁻¹ * ((f 6)⁻¹ * ((f 7)⁻¹ * ((f 7)⁻¹ * ((f 3)⁻¹ * (f 5)⁻¹)))))))⁻¹ * ((f 3) * ((f 5) * ((f 6) ^ (-2:ℤ) * (f 7) ^ (-2:ℤ)))) := by group
    rw [key, h19]; group
  · have key : (f 5) * (f 4) = ((f 4) * ((f 5) * ((f 4)⁻¹ * (f 5)⁻¹)))⁻¹ * ((f 4) * (f 5)) := by group
    rw [key, h20]; group
  · have key : (f 6) * (f 2) = ((f 2) * ((f 6) * ((f 2)⁻¹ * (f 6)⁻¹)))⁻¹ * ((f 2) * (f 6)) := by group
    rw [key, h21]; group
  · have key : (f 6) * (f 3) = ((f 3) * ((f 6) * ((f 3)⁻¹ * (f 6)⁻¹)))⁻¹ * ((f 3) * (f 6)) := by group
    rw [key, h23]; group
  · have key : (f 6) * (f 4) = ((f 4) * ((f 6) * ((f 4)⁻¹ * (f 6)⁻¹)))⁻¹ * ((f 4) * (f 6)) := by group
    rw [key, h25]; group
  · have key : (f 6) * (f 5) = ((f 5) * ((f 6) * ((f 5)⁻¹ * (f 6)⁻¹)))⁻¹ * ((f 5) * (f 6)) := by group
    rw [key, h27]; group
  · have key : (f 7) * (f 2) = ((f 2) * ((f 7) * ((f 2)⁻¹ * (f 7)⁻¹)))⁻¹ * ((f 2) * (f 7)) := by group
    rw [key, h22]; group
  · have key : (f 7) * (f 3) = ((f 3) * ((f 7) * ((f 3)⁻¹ * (f 7)⁻¹)))⁻¹ * ((f 3) * (f 7)) := by group
    rw [key, h24]; group
  · have key : (f 7) * (f 4) = ((f 4) * ((f 7) * ((f 4)⁻¹ * (f 7)⁻¹)))⁻¹ * ((f 4) * (f 7)) := by group
    rw [key, h26]; group
  · have key : (f 7) * (f 5) = ((f 5) * ((f 7) * ((f 5)⁻¹ * (f 7)⁻¹)))⁻¹ * ((f 5) * (f 7)) := by group
    rw [key, h28]; group
  · have key : (f 7) * (f 6) = ((f 6) * ((f 7) * ((f 6)⁻¹ * (f 7)⁻¹)))⁻¹ * ((f 6) * (f 7)) := by group
    rw [key, h29]; group
theorem mm (g : E) (m n : ℤ) (r : E) : g ^ m * (g ^ n * r) = g ^ (m + n) * r := by
  rw [← mul_assoc, ← zpow_add]

theorem swc {x y : E} (h : y * x = x * y) (m n : ℤ) (r : E) :
    y ^ m * (x ^ n * r) = x ^ n * (y ^ m * r) := by
  rw [← mul_assoc, (Commute.zpow_zpow (show Commute y x from h) m n).eq, mul_assoc]

theorem comm_step {x y u : E} (h : y * x = x * y * u) (hxu : u * x = x * u) (hyu : u * y = y * u)
    (m : ℤ) : y ^ m * x = x * y ^ m * u ^ m := by
  have h1 : x⁻¹ * y * x = y * u := by
    calc x⁻¹ * y * x = x⁻¹ * (y * x) := by rw [mul_assoc]
      _ = y * u := by rw [h]; group
  have e := conj_zpow (a := x⁻¹) (b := y) (i := m)
  rw [inv_inv, h1, Commute.mul_zpow (show Commute y u from hyu.symm)] at e
  calc y ^ m * x = x * (x⁻¹ * y ^ m * x) := by group
    _ = x * y ^ m * u ^ m := by rw [← e]; group

theorem comm_pow {x y u : E} (h : y * x = x * y * u) (hxu : u * x = x * u) (hyu : u * y = y * u)
    (m n : ℤ) : y ^ m * x ^ n = x ^ n * y ^ m * u ^ (m * n) := by
  have h1 := comm_step h hxu hyu m
  have hu2 : u ^ m * y ^ m = y ^ m * u ^ m :=
    (Commute.zpow_zpow (show Commute u y from hyu) m m).eq
  have hu1 : u ^ m * x = x * u ^ m := (Commute.zpow_left (show Commute u x from hxu) m).eq
  have h2 : x * y ^ m = y ^ m * x * (u ^ m)⁻¹ := by rw [h1]; group
  have c1 : (u ^ m)⁻¹ * y ^ m = y ^ m * (u ^ m)⁻¹ := (Commute.inv_left (show Commute (u ^ m) (y ^ m) from hu2)).eq
  have c2 : (u ^ m)⁻¹ * x = x * (u ^ m)⁻¹ := (Commute.inv_left (show Commute (u ^ m) x from hu1)).eq
  have h3 := comm_step h2 c1 c2 n
  have h4 : (((u ^ m)⁻¹) ^ n)⁻¹ = u ^ (m * n) := by rw [inv_zpow, inv_inv, ← zpow_mul]
  calc y ^ m * x ^ n = x ^ n * y ^ m * (((u ^ m)⁻¹) ^ n)⁻¹ := by rw [h3]; group
    _ = x ^ n * y ^ m * u ^ (m * n) := by rw [h4]

theorem sw_corr {x y z w : E} {i j : ℤ} (h : y * x = x * (y * (z ^ i * w ^ j)))
    (hzx : z * x = x * z) (hwx : w * x = x * w) (hzy : z * y = y * z) (hwy : w * y = y * w)
    (hwz : w * z = z * w) (m n : ℤ) (r : E) :
    y ^ m * (x ^ n * r) = x ^ n * (y ^ m * (z ^ (i * (m * n)) * (w ^ (j * (m * n)) * r))) := by
  have hc : z ^ i * w ^ j = w ^ j * z ^ i :=
    (Commute.zpow_zpow (show Commute z w from hwz.symm) i j).eq
  have hux : (z ^ i * w ^ j) * x = x * (z ^ i * w ^ j) :=
    (Commute.mul_left (Commute.zpow_left (show Commute z x from hzx) i)
      (Commute.zpow_left (show Commute w x from hwx) j)).eq
  have huy : (z ^ i * w ^ j) * y = y * (z ^ i * w ^ j) :=
    (Commute.mul_left (Commute.zpow_left (show Commute z y from hzy) i)
      (Commute.zpow_left (show Commute w y from hwy) j)).eq
  have h' : y * x = x * y * (z ^ i * w ^ j) := by rw [h]; simp only [mul_assoc]
  have e := comm_pow h' hux huy m n
  rw [Commute.mul_zpow (Commute.zpow_zpow (show Commute z w from hwz.symm) i j), ← zpow_mul,
    ← zpow_mul] at e
  calc y ^ m * (x ^ n * r) = (y ^ m * x ^ n) * r := (mul_assoc _ _ _).symm
    _ = _ := by rw [e]; simp only [mul_assoc]

theorem sw_t_pow {Y t u : E} (h : Y * t = t * u) (m : ℤ) (r : E) :
    Y ^ m * (t * r) = t * (u ^ m * r) := by
  have e := conj_zpow (a := t⁻¹) (b := Y) (i := m)
  have h1 : t⁻¹ * Y * t = u := by
    calc t⁻¹ * Y * t = t⁻¹ * (Y * t) := by rw [mul_assoc]
      _ = u := by rw [h]; group
  rw [inv_inv, h1] at e
  calc Y ^ m * (t * r) = t * (t⁻¹ * Y ^ m * t) * r := by group
    _ = t * (u ^ m * r) := by rw [← e]; group

theorem zz2 {g h : E} (hc : g * h = h * g) (i j m : ℤ) :
    (g ^ i * h ^ j) ^ m = g ^ (i * m) * h ^ (j * m) := by
  rw [Commute.mul_zpow (Commute.zpow_zpow (show Commute g h from hc) i j), ← zpow_mul, ← zpow_mul]


theorem Rules.sw_at1 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m : ℤ) (r : E) :
    a ^ (m) * (t1 * r) = t1 * (a ^ ((-1:ℤ) * m) * (w ^ ((-2:ℤ) * m) * r)) := by
  rw [sw_t_pow R.at1, zz2 R.wa.symm]; simp only [mul_assoc]
theorem Rules.sw_bt1 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m : ℤ) (r : E) :
    b ^ (m) * (t1 * r) = t1 * (b ^ ((-1:ℤ) * m) * (z ^ ((-2:ℤ) * m) * r)) := by
  rw [sw_t_pow R.bt1, zz2 R.zb.symm]; simp only [mul_assoc]
theorem Rules.sw_ct1 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m : ℤ) (r : E) :
    c ^ (m) * (t1 * r) = t1 * (c ^ (m) * r) := sw_t_pow R.ct1 m r
theorem Rules.sw_dt1 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m : ℤ) (r : E) :
    d ^ (m) * (t1 * r) = t1 * (d ^ (m) * r) := sw_t_pow R.dt1 m r
theorem Rules.sw_zt1 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m : ℤ) (r : E) :
    z ^ (m) * (t1 * r) = t1 * (z ^ ((-1:ℤ) * m) * r) := by
  rw [sw_t_pow R.zt1, ← zpow_mul]
theorem Rules.sw_wt1 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m : ℤ) (r : E) :
    w ^ (m) * (t1 * r) = t1 * (w ^ ((-1:ℤ) * m) * r) := by
  rw [sw_t_pow R.wt1, ← zpow_mul]
theorem Rules.sw_at2 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m : ℤ) (r : E) :
    a ^ (m) * (t2 * r) = t2 * (a ^ (m) * r) := sw_t_pow R.at2 m r
theorem Rules.sw_bt2 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m : ℤ) (r : E) :
    b ^ (m) * (t2 * r) = t2 * (b ^ (m) * r) := sw_t_pow R.bt2 m r
theorem Rules.sw_ct2 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m : ℤ) (r : E) :
    c ^ (m) * (t2 * r) = t2 * (c ^ ((-1:ℤ) * m) * (z ^ ((2:ℤ) * m) * r)) := by
  rw [sw_t_pow R.ct2, zz2 R.zc.symm]; simp only [mul_assoc]
theorem Rules.sw_dt2 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m : ℤ) (r : E) :
    d ^ (m) * (t2 * r) = t2 * (d ^ ((-1:ℤ) * m) * (w ^ ((2:ℤ) * m) * r)) := by
  rw [sw_t_pow R.dt2, zz2 R.wd.symm]; simp only [mul_assoc]
theorem Rules.sw_zt2 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m : ℤ) (r : E) :
    z ^ (m) * (t2 * r) = t2 * (z ^ ((-1:ℤ) * m) * r) := by
  rw [sw_t_pow R.zt2, ← zpow_mul]
theorem Rules.sw_wt2 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m : ℤ) (r : E) :
    w ^ (m) * (t2 * r) = t2 * (w ^ ((-1:ℤ) * m) * r) := by
  rw [sw_t_pow R.wt2, ← zpow_mul]
theorem Rules.sw_ba {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m n : ℤ) (r : E) :
    b ^ (m) * (a ^ (n) * r) = a ^ (n) * (b ^ (m) * r) := swc R.ba m n r
theorem Rules.sw_ca {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m n : ℤ) (r : E) :
    c ^ (m) * (a ^ (n) * r) = a ^ (n) * (c ^ (m) * (z ^ ((-2:ℤ) * (m * n)) * (w ^ ((-2:ℤ) * (m * n)) * r))) :=
  sw_corr R.ca R.za R.wa R.zc R.wc R.wz m n r
theorem Rules.sw_da {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m n : ℤ) (r : E) :
    d ^ (m) * (a ^ (n) * r) = a ^ (n) * (d ^ (m) * (z ^ ((2:ℤ) * (m * n)) * (w ^ ((-2:ℤ) * (m * n)) * r))) :=
  sw_corr R.da R.za R.wa R.zd R.wd R.wz m n r
theorem Rules.sw_cb {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m n : ℤ) (r : E) :
    c ^ (m) * (b ^ (n) * r) = b ^ (n) * (c ^ (m) * (z ^ ((-2:ℤ) * (m * n)) * (w ^ ((2:ℤ) * (m * n)) * r))) :=
  sw_corr R.cb R.zb R.wb R.zc R.wc R.wz m n r
theorem Rules.sw_db {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m n : ℤ) (r : E) :
    d ^ (m) * (b ^ (n) * r) = b ^ (n) * (d ^ (m) * (z ^ ((-2:ℤ) * (m * n)) * (w ^ ((-2:ℤ) * (m * n)) * r))) :=
  sw_corr R.db R.zb R.wb R.zd R.wd R.wz m n r
theorem Rules.sw_dc {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m n : ℤ) (r : E) :
    d ^ (m) * (c ^ (n) * r) = c ^ (n) * (d ^ (m) * r) := swc R.dc m n r
theorem Rules.sw_za {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m n : ℤ) (r : E) :
    z ^ (m) * (a ^ (n) * r) = a ^ (n) * (z ^ (m) * r) := swc R.za m n r
theorem Rules.sw_zb {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m n : ℤ) (r : E) :
    z ^ (m) * (b ^ (n) * r) = b ^ (n) * (z ^ (m) * r) := swc R.zb m n r
theorem Rules.sw_zc {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m n : ℤ) (r : E) :
    z ^ (m) * (c ^ (n) * r) = c ^ (n) * (z ^ (m) * r) := swc R.zc m n r
theorem Rules.sw_zd {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m n : ℤ) (r : E) :
    z ^ (m) * (d ^ (n) * r) = d ^ (n) * (z ^ (m) * r) := swc R.zd m n r
theorem Rules.sw_wa {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m n : ℤ) (r : E) :
    w ^ (m) * (a ^ (n) * r) = a ^ (n) * (w ^ (m) * r) := swc R.wa m n r
theorem Rules.sw_wb {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m n : ℤ) (r : E) :
    w ^ (m) * (b ^ (n) * r) = b ^ (n) * (w ^ (m) * r) := swc R.wb m n r
theorem Rules.sw_wc {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m n : ℤ) (r : E) :
    w ^ (m) * (c ^ (n) * r) = c ^ (n) * (w ^ (m) * r) := swc R.wc m n r
theorem Rules.sw_wd {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m n : ℤ) (r : E) :
    w ^ (m) * (d ^ (n) * r) = d ^ (n) * (w ^ (m) * r) := swc R.wd m n r
theorem Rules.sw_wz {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (m n : ℤ) (r : E) :
    w ^ (m) * (z ^ (n) * r) = z ^ (n) * (w ^ (m) * r) := swc R.wz m n r
theorem Rules.sw_t21 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (r : E) :
    t2 * (t1 * r) = t1 * (t2 * (a ^ (-1:ℤ) * (b ^ (-1:ℤ) * (c ^ (1:ℤ) * (d ^ (1:ℤ) *
      (z ^ (1:ℤ) * (w ^ (1:ℤ) * r))))))) := by
  rw [← mul_assoc, R.t21]; simp only [mul_assoc, zpow_one]

theorem Rules.sw_p1 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (r : E) :
    t1 * (t1 * r) = c ^ (1:ℤ) * (d ^ (1:ℤ) * r) := by
  rw [← mul_assoc, R.p1]; simp only [mul_assoc, zpow_one]

theorem Rules.sw_p2 {t1 t2 a b c d z w : E} (R : Rules t1 t2 a b c d z w) (r : E) :
    t2 * (t2 * r) = a ^ (1:ℤ) * (b ^ (1:ℤ) * r) := by
  rw [← mul_assoc, R.p2]; simp only [mul_assoc, zpow_one]

end GroupAux
end EinsteinSmallDiameter.Construction.PrequantumCert
