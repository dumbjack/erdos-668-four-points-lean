/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open scoped Finset

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The number of pairs of points of a finite set `s` in a metric space that are distance 1 apart.
-/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

namespace Erdos90

open scoped EuclideanGeometry

/-- The set of all possible numbers of unit distances for a configuration of `n` points. -/
noncomputable def unitDistanceCounts (n : ℕ) : Set ℕ :=
  {unitDistNum points | (points : Finset ℝ²) (_ : points.card = n)}

/-- The maximum number of unit distances determined by any set of `n` points in the plane. -/
noncomputable def maxUnitDistances (n : ℕ) : ℕ :=
  sSup (unitDistanceCounts n)

end Erdos90

namespace Erdos668

open Erdos90
open scoped EuclideanGeometry

/-! ### 2D coordinate & distance helpers -/

private noncomputable def mk2 (x y : ℝ) : ℝ² :=
  WithLp.toLp 2 ![x, y]

@[simp] private lemma mk2_zero (x y : ℝ) : mk2 x y 0 = x := rfl
@[simp] private lemma mk2_one (x y : ℝ) : mk2 x y 1 = y := rfl

private lemma dist_sq_eq (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma dist_eq_one_iff (p q : ℝ²) :
    dist p q = 1 ↔ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 1 := by
  constructor
  · intro h
    rw [← dist_sq_eq, h, one_pow]
  · intro h
    have hsq : dist p q ^ 2 = 1 ^ 2 := by rw [dist_sq_eq, h, one_pow]
    have hnn : 0 ≤ dist p q := dist_nonneg
    nlinarith

/-! ### Canonical 4-point diamond configuration -/

private noncomputable def b₀ : ℝ² := mk2 0 0
private noncomputable def c₀ : ℝ² := mk2 1 0
private noncomputable def a₀ : ℝ² := mk2 (1 / 2) (Real.sqrt 3 / 2)
private noncomputable def d₀ : ℝ² := mk2 (1 / 2) (-(Real.sqrt 3 / 2))

private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma dist_a₀_b₀ : dist a₀ b₀ = 1 := by
  rw [dist_eq_one_iff]; simp [a₀, b₀]; nlinarith [sqrt3_sq]

private lemma dist_a₀_c₀ : dist a₀ c₀ = 1 := by
  rw [dist_eq_one_iff]; simp [a₀, c₀]; nlinarith [sqrt3_sq]

private lemma dist_b₀_c₀ : dist b₀ c₀ = 1 := by
  rw [dist_eq_one_iff]; simp [b₀, c₀]

private lemma dist_b₀_d₀ : dist b₀ d₀ = 1 := by
  rw [dist_eq_one_iff]; simp [b₀, d₀]; nlinarith [sqrt3_sq]

private lemma dist_c₀_d₀ : dist c₀ d₀ = 1 := by
  rw [dist_eq_one_iff]; simp [c₀, d₀]; nlinarith [sqrt3_sq]

private lemma dist_a₀_d₀_ne_one : dist a₀ d₀ ≠ 1 := by
  intro h
  rw [dist_eq_one_iff] at h
  simp only [a₀, d₀, mk2_zero, mk2_one, sub_self] at h
  nlinarith [sqrt3_sq]

private lemma a₀_ne_b₀ : a₀ ≠ b₀ := fun h => by
  have := dist_a₀_b₀; rw [h, dist_self] at this; norm_num at this

private lemma a₀_ne_c₀ : a₀ ≠ c₀ := fun h => by
  have := dist_a₀_c₀; rw [h, dist_self] at this; norm_num at this

private lemma a₀_ne_d₀ : a₀ ≠ d₀ := fun h => by
  have h1 : a₀ 1 = d₀ 1 := congrArg (fun p : ℝ² => p 1) h
  simp only [a₀, d₀, mk2_one] at h1
  linarith [sqrt3_pos]

private lemma b₀_ne_c₀ : b₀ ≠ c₀ := fun h => by
  have := dist_b₀_c₀; rw [h, dist_self] at this; norm_num at this

private lemma b₀_ne_d₀ : b₀ ≠ d₀ := fun h => by
  have := dist_b₀_d₀; rw [h, dist_self] at this; norm_num at this

private lemma c₀_ne_d₀ : c₀ ≠ d₀ := fun h => by
  have := dist_c₀_d₀; rw [h, dist_self] at this; norm_num at this

private lemma card_diamond : ({a₀, b₀, c₀, d₀} : Finset ℝ²).card = 4 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [c₀_ne_d₀]
  · simp [b₀_ne_c₀, b₀_ne_d₀]
  · simp [a₀_ne_b₀, a₀_ne_c₀, a₀_ne_d₀]

/-! ### Rigid frame isometry and unit-circle intersection -/

private noncomputable def frameIso (b c : ℝ²) (hbc : dist b c = 1) : ℝ² ≃ᵢ ℝ² :=
  let u₀ := c 0 - b 0
  let u₁ := c 1 - b 1
  have hu : u₀ ^ 2 + u₁ ^ 2 = 1 := by
    have := (dist_eq_one_iff b c).mp hbc
    linarith
  { toFun := fun p => mk2 (b 0 + p 0 * u₀ - p 1 * u₁) (b 1 + p 0 * u₁ + p 1 * u₀)
    invFun := fun q => mk2 ((q 0 - b 0) * u₀ + (q 1 - b 1) * u₁)
                           (-(q 0 - b 0) * u₁ + (q 1 - b 1) * u₀)
    left_inv := fun p => by
      ext i
      fin_cases i
      · change ((b 0 + p 0 * u₀ - p 1 * u₁) - b 0) * u₀ +
            ((b 1 + p 0 * u₁ + p 1 * u₀) - b 1) * u₁ = p 0
        calc ((b 0 + p 0 * u₀ - p 1 * u₁) - b 0) * u₀ +
              ((b 1 + p 0 * u₁ + p 1 * u₀) - b 1) * u₁
            = p 0 * (u₀ ^ 2 + u₁ ^ 2) := by ring
          _ = p 0 := by rw [hu, mul_one]
      · change -((b 0 + p 0 * u₀ - p 1 * u₁) - b 0) * u₁ +
            ((b 1 + p 0 * u₁ + p 1 * u₀) - b 1) * u₀ = p 1
        calc -((b 0 + p 0 * u₀ - p 1 * u₁) - b 0) * u₁ +
              ((b 1 + p 0 * u₁ + p 1 * u₀) - b 1) * u₀
            = p 1 * (u₀ ^ 2 + u₁ ^ 2) := by ring
          _ = p 1 := by rw [hu, mul_one]
    right_inv := fun q => by
      ext i
      fin_cases i
      · change b 0 + ((q 0 - b 0) * u₀ + (q 1 - b 1) * u₁) * u₀ -
            (-(q 0 - b 0) * u₁ + (q 1 - b 1) * u₀) * u₁ = q 0
        calc b 0 + ((q 0 - b 0) * u₀ + (q 1 - b 1) * u₁) * u₀ -
              (-(q 0 - b 0) * u₁ + (q 1 - b 1) * u₀) * u₁
            = b 0 + (q 0 - b 0) * (u₀ ^ 2 + u₁ ^ 2) := by ring
          _ = q 0 := by rw [hu]; ring
      · change b 1 + ((q 0 - b 0) * u₀ + (q 1 - b 1) * u₁) * u₁ +
            (-(q 0 - b 0) * u₁ + (q 1 - b 1) * u₀) * u₀ = q 1
        calc b 1 + ((q 0 - b 0) * u₀ + (q 1 - b 1) * u₁) * u₁ +
              (-(q 0 - b 0) * u₁ + (q 1 - b 1) * u₀) * u₀
            = b 1 + (q 1 - b 1) * (u₀ ^ 2 + u₁ ^ 2) := by ring
          _ = q 1 := by rw [hu]; ring
    isometry_toFun := by
      refine Isometry.of_dist_eq fun p q => ?_
      have hsq : dist (mk2 (b 0 + p 0 * u₀ - p 1 * u₁) (b 1 + p 0 * u₁ + p 1 * u₀))
          (mk2 (b 0 + q 0 * u₀ - q 1 * u₁) (b 1 + q 0 * u₁ + q 1 * u₀)) ^ 2 =
          dist p q ^ 2 := by
        rw [dist_sq_eq, dist_sq_eq]
        simp only [mk2_zero, mk2_one]
        calc (b 0 + p 0 * u₀ - p 1 * u₁ - (b 0 + q 0 * u₀ - q 1 * u₁)) ^ 2 +
              (b 1 + p 0 * u₁ + p 1 * u₀ - (b 1 + q 0 * u₁ + q 1 * u₀)) ^ 2
            = ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * (u₀ ^ 2 + u₁ ^ 2) := by ring
          _ = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by rw [hu, mul_one]
      have h1 : 0 ≤ dist (mk2 (b 0 + p 0 * u₀ - p 1 * u₁) (b 1 + p 0 * u₁ + p 1 * u₀))
          (mk2 (b 0 + q 0 * u₀ - q 1 * u₁) (b 1 + q 0 * u₁ + q 1 * u₀)) := dist_nonneg
      have h2 : 0 ≤ dist p q := dist_nonneg
      nlinarith }

private lemma frameIso_b₀ (b c : ℝ²) (hbc : dist b c = 1) : frameIso b c hbc b₀ = b := by
  ext i
  fin_cases i <;> simp [frameIso, b₀]

private lemma frameIso_c₀ (b c : ℝ²) (hbc : dist b c = 1) : frameIso b c hbc c₀ = c := by
  ext i
  fin_cases i <;> simp [frameIso, c₀]

private lemma eq_a₀_or_d₀_of_dist_one {y : ℝ²} (hb : dist y b₀ = 1) (hc : dist y c₀ = 1) :
    y = a₀ ∨ y = d₀ := by
  rw [dist_eq_one_iff] at hb hc
  simp only [b₀, c₀, mk2_zero, mk2_one, sub_zero] at hb hc
  have hy0 : y 0 = 1 / 2 := by linarith
  have hy1_sq : y 1 ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    nlinarith [sqrt3_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy1_sq with hy1 | hy1
  · left
    ext i
    fin_cases i
    · exact hy0
    · exact hy1
  · right
    ext i
    fin_cases i
    · exact hy0
    · exact hy1

private lemma eq_frame_a₀_or_d₀ {b c x : ℝ²} (hbc : dist b c = 1)
    (hxb : dist x b = 1) (hxc : dist x c = 1) :
    x = frameIso b c hbc a₀ ∨ x = frameIso b c hbc d₀ := by
  let f := frameIso b c hbc
  have hyb : dist (f.symm x) b₀ = 1 := by
    rw [← f.dist_eq (f.symm x) b₀, f.apply_symm_apply, frameIso_b₀]
    exact hxb
  have hyc : dist (f.symm x) c₀ = 1 := by
    rw [← f.dist_eq (f.symm x) c₀, f.apply_symm_apply, frameIso_c₀]
    exact hxc
  rcases eq_a₀_or_d₀_of_dist_one hyb hyc with h | h
  · left; exact f.symm_apply_eq.mp h
  · right; exact f.symm_apply_eq.mp h

private lemma dist_ne_one_of_two_common_unit {b c x y : ℝ²} (hbc : dist b c = 1) (hxy : x ≠ y)
    (hxb : dist x b = 1) (hxc : dist x c = 1) (hyb : dist y b = 1) (hyc : dist y c = 1) :
    dist x y ≠ 1 := by
  let f := frameIso b c hbc
  rcases eq_frame_a₀_or_d₀ hbc hxb hxc with rfl | rfl <;>
  rcases eq_frame_a₀_or_d₀ hbc hyb hyc with h | h
  · exact absurd h.symm hxy
  · rw [h, f.dist_eq]; exact dist_a₀_d₀_ne_one
  · rw [h, f.dist_eq, dist_comm]; exact dist_a₀_d₀_ne_one
  · exact absurd h.symm hxy

/-! ### `unitDistNum` on 4-element sets and isometry invariance -/

private lemma dist_out_mk {X : Type*} [MetricSpace X] (x y : X) :
    dist (s(x, y)).out.1 (s(x, y)).out.2 = dist x y := by
  have h : s((s(x, y)).out.1, (s(x, y)).out.2) = s(x, y) := Quot.out_eq s(x, y)
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

private lemma unitDistNum_image_isometry (f : ℝ² ≃ᵢ ℝ²) (A : Finset ℝ²) :
    unitDistNum (A.image f) = unitDistNum A := by
  classical
  unfold unitDistNum
  refine Finset.card_bij (fun p _ => Sym2.map f.symm p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_sym2_iff] at hp ⊢
    refine ⟨?_, ?_⟩
    · intro x hx
      induction p using Sym2.ind with
      | _ u v =>
        change x ∈ s(f.symm u, f.symm v) at hx
        simp only [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp (hp.1 u (Sym2.mem_mk_left u v))
          simpa using hu'
        · obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp (hp.1 v (Sym2.mem_mk_right u v))
          simpa using hv'
    · induction p using Sym2.ind with
      | _ u v =>
        change dist (s(f.symm u, f.symm v)).out.1 (s(f.symm u, f.symm v)).out.2 = 1
        rw [dist_out_mk, f.symm.dist_eq, ← dist_out_mk]
        exact hp.2
  · intro p₁ _ p₂ _ h
    have := congrArg (Sym2.map f) h
    simpa [Sym2.map_map] using this
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_sym2_iff] at hq
    refine ⟨Sym2.map f q, ?_, by simp [Sym2.map_map]⟩
    simp only [Finset.mem_filter, Finset.mem_sym2_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      induction q using Sym2.ind with
      | _ u v =>
        change x ∈ s(f u, f v) at hx
        simp only [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_image_of_mem f (hq.1 u (Sym2.mem_mk_left u v))
        · exact Finset.mem_image_of_mem f (hq.1 v (Sym2.mem_mk_right u v))
    · induction q using Sym2.ind with
      | _ u v =>
        change dist (s(f u, f v)).out.1 (s(f u, f v)).out.2 = 1
        rw [dist_out_mk, f.dist_eq, ← dist_out_mk]
        exact hq.2

private lemma filter_unitDist_subset_pairs4 {w x y z : ℝ²} :
    ({w, x, y, z} : Finset ℝ²).sym2.filter (fun p => dist p.out.1 p.out.2 = 1) ⊆
      ({s(w, x), s(w, y), s(w, z), s(x, y), s(x, z), s(y, z)} : Finset (Sym2 ℝ²)) := by
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_sym2_iff, Finset.mem_insert,
    Finset.mem_singleton] at hp ⊢
  induction p using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by
      rintro rfl
      rw [dist_out_mk, dist_self] at hp
      norm_num at hp
    have hu := hp.1 u (Sym2.mem_mk_left u v)
    have hv := hp.1 v (Sym2.mem_mk_right u v)
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    · exact absurd rfl huv
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl Sym2.eq_swap
    · exact absurd rfl huv
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
    · exact absurd rfl huv
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap))))
    · exact absurd rfl huv

private lemma sym2_ne_of_ne {α : Type*} {a b c d : α}
    (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) : s(a, b) ≠ s(c, d) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h1 with h | h <;> exact h rfl
  · rcases h2 with h | h <;> exact h rfl

private lemma card_pairs4_eq_six {w x y z : ℝ²}
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({s(w, x), s(w, y), s(w, z), s(x, y), s(x, z), s(y, z)} : Finset (Sym2 ℝ²)).card = 6 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    exact sym2_ne_of_ne (Or.inl hxy) (Or.inl hxz)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨sym2_ne_of_ne (Or.inr hyz) (Or.inl hxz), sym2_ne_of_ne (Or.inl hxy) (Or.inl hxz)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨sym2_ne_of_ne (Or.inl hwx) (Or.inl hwy),
      sym2_ne_of_ne (Or.inl hwx) (Or.inl hwz),
      sym2_ne_of_ne (Or.inl hwy) (Or.inl hwz)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨sym2_ne_of_ne (Or.inr hyz) (Or.inl hwz),
      sym2_ne_of_ne (Or.inl hwx) (Or.inl hwy),
      sym2_ne_of_ne (Or.inl hwx) (Or.inl hwz),
      sym2_ne_of_ne (Or.inl hwy) (Or.inl hwz)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨sym2_ne_of_ne (Or.inr hxy) (Or.inl hwy),
      sym2_ne_of_ne (Or.inr hxz) (Or.inl hwz),
      sym2_ne_of_ne (Or.inl hwx) (Or.inl hwy),
      sym2_ne_of_ne (Or.inl hwx) (Or.inl hwz),
      sym2_ne_of_ne (Or.inl hwy) (Or.inl hwz)⟩

private lemma unitDistNum_diamond : unitDistNum ({a₀, b₀, c₀, d₀} : Finset ℝ²) = 5 := by
  classical
  unfold unitDistNum
  have hS : ({a₀, b₀, c₀, d₀} : Finset ℝ²).sym2.filter (fun p => dist p.out.1 p.out.2 = 1) =
      {s(a₀, b₀), s(a₀, c₀), s(b₀, c₀), s(b₀, d₀), s(c₀, d₀)} := by
    ext p
    constructor
    · intro hp
      have h6 := filter_unitDist_subset_pairs4 hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h6 ⊢
      rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exfalso
        have hd := (Finset.mem_filter.mp hp).2
        rw [dist_out_mk] at hd
        exact dist_a₀_d₀_ne_one hd
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · intro hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [Finset.mem_filter, Finset.mem_sym2_iff]
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by intro u hu; simp [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> simp,
          by rw [dist_out_mk]; exact dist_a₀_b₀⟩
      · exact ⟨by intro u hu; simp [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> simp,
          by rw [dist_out_mk]; exact dist_a₀_c₀⟩
      · exact ⟨by intro u hu; simp [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> simp,
          by rw [dist_out_mk]; exact dist_b₀_c₀⟩
      · exact ⟨by intro u hu; simp [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> simp,
          by rw [dist_out_mk]; exact dist_b₀_d₀⟩
      · exact ⟨by intro u hu; simp [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> simp,
          by rw [dist_out_mk]; exact dist_c₀_d₀⟩
  rw [hS, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    exact sym2_ne_of_ne (Or.inl b₀_ne_c₀) (Or.inl b₀_ne_d₀)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨sym2_ne_of_ne (Or.inr c₀_ne_d₀) (Or.inl b₀_ne_d₀),
      sym2_ne_of_ne (Or.inl b₀_ne_c₀) (Or.inl b₀_ne_d₀)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨sym2_ne_of_ne (Or.inl a₀_ne_b₀) (Or.inl a₀_ne_c₀),
      sym2_ne_of_ne (Or.inl a₀_ne_b₀) (Or.inl a₀_ne_d₀),
      sym2_ne_of_ne (Or.inl a₀_ne_c₀) (Or.inl a₀_ne_d₀)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨sym2_ne_of_ne (Or.inr b₀_ne_c₀) (Or.inl a₀_ne_c₀),
      sym2_ne_of_ne (Or.inl a₀_ne_b₀) (Or.inl a₀_ne_c₀),
      sym2_ne_of_ne (Or.inl a₀_ne_b₀) (Or.inl a₀_ne_d₀),
      sym2_ne_of_ne (Or.inl a₀_ne_c₀) (Or.inl a₀_ne_d₀)⟩

private lemma card_eq_four_iff {B : Finset ℝ²} (hB : B.card = 4) :
    ∃ w x y z : ℝ², w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ B = {w, x, y, z} := by
  obtain ⟨w, s1, hws1, rfl, hs1⟩ := Finset.card_eq_succ.mp hB
  obtain ⟨x, s2, hxs2, rfl, hs2⟩ := Finset.card_eq_succ.mp hs1
  obtain ⟨y, s3, hys3, rfl, hs3⟩ := Finset.card_eq_succ.mp hs2
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hs3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hws1 hxs2 hys3
  exact ⟨w, x, y, z, hws1.1, hws1.2.1, hws1.2.2, hxs2.1, hxs2.2, hys3, rfl⟩

private lemma unitDistNum_le_five_of_card_four {B : Finset ℝ²} (hB : B.card = 4) :
    unitDistNum B ≤ 5 := by
  classical
  obtain ⟨w, x, y, z, hwx, hwy, hwz, hxy, hxz, hyz, rfl⟩ := card_eq_four_iff hB
  let P : Finset (Sym2 ℝ²) := {s(w, x), s(w, y), s(w, z), s(x, y), s(x, z), s(y, z)}
  have hsub : ({w, x, y, z} : Finset ℝ²).sym2.filter (fun p => dist p.out.1 p.out.2 = 1) ⊆ P :=
    filter_unitDist_subset_pairs4
  have hPcard : P.card = 6 := card_pairs4_eq_six hwx hwy hwz hxy hxz hyz
  have hle6 : unitDistNum ({w, x, y, z} : Finset ℝ²) ≤ 6 :=
    (Finset.card_le_card hsub).trans hPcard.le
  by_contra hlt
  have heq6 : ({w, x, y, z} : Finset ℝ²).sym2.filter (fun p => dist p.out.1 p.out.2 = 1) = P :=
    Finset.eq_of_subset_of_card_le hsub (by unfold unitDistNum at hlt; omega)
  have hmem : ∀ p ∈ P, dist p.out.1 p.out.2 = 1 := by
    intro p hp
    rw [← heq6, Finset.mem_filter] at hp
    exact hp.2
  have h_wx : s(w, x) ∈ P := Finset.mem_insert_self _ _
  have h_wy : s(w, y) ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h_wz : s(w, z) ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h_xy : s(x, y) ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have h_xz : s(x, z) ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
  have h_yz : s(y, z) ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
  have h1 : dist w x = 1 := by simpa [dist_out_mk] using hmem s(w, x) h_wx
  have h2 : dist w y = 1 := by simpa [dist_out_mk] using hmem s(w, y) h_wy
  have h3 : dist w z = 1 := by simpa [dist_out_mk] using hmem s(w, z) h_wz
  have h4 : dist x y = 1 := by simpa [dist_out_mk] using hmem s(x, y) h_xy
  have h5 : dist x z = 1 := by simpa [dist_out_mk] using hmem s(x, z) h_xz
  have h6 : dist y z = 1 := by simpa [dist_out_mk] using hmem s(y, z) h_yz
  exact dist_ne_one_of_two_common_unit h1 hyz
    (by rw [dist_comm]; exact h2) (by rw [dist_comm]; exact h4)
    (by rw [dist_comm]; exact h3) (by rw [dist_comm]; exact h5) h6

private lemma maxUnitDistances_four : maxUnitDistances 4 = 5 := by
  unfold maxUnitDistances
  apply le_antisymm
  · refine csSup_le ⟨5, ⟨{a₀, b₀, c₀, d₀}, card_diamond, unitDistNum_diamond⟩⟩ ?_
    rintro m ⟨B, hB, rfl⟩
    exact unitDistNum_le_five_of_card_four hB
  · refine le_csSup ?_ ⟨{a₀, b₀, c₀, d₀}, card_diamond, unitDistNum_diamond⟩
    exact ⟨5, fun m ⟨B, hB, hm⟩ => hm ▸ unitDistNum_le_five_of_card_four hB⟩

private lemma build_diamond_iso {B : Finset ℝ²} {p₁ p₂ p₃ p₄ : ℝ²}
    (h14 : p₁ ≠ p₄)
    (h23 : dist p₂ p₃ = 1) (h12 : dist p₁ p₂ = 1) (h13 : dist p₁ p₃ = 1)
    (h42 : dist p₄ p₂ = 1) (h43 : dist p₄ p₃ = 1)
    (hset : ({p₁, p₂, p₃, p₄} : Set ℝ²) = (B : Set ℝ²)) :
    ∃ f : ℝ² ≃ᵢ ℝ², f '' ({a₀, b₀, c₀, d₀} : Set ℝ²) = (B : Set ℝ²) := by
  let f := frameIso p₂ p₃ h23
  refine ⟨f, ?_⟩
  rw [← hset]
  have hp₁ := eq_frame_a₀_or_d₀ h23 h12 h13
  have hp₄ := eq_frame_a₀_or_d₀ h23 h42 h43
  have hpair : ({f a₀, f d₀} : Set ℝ²) = {p₁, p₄} := by
    rcases hp₁ with h₁ | h₁ <;> rcases hp₄ with h₄ | h₄
    · exact absurd (h₁.trans h₄.symm) h14
    · rw [h₁, h₄]
    · rw [h₁, h₄, Set.pair_comm]
    · exact absurd (h₁.trans h₄.symm) h14
  have hfb : f b₀ = p₂ := frameIso_b₀ p₂ p₃ h23
  have hfc : f c₀ = p₃ := frameIso_c₀ p₂ p₃ h23
  ext q
  simp only [Set.image_insert_eq, Set.image_singleton, hfb, hfc,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  have hq_iff : (q = f a₀ ∨ q = f d₀) ↔ (q = p₁ ∨ q = p₄) := by
    have := Set.ext_iff.mp hpair q
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  tauto

private lemma exists_iso_of_unitDistNum_five {B : Finset ℝ²} (hB : B.card = 4)
    (h5 : unitDistNum B = 5) :
    ∃ f : ℝ² ≃ᵢ ℝ², f '' ({a₀, b₀, c₀, d₀} : Set ℝ²) = (B : Set ℝ²) := by
  classical
  obtain ⟨w, x, y, z, hwx, hwy, hwz, hxy, hxz, hyz, rfl⟩ := card_eq_four_iff hB
  let P : Finset (Sym2 ℝ²) := {s(w, x), s(w, y), s(w, z), s(x, y), s(x, z), s(y, z)}
  let U := ({w, x, y, z} : Finset ℝ²).sym2.filter (fun p => dist p.out.1 p.out.2 = 1)
  have hsub : U ⊆ P := filter_unitDist_subset_pairs4
  have hPcard : P.card = 6 := card_pairs4_eq_six hwx hwy hwz hxy hxz hyz
  have hUcard : U.card = 5 := h5
  have hdiff_card : (P \ U).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hPcard, hUcard]
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hdiff_card
  have hmem_of_ne : ∀ p ∈ P, p ≠ e₀ → dist p.out.1 p.out.2 = 1 := by
    intro p hp hne
    have hpU : p ∈ U := by
      by_contra hnotU
      have : p ∈ P \ U := Finset.mem_sdiff.mpr ⟨hp, hnotU⟩
      rw [he₀, Finset.mem_singleton] at this
      exact hne this
    exact (Finset.mem_filter.mp hpU).2
  have he₀P : e₀ ∈ P := (Finset.mem_sdiff.mp (he₀ ▸ Finset.mem_singleton_self e₀)).1
  have hp_dist : ∀ u v : ℝ², s(u, v) ∈ P → s(u, v) ≠ e₀ → dist u v = 1 := fun u v h1 h2 => by
    simpa [dist_out_mk] using hmem_of_ne s(u, v) h1 h2
  have h_wx : s(w, x) ∈ P := Finset.mem_insert_self _ _
  have h_wy : s(w, y) ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h_wz : s(w, z) ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h_xy : s(x, y) ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have h_xz : s(x, z) ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
  have h_yz : s(y, z) ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
  simp only [P, Finset.mem_insert, Finset.mem_singleton] at he₀P
  rcases he₀P with rfl | rfl | rfl | rfl | rfl | rfl
  · -- e₀ = s(w, x): spine is (y, z)
    refine build_diamond_iso hwx
      (hp_dist y z h_yz (sym2_ne_of_ne (Or.inl hwy.symm) (Or.inl hxy.symm)))
      (hp_dist w y h_wy (sym2_ne_of_ne (Or.inr hxy.symm) (Or.inl hwx)))
      (hp_dist w z h_wz (sym2_ne_of_ne (Or.inr hxz.symm) (Or.inl hwx)))
      (hp_dist x y h_xy (sym2_ne_of_ne (Or.inl hwx.symm) (Or.inr hwy.symm)))
      (hp_dist x z h_xz (sym2_ne_of_ne (Or.inl hwx.symm) (Or.inr hwz.symm)))
      (by ext q; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
  · -- e₀ = s(w, y): spine is (x, z)
    refine build_diamond_iso hwy
      (hp_dist x z h_xz (sym2_ne_of_ne (Or.inl hwx.symm) (Or.inl hxy)))
      (hp_dist w x h_wx (sym2_ne_of_ne (Or.inr hxy) (Or.inl hwy)))
      (hp_dist w z h_wz (sym2_ne_of_ne (Or.inr hyz.symm) (Or.inl hwy)))
      (by rw [dist_comm]; exact hp_dist x y h_xy (sym2_ne_of_ne (Or.inl hwx.symm) (Or.inl hxy)))
      (hp_dist y z h_yz (sym2_ne_of_ne (Or.inl hwy.symm) (Or.inr hwz.symm)))
      (by ext q; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
  · -- e₀ = s(w, z): spine is (x, y)
    refine build_diamond_iso hwz
      (hp_dist x y h_xy (sym2_ne_of_ne (Or.inl hwx.symm) (Or.inl hxz)))
      (hp_dist w x h_wx (sym2_ne_of_ne (Or.inr hxz) (Or.inl hwz)))
      (hp_dist w y h_wy (sym2_ne_of_ne (Or.inr hyz) (Or.inl hwz)))
      (by rw [dist_comm]; exact hp_dist x z h_xz (sym2_ne_of_ne (Or.inl hwx.symm) (Or.inl hxz)))
      (by rw [dist_comm]; exact hp_dist y z h_yz (sym2_ne_of_ne (Or.inl hwy.symm) (Or.inl hyz)))
      (by simp only [Finset.coe_insert, Finset.coe_singleton])
  · -- e₀ = s(x, y): spine is (w, z)
    refine build_diamond_iso hxy
      (hp_dist w z h_wz (sym2_ne_of_ne (Or.inl hwx) (Or.inl hwy)))
      (by rw [dist_comm]; exact hp_dist w x h_wx (sym2_ne_of_ne (Or.inl hwx) (Or.inl hwy)))
      (hp_dist x z h_xz (sym2_ne_of_ne (Or.inr hyz.symm) (Or.inl hxy)))
      (by rw [dist_comm]; exact hp_dist w y h_wy (sym2_ne_of_ne (Or.inl hwx) (Or.inl hwy)))
      (hp_dist y z h_yz (sym2_ne_of_ne (Or.inl hxy.symm) (Or.inr hxz.symm)))
      (by ext q; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
  · -- e₀ = s(x, z): spine is (w, y)
    refine build_diamond_iso hxz
      (hp_dist w y h_wy (sym2_ne_of_ne (Or.inl hwx) (Or.inl hwz)))
      (by rw [dist_comm]; exact hp_dist w x h_wx (sym2_ne_of_ne (Or.inl hwx) (Or.inl hwz)))
      (hp_dist x y h_xy (sym2_ne_of_ne (Or.inr hyz) (Or.inl hxz)))
      (by rw [dist_comm]; exact hp_dist w z h_wz (sym2_ne_of_ne (Or.inl hwx) (Or.inl hwz)))
      (by rw [dist_comm]; exact hp_dist y z h_yz (sym2_ne_of_ne (Or.inl hxy.symm) (Or.inl hyz)))
      (by ext q; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
  · -- e₀ = s(y, z): spine is (w, x)
    refine build_diamond_iso hyz
      (hp_dist w x h_wx (sym2_ne_of_ne (Or.inl hwy) (Or.inl hwz)))
      (by rw [dist_comm]; exact hp_dist w y h_wy (sym2_ne_of_ne (Or.inl hwy) (Or.inl hwz)))
      (by rw [dist_comm]; exact hp_dist x y h_xy (sym2_ne_of_ne (Or.inl hxy) (Or.inl hxz)))
      (by rw [dist_comm]; exact hp_dist w z h_wz (sym2_ne_of_ne (Or.inl hwy) (Or.inl hwz)))
      (by rw [dist_comm]; exact hp_dist x z h_xz (sym2_ne_of_ne (Or.inl hxy) (Or.inl hxz)))
      (by ext q; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)

/-! ### Main Theorems -/

/--
For $n = 4$ there is, up to congruence, exactly one set of points in $\mathbb{R}^2$ which maximises
the number of unit distances: two unit equilateral triangles $abc$ and $bcd$ joined by the edge
$bc$, with $a \neq d$.
-/
theorem erdos_668.variants.four_points :
    ∃ a b c d : ℝ², dist a b = 1 ∧ dist a c = 1 ∧ dist b c = 1 ∧ dist b d = 1 ∧ dist c d = 1 ∧
      ({a, b, c, d} : Finset ℝ²).card = 4 ∧
      ∀ B : Finset ℝ², B.card = 4 →
        (unitDistNum B = maxUnitDistances 4 ↔ ∃ f : ℝ² ≃ᵢ ℝ², f '' {a, b, c, d} = B) := by
  refine ⟨a₀, b₀, c₀, d₀, dist_a₀_b₀, dist_a₀_c₀, dist_b₀_c₀, dist_b₀_d₀, dist_c₀_d₀,
    card_diamond, fun B hB => ?_⟩
  rw [maxUnitDistances_four]
  constructor
  · exact exists_iso_of_unitDistNum_five hB
  · rintro ⟨f, hf⟩
    have hBeq : B = ({a₀, b₀, c₀, d₀} : Finset ℝ²).image f := by
      ext q
      have hq := Set.ext_iff.mp hf q
      simpa only [Finset.mem_coe, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
        Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] using hq.symm
    rw [hBeq, unitDistNum_image_isometry, unitDistNum_diamond]

/--
Is the number of incongruent $n$-point sets maximising the number of unit distances in $\mathbb{R}^2$
always $> 1$ for $n > 3$?

In fact this is $= 1$ for $n = 4$, the unique example given by two equilateral triangles joined
by an edge.
-/
theorem erdos_668.parts.ii :
    ¬ ∀ n : ℕ, 3 < n → ∃ A B : Finset ℝ², A.card = n ∧ B.card = n ∧
      unitDistNum A = maxUnitDistances n ∧ unitDistNum B = maxUnitDistances n ∧
      ¬ ∃ f : ℝ² ≃ᵢ ℝ², f '' A = B := by
  obtain ⟨a, b, c, d, -, -, -, -, -, -, h⟩ := erdos_668.variants.four_points
  intro H
  obtain ⟨A, B, hA, hB, hAm, hBm, hAB⟩ := H 4 (by norm_num)
  obtain ⟨f, hf⟩ := (h A hA).1 hAm
  obtain ⟨g, hg⟩ := (h B hB).1 hBm
  refine hAB ⟨f.symm.trans g, ?_⟩
  rw [← hf, ← hg]
  ext q
  simp only [Set.mem_image, IsometryEquiv.trans_apply]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, by simp⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨f p, ⟨p, hp, rfl⟩, by simp⟩

end Erdos668
