/-
Licensed under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Mathlib

/-!
# A criterion for the free Abelian group and the free group with the Graev metric to be zero-dimensional

O. V. Sipacheva, *Nonequality of dimensions for metric groups*, Topology Appl. 155 (2008), asks when the free group and the
free Abelian group of a metric space with the Graev extension of the metric are zero-dimensional, that is, have a base of
clopen sets (Problems 1 and 4).

* `GraevZeroDim.zeroDimensional_graev_iff`: for a metric with distances at most `1`, the free Abelian group with the Graev
  norm is zero-dimensional if and only if the metric satisfies the condition `GraevZeroDim.Separated`: there is a number `C`
  such that for every `s > 0` a clopen subset of the square lies between the set of the pairs with distance at most `s` and
  the set of the pairs with distance less than `C * s`.
* `GraevZeroDim.zeroDimensional_free_iff`: the same for the free group (from
  https://github.com/m5991/graev-free-group-criterion).
* `GraevZeroDim.zeroDimensional_free_iff_graev`: so the free group is zero-dimensional if and only if the free Abelian group is.
* `GraevZeroDim.exists_metric_zeroDimensional_both`: every Hausdorff uniformity with a countable base of sets that are clopen
  in the square comes from a metric for which both groups are zero-dimensional.

`gnorm` is the Graev norm of the free Abelian group `Y →₀ ℤ`, cut off at `1`: the infimum of `1` and of the sums of the
distances `dist x y` over all ways to write the element as a sum of elements `x - y`; `graevNorm` is this norm as a group
norm. `freeNorm` is the Graev norm of the free group. The written proof is in `PROOF.md`.

Everything before the heading "The free Abelian group with the Graev norm" is taken from
https://github.com/m5991/graev-free-group-criterion (Apache License 2.0), which in turn takes parts from
https://github.com/m5991/graev-metric-not-zero-dimensional and
https://github.com/m5991/complete-space-in-zero-dimensional-group; the part with this heading is taken from
https://github.com/m5991/graev-metric-not-zero-dimensional. The parts after it are new.
-/

/-! ## Lists of signed letters with non-crossing matchings -/

namespace GraevZeroDim

variable {A : Type*}

/-- `Null κ w c`: the list `w` of signed letters has a complete non-crossing matching in which every letter is matched with a letter
of the opposite sign, and the sum of the costs `κ a b` of the matched pairs is `c`. -/
inductive Null (κ : A → A → ℝ) : List (A × Bool) → ℝ → Prop
  | nil : Null κ [] 0
  | wrap {a b : A} {ε : Bool} {u v : List (A × Bool)} {c d : ℝ} : Null κ u c → Null κ v d →
      Null κ ((a, ε) :: (u ++ (b, !ε) :: v)) (c + d + κ a b)

namespace Null

variable {κ : A → A → ℝ}

theorem cast {w w' : List (A × Bool)} {c c' : ℝ} (h : Null κ w c) (hw : w = w') (hc : c = c') : Null κ w' c' := by
  subst hw; subst hc; exact h

theorem eq_zero {c : ℝ} (h : Null κ [] c) : c = 0 := by
  cases h; rfl

theorem nonneg (hκ : ∀ a b, 0 ≤ κ a b) {w : List (A × Bool)} {c : ℝ} (h : Null κ w c) : 0 ≤ c := by
  induction h with
  | nil => exact le_rfl
  | wrap _ _ ih1 ih2 => exact add_nonneg (add_nonneg ih1 ih2) (hκ _ _)

theorem append {u v : List (A × Bool)} {c d : ℝ} (hu : Null κ u c) (hv : Null κ v d) : Null κ (u ++ v) (c + d) := by
  induction hu with
  | nil => exact hv.cast (by simp) (by simp)
  | @wrap a b ε u1 v1 c1 d1 h1 _ _ ih2 => exact (wrap (a := a) (b := b) (ε := ε) h1 ih2).cast (by simp) (by ring)

/-- the first letter and its partner -/
theorem first {l : A × Bool} {w : List (A × Bool)} {c : ℝ} (h : Null κ (l :: w) c) :
    ∃ u v b c1 c2, w = u ++ (b, !l.2) :: v ∧ Null κ u c1 ∧ Null κ v c2 ∧ c = c1 + c2 + κ l.1 b := by
  cases h with
  | wrap h1 h2 => exact ⟨_, _, _, _, _, rfl, h1, h2, rfl⟩

theorem reverse (hs : ∀ a b, κ a b = κ b a) {w : List (A × Bool)} {c : ℝ} (h : Null κ w c) : Null κ w.reverse c := by
  induction h with
  | nil => exact nil
  | @wrap a b ε u v c d _ _ ih1 ih2 =>
    have h3 : Null κ ((b, !ε) :: (u.reverse ++ (a, !(!ε)) :: [])) (c + 0 + κ b a) := wrap ih1 nil
    exact (ih2.append h3).cast (by simp) (by rw [hs b a]; ring)

/-- the last letter and its partner -/
theorem last (hs : ∀ a b, κ a b = κ b a) {l : A × Bool} {w : List (A × Bool)} {c : ℝ} (h : Null κ (w ++ [l]) c) :
    ∃ u v b c1 c2, w = u ++ (b, !l.2) :: v ∧ Null κ u c1 ∧ Null κ v c2 ∧ c = c1 + c2 + κ b l.1 := by
  have h1 := h.reverse hs
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at h1
  obtain ⟨u, v, b, c1, c2, h2, h3, h4, h5⟩ := h1.first
  refine ⟨v.reverse, u.reverse, b, c2, c1, ?_, h4.reverse hs, h3.reverse hs, by rw [h5, hs l.1 b]; ring⟩
  have h6 := congrArg List.reverse h2
  simpa using h6

/-- A pair of adjacent letters `x`, `x⁻¹` can be removed. -/
theorem cancel (hκ : ∀ a b, 0 ≤ κ a b) (h0 : ∀ a, κ a a = 0) (hs : ∀ a b, κ a b = κ b a) (ht : ∀ a b c, κ a c ≤ κ a b + κ b c) :
    ∀ (n : ℕ) (u v : List (A × Bool)) (a : A) (ε : Bool) (c : ℝ), (u ++ v).length ≤ n →
      Null κ (u ++ (a, ε) :: (a, !ε) :: v) c → ∃ c', c' ≤ c ∧ Null κ (u ++ v) c' := by
  intro n
  induction n with
  | zero =>
    intro u v a ε c hn h
    have h1 : u = [] ∧ v = [] := by
      have : (u ++ v) = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)
      exact List.append_eq_nil_iff.1 this
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨0, h.nonneg hκ, nil⟩
  | succ n ih =>
    intro u v a ε c hn h
    cases u with
    | nil =>
      obtain ⟨u1, v1, b, c1, c2, h2, h3, h4, h5⟩ := h.first
      cases u1 with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h2
        obtain ⟨⟨rfl, -⟩, rfl⟩ := h2
        have := h3.eq_zero
        exact ⟨c2, by rw [h5, this, h0]; simp, h4⟩
      | cons l' u1' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        obtain ⟨u2, v2, d, c3, c4, h6, h7, h8, h9⟩ := h3.first
        subst h6
        have h10 : Null κ ((d, !(!ε)) :: (v2 ++ (b, !(!(!ε))) :: v1)) (c4 + c2 + κ d b) := wrap h8 h4
        refine ⟨c3 + (c4 + c2 + κ d b), ?_, (h7.append h10).cast (by simp) rfl⟩
        have h11 := ht d a b
        rw [hs d a] at h11
        simp only at h5 h9
        rw [h5, h9]
        linarith
    | cons l0 u' =>
      obtain ⟨u1, v1, b, c1, c2, h2, h3, h4, h5⟩ := (h.cast (List.cons_append ..) rfl).first
      have hlen : (u' ++ v).length ≤ n := by simpa using hn
      rcases List.append_eq_append_iff.1 h2 with ⟨m, h6, h7⟩ | ⟨m, h6, h7⟩
      · rcases m with _ | ⟨x, _ | ⟨y, m'⟩⟩
        · simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h7
          obtain ⟨⟨hab, hε⟩, hv1⟩ := h7
          rw [← hv1] at h4
          obtain ⟨y1, y2, d, c3, c4, h8, h9, h10, h11⟩ := h4.first
          have h12 : Null κ (l0 :: ((u1 ++ y1) ++ (d, !l0.2) :: y2)) (c1 + c3 + c4 + κ l0.1 d) := wrap (h3.append h9) h10
          refine ⟨_, ?_, h12.cast (by simp [h6, h8, hε]) rfl⟩
          have h13 := ht l0.1 a d
          simp only at h11
          rw [h5, h11, ← hab]
          linarith
        · simp only [List.singleton_append, List.cons.injEq, Prod.mk.injEq] at h7
          obtain ⟨hx, ⟨hab, hε⟩, hv1⟩ := h7
          rw [← hx] at h6
          rw [h6] at h3
          obtain ⟨x1, x2, d, c3, c4, h8, h9, h10, h11⟩ := h3.last hs
          have h12 : Null κ (l0 :: (x1 ++ (d, !l0.2) :: (x2 ++ v1))) (c3 + (c4 + c2) + κ l0.1 d) := wrap h9 (h10.append h4)
          refine ⟨_, ?_, h12.cast (by simp [h8, ← hv1, ← hε]) rfl⟩
          have h13 := ht l0.1 a d
          rw [hs a d] at h13
          simp only at h11
          rw [h5, h11, ← hab]
          linarith
        · simp only [List.cons_append, List.cons.injEq] at h7
          obtain ⟨hx, hy, hv⟩ := h7
          rw [← hx, ← hy] at h6
          rw [h6] at h3
          obtain ⟨c1', h8, h9⟩ := ih u' m' a ε c1 (by
            rw [hv] at hlen
            simp only [List.length_append, List.length_cons] at hlen ⊢
            omega) h3
          have h10 : Null κ (l0 :: ((u' ++ m') ++ (b, !l0.2) :: v1)) (c1' + c2 + κ l0.1 b) := wrap h9 h4
          exact ⟨_, by rw [h5]; linarith, h10.cast (by simp [hv]) rfl⟩
      · rcases m with _ | ⟨x, m'⟩
        · simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h7
          obtain ⟨⟨hab, hε⟩, hv1⟩ := h7
          rw [hv1] at h4
          obtain ⟨y1, y2, d, c3, c4, h8, h9, h10, h11⟩ := h4.first
          have h12 : Null κ (l0 :: ((u1 ++ y1) ++ (d, !l0.2) :: y2)) (c1 + c3 + c4 + κ l0.1 d) := wrap (h3.append h9) h10
          refine ⟨_, ?_, h12.cast (by simp [h6, h8, ← hε]) rfl⟩
          have h13 := ht l0.1 a d
          simp only at h11
          rw [h5, h11, hab]
          linarith
        · simp only [List.cons_append, List.cons.injEq] at h7
          obtain ⟨hx, hv1⟩ := h7
          rw [hv1] at h4
          obtain ⟨c2', h8, h9⟩ := ih m' v a ε c2 (by
            rw [h6] at hlen
            simp only [List.length_append, List.length_cons] at hlen ⊢
            omega) h4
          have h10 : Null κ (l0 :: (u1 ++ (b, !l0.2) :: (m' ++ v))) (c1 + c2' + κ l0.1 b) := wrap h3 h9
          exact ⟨_, by rw [h5]; linarith, h10.cast (by simp [h6, ← hx]) rfl⟩

/-- A pair of adjacent letters `x`, `x⁻¹` can be inserted. -/
theorem insert (h0 : ∀ a, κ a a = 0) :
    ∀ (n : ℕ) (u v : List (A × Bool)) (a : A) (ε : Bool) (c : ℝ), (u ++ v).length ≤ n →
      Null κ (u ++ v) c → Null κ (u ++ (a, ε) :: (a, !ε) :: v) c := by
  intro n
  induction n with
  | zero =>
    intro u v a ε c hn h
    have h1 : u = [] ∧ v = [] := List.append_eq_nil_iff.1 (List.length_eq_zero_iff.1 (Nat.le_zero.1 hn))
    obtain ⟨rfl, rfl⟩ := h1
    exact (wrap (a := a) (b := a) (ε := ε) nil nil).cast (by simp) (by rw [h0, h.eq_zero]; simp)
  | succ n ih =>
    intro u v a ε c hn h
    cases u with
    | nil => exact (wrap (a := a) (b := a) (ε := ε) nil h).cast (by simp) (by rw [h0]; simp)
    | cons l0 u' =>
      obtain ⟨u1, v1, b, c1, c2, h2, h3, h4, h5⟩ := (h.cast (List.cons_append ..) rfl).first
      have hlen : (u' ++ v).length ≤ n := by simpa using hn
      rcases List.append_eq_append_iff.1 h2 with ⟨m, h6, h7⟩ | ⟨m, h6, h7⟩
      · rw [h6] at h3
        have h8 := ih u' m a ε c1 (by
          rw [h7] at hlen
          simp only [List.length_append, List.length_cons] at hlen ⊢
          omega) h3
        have h9 : Null κ (l0 :: ((u' ++ (a, ε) :: (a, !ε) :: m) ++ (b, !l0.2) :: v1)) (c1 + c2 + κ l0.1 b) := wrap h8 h4
        exact h9.cast (by simp [h7]) h5.symm
      · rcases m with _ | ⟨x, m'⟩
        · simp only [List.nil_append] at h7
          have h8 := ih u1 [] a ε c1 (by
            rw [h6] at hlen
            simp only [List.length_append, List.append_nil] at hlen ⊢
            omega) (h3.cast (by simp) rfl)
          have h9 : Null κ (l0 :: ((u1 ++ (a, ε) :: (a, !ε) :: []) ++ (b, !l0.2) :: v1)) (c1 + c2 + κ l0.1 b) := wrap h8 h4
          exact h9.cast (by simp [h6, ← h7]) h5.symm
        · simp only [List.cons_append, List.cons.injEq] at h7
          obtain ⟨hx, hv1⟩ := h7
          rw [hv1] at h4
          have h8 := ih m' v a ε c2 (by
            rw [h6] at hlen
            simp only [List.length_append, List.length_cons] at hlen ⊢
            omega) h4
          have h9 : Null κ (l0 :: (u1 ++ (b, !l0.2) :: (m' ++ (a, ε) :: (a, !ε) :: v))) (c1 + c2 + κ l0.1 b) := wrap h3 h8
          exact h9.cast (by simp [h6, ← hx]) h5.symm

/-- A nonempty matched list contains two adjacent letters of opposite signs whose cost is at most the total cost. -/
theorem exists_adjacent (hκ : ∀ a b, 0 ≤ κ a b) {w : List (A × Bool)} {c : ℝ} (h : Null κ w c) (hw : w ≠ []) :
    ∃ u a b ε v, w = u ++ (a, ε) :: (b, !ε) :: v ∧ κ a b ≤ c := by
  induction h with
  | nil => exact absurd rfl hw
  | @wrap a b ε u v c d h1 h2 ih1 _ =>
    by_cases hu : u = []
    · subst hu
      exact ⟨[], a, b, ε, v, by simp, by linarith [h1.nonneg hκ, h2.nonneg hκ]⟩
    · obtain ⟨u0, a', b', ε', v0, h3, h4⟩ := ih1 hu
      exact ⟨(a, ε) :: u0, a', b', ε', v0 ++ (b, !ε) :: v, by simp [h3], by linarith [h2.nonneg hκ, hκ a b]⟩

theorem mono {κ' : A → A → ℝ} {K θ : ℝ} (h : ∀ a b, κ' a b ≤ K * κ a b + θ) (hθ : 0 ≤ θ) {w : List (A × Bool)} {c : ℝ}
    (hw : Null κ w c) : ∃ c', c' ≤ K * c + θ * w.length ∧ Null κ' w c' := by
  induction hw with
  | nil => exact ⟨0, by simp, nil⟩
  | @wrap a b ε u v c d _ _ ih1 ih2 =>
    obtain ⟨c1, h1, h2⟩ := ih1
    obtain ⟨c2, h3, h4⟩ := ih2
    refine ⟨c1 + c2 + κ' a b, ?_, wrap h2 h4⟩
    have hl : (((a, ε) :: (u ++ (b, !ε) :: v)).length : ℝ) = u.length + v.length + 2 := by
      simp only [List.length_cons, List.length_append]
      push_cast
      ring
    rw [hl]
    have e : K * (c + d + κ a b) + θ * ((u.length : ℝ) + v.length + 2) =
        (K * c + θ * u.length) + (K * d + θ * v.length) + (K * κ a b + θ) + θ := by ring
    rw [e]
    linarith [h a b]

theorem cost_mem {P : ℝ → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y)) (hκ : ∀ a b, P (κ a b))
    {w : List (A × Bool)} {c : ℝ} (h : Null κ w c) : P c := by
  induction h with
  | nil => exact h0
  | wrap _ _ ih1 ih2 => exact hadd _ _ (hadd _ _ ih1 ih2) (hκ _ _)

theorem map {B : Type*} (f : B → A) {w : List (B × Bool)} {c : ℝ} (h : Null (fun i j => κ (f i) (f j)) w c) :
    Null κ (w.map (Prod.map f id)) c := by
  induction h with
  | nil => exact nil
  | @wrap a b ε u v c d _ _ ih1 ih2 => exact (wrap (a := f a) (b := f b) (ε := ε) ih1 ih2).cast (by simp) rfl

theorem of_map {B : Type*} (f : B → A) : ∀ (n : ℕ) (w : List (B × Bool)) (c : ℝ), w.length ≤ n →
    Null κ (w.map (Prod.map f id)) c → Null (fun i j => κ (f i) (f j)) w c := by
  intro n
  induction n with
  | zero =>
    intro w c hn h
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)
    exact nil.cast rfl h.eq_zero.symm
  | succ n ih =>
    intro w c hn h
    cases w with
    | nil => exact nil.cast rfl h.eq_zero.symm
    | cons l w' =>
      obtain ⟨u, v, b, c1, c2, h2, h3, h4, h5⟩ := (h.cast (List.map_cons ..) rfl).first
      obtain ⟨w1, w2, h6, h7, h8⟩ := List.map_eq_append_iff.1 h2
      obtain ⟨l2, w3, h9, h10, h11⟩ := List.map_eq_cons_iff.1 h8
      have hlen : w'.length ≤ n := by simpa using hn
      rw [h6, h9] at hlen
      simp only [List.length_append, List.length_cons] at hlen
      have h12 := ih w1 c1 (by omega) (h7 ▸ h3)
      have h13 := ih w3 c2 (by omega) (h11 ▸ h4)
      have h14 : f l2.1 = b ∧ l2.2 = !l.2 := by
        have := Prod.mk.injEq .. ▸ h10
        simpa [Prod.map] using this
      have h15 : Null (fun i j => κ (f i) (f j)) ((l.1, l.2) :: (w1 ++ (l2.1, !l.2) :: w3)) (c1 + c2 + κ (f l.1) (f l2.1)) :=
        wrap h12 h13
      refine h15.cast ?_ ?_
      · rw [h6, h9, ← h14.2]
      · rw [h5, h14.1]
        rfl

end Null

/-- `Del κ w s c`: the list `s` is obtained from `w` by removing some letters, and the removed letters between two letters that stay
(and before the first and after the last one) have complete non-crossing matchings with the total cost `c`. -/
inductive Del (κ : A → A → ℝ) : List (A × Bool) → List (A × Bool) → ℝ → Prop
  | null {u : List (A × Bool)} {c : ℝ} : Null κ u c → Del κ u [] c
  | keep {u w s : List (A × Bool)} {l : A × Bool} {c d : ℝ} : Null κ u c → Del κ w s d → Del κ (u ++ l :: w) (l :: s) (c + d)

/-- every two adjacent letters of opposite signs have cost at least `a` -/
def Sparse (κ : A → A → ℝ) (a : ℝ) (w : List (A × Bool)) : Prop :=
  ∀ u x y ε v, w = u ++ (x, ε) :: (y, !ε) :: v → a ≤ κ x y

namespace Del

variable {κ : A → A → ℝ}

theorem cast {w w' s s' : List (A × Bool)} {c c' : ℝ} (h : Del κ w s c) (hw : w = w') (hs : s = s') (hc : c = c') :
    Del κ w' s' c' := by
  subst hw; subst hs; subst hc; exact h

theorem refl (w : List (A × Bool)) : Del κ w w 0 := by
  induction w with
  | nil => exact null Null.nil
  | cons l w ih => exact (keep Null.nil ih).cast (by simp) rfl (by simp)

theorem nonneg (hκ : ∀ a b, 0 ≤ κ a b) {w s : List (A × Bool)} {c : ℝ} (h : Del κ w s c) : 0 ≤ c := by
  induction h with
  | null h => exact h.nonneg hκ
  | keep h _ ih => exact add_nonneg (h.nonneg hκ) ih

theorem length_le {w s : List (A × Bool)} {c : ℝ} (h : Del κ w s c) : s.length ≤ w.length := by
  induction h with
  | null _ => simp
  | keep _ _ ih => simp only [List.length_append, List.length_cons]; omega

theorem mono {κ' : A → A → ℝ} {K θ : ℝ} (h : ∀ a b, κ' a b ≤ K * κ a b + θ) (hθ : 0 ≤ θ) {w s : List (A × Bool)} {c : ℝ}
    (hw : Del κ w s c) : ∃ c', c' ≤ K * c + θ * w.length ∧ Del κ' w s c' := by
  induction hw with
  | null h1 =>
    obtain ⟨c', h2, h3⟩ := h1.mono h hθ
    exact ⟨c', h2, null h3⟩
  | @keep u w s l c d h1 _ ih =>
    obtain ⟨c1, h2, h3⟩ := h1.mono h hθ
    obtain ⟨c2, h4, h5⟩ := ih
    refine ⟨c1 + c2, ?_, keep h3 h5⟩
    have hl : ((u ++ l :: w).length : ℝ) = u.length + w.length + 1 := by
      simp only [List.length_cons, List.length_append]
      push_cast
      ring
    rw [hl]
    have e : K * (c + d) + θ * ((u.length : ℝ) + w.length + 1) = (K * c + θ * u.length) + (K * d + θ * w.length) + θ := by ring
    rw [e]
    linarith

theorem cost_mem {P : ℝ → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y)) (hκ : ∀ a b, P (κ a b))
    {w s : List (A × Bool)} {c : ℝ} (h : Del κ w s c) : P c := by
  induction h with
  | null h => exact h.cost_mem h0 hadd hκ
  | keep h _ ih => exact hadd _ _ (h.cost_mem h0 hadd hκ) ih

theorem map {B : Type*} (f : B → A) {w s : List (B × Bool)} {c : ℝ} (h : Del (fun i j => κ (f i) (f j)) w s c) :
    Del κ (w.map (Prod.map f id)) (s.map (Prod.map f id)) c := by
  induction h with
  | null h => exact null (h.map f)
  | @keep u w s l c d h _ ih => exact (keep (l := Prod.map f id l) (h.map f) ih).cast (by simp) (by simp) rfl

theorem of_map {B : Type*} (f : B → A) {W S : List (A × Bool)} {c : ℝ} (h : Del κ W S c) :
    ∀ w : List (B × Bool), w.map (Prod.map f id) = W → ∃ s, s.map (Prod.map f id) = S ∧ Del (fun i j => κ (f i) (f j)) w s c := by
  induction h with
  | null h =>
    intro w hw
    exact ⟨[], rfl, null (Null.of_map f _ w _ le_rfl (hw ▸ h))⟩
  | keep h _ ih =>
    intro w hw
    obtain ⟨w1, w2, h6, h7, h8⟩ := List.map_eq_append_iff.1 hw
    obtain ⟨l2, w3, h9, h10, h11⟩ := List.map_eq_cons_iff.1 h8
    obtain ⟨s, h12, h13⟩ := ih w3 h11
    refine ⟨l2 :: s, by simp [h10, h12], ?_⟩
    rw [h6, h9]
    exact keep (Null.of_map f _ w1 _ le_rfl (h7 ▸ h)) h13

/-- Nothing can be removed with a small cost from a list in which adjacent letters of opposite signs are far from each other. -/
theorem eq_of_sparse (hκ : ∀ a b, 0 ≤ κ a b) {a : ℝ} {w s : List (A × Bool)} {c : ℝ} (h : Del κ w s c) (hw : Sparse κ a w)
    (hc : c < a) : s = w := by
  induction h with
  | @null u c h1 =>
    by_contra hne
    obtain ⟨u0, x, y, ε, v0, h2, h3⟩ := h1.exists_adjacent hκ (fun h => hne h.symm)
    linarith [hw u0 x y ε v0 h2]
  | @keep u w s l c d h1 h2 ih =>
    have hu : u = [] := by
      by_contra hne
      obtain ⟨u0, x, y, ε, v0, h3, h4⟩ := h1.exists_adjacent hκ hne
      have := hw u0 x y ε (v0 ++ l :: w) (by simp [h3])
      linarith [h2.nonneg hκ]
    subst hu
    have h5 : s = w := ih (fun u0 x y ε v0 h6 => hw (l :: u0) x y ε v0 (by simp [h6])) (by linarith [h1.nonneg hκ])
    simp [h5]

end Del


end GraevZeroDim

/-! ## The free group with the Graev norm

This part is taken from https://github.com/m5991/graev-metric-not-zero-dimensional (Apache License 2.0). -/

section FreePart

open Topology Filter Set

namespace GraevZeroDim

theorem min_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : min 1 (a + b) ≤ min 1 a + min 1 b := by
  rcases le_total 1 a with h | h
  · rw [min_eq_left h]
    linarith [min_le_left 1 (a + b), le_min zero_le_one hb]
  · rcases le_total 1 b with h' | h'
    · rw [min_eq_left h']
      linarith [min_le_left 1 (a + b), le_min zero_le_one ha]
    · rw [min_eq_right h, min_eq_right h']
      exact min_le_right _ _

variable {X : Type*} [MetricSpace X]

section Free

variable {Y : Type*}

/-- the absolute value of a homomorphism to the real numbers, cut off at `1` -/
noncomputable def lipNorm (φ : Y → ℝ) : GroupSeminorm (FreeGroup Y) where
  toFun g := min 1 |(FreeGroup.lift (fun x => Multiplicative.ofAdd (φ x)) g).toAdd|
  map_one' := by simp
  mul_le' a b := by
    rw [map_mul, toAdd_mul]
    exact (min_le_min_left 1 (abs_add_le _ _)).trans (min_add_le (abs_nonneg _) (abs_nonneg _))
  inv' a := by rw [map_inv, toAdd_inv, abs_neg]

theorem lipNorm_apply (φ : Y → ℝ) (g : FreeGroup Y) :
    lipNorm φ g = min 1 |(FreeGroup.lift (fun x => Multiplicative.ofAdd (φ x)) g).toAdd| := rfl

variable [MetricSpace Y]

/-- `M` is a seminorm on the free group that is invariant under conjugation, for which two generators do not have a larger
distance than in `Y`, and for which the generators have at most the norm `1`. -/
structure Admissible (M : GroupSeminorm (FreeGroup Y)) : Prop where
  conj : ∀ a b, M (a * b * a⁻¹) = M b
  le_dist : ∀ x y, M (FreeGroup.of x * (FreeGroup.of y)⁻¹) ≤ dist x y
  le_one : ∀ x, M (FreeGroup.of x) ≤ 1

/-- the Graev norm on the free group: the largest admissible seminorm -/
noncomputable def freeNorm (g : FreeGroup Y) : ℝ := sSup {r | ∃ M : GroupSeminorm (FreeGroup Y), Admissible M ∧ M g = r}

theorem admissible_lipNorm {φ : Y → ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ dist x y) : Admissible (lipNorm φ) where
  conj a b := by
    have h : FreeGroup.lift (fun x => Multiplicative.ofAdd (φ x)) (a * b * a⁻¹) =
        FreeGroup.lift (fun x => Multiplicative.ofAdd (φ x)) b := by
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
    rw [lipNorm_apply, lipNorm_apply, h]
  le_dist x y := by
    rw [lipNorm_apply, map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, ← div_eq_mul_inv, ← ofAdd_sub, toAdd_ofAdd]
    exact (min_le_right _ _).trans (hφ x y)
  le_one x := min_le_left _ _

theorem exists_bound (g : FreeGroup Y) : ∃ C, ∀ M : GroupSeminorm (FreeGroup Y), Admissible M → M g ≤ C := by
  induction g using FreeGroup.induction_on with
  | one => exact ⟨0, fun M _ => (map_one_eq_zero M).le⟩
  | of x => exact ⟨1, fun M h => h.le_one x⟩
  | inv_of x _ => exact ⟨1, fun M h => (map_inv_eq_map M _).trans_le (h.le_one x)⟩
  | mul a b ha hb =>
    obtain ⟨C, hC⟩ := ha
    obtain ⟨C', hC'⟩ := hb
    exact ⟨C + C', fun M h => (map_mul_le_add M a b).trans (add_le_add (hC M h) (hC' M h))⟩

theorem le_freeNorm {M : GroupSeminorm (FreeGroup Y)} (hM : Admissible M) (g : FreeGroup Y) : M g ≤ freeNorm g := by
  obtain ⟨C, hC⟩ := exists_bound g
  refine le_csSup ⟨C, ?_⟩ ⟨M, hM, rfl⟩
  rintro r ⟨M', hM', rfl⟩
  exact hC M' hM'

theorem admissible_zero : Admissible (lipNorm fun _ : Y => 0) := admissible_lipNorm fun x y => by simp

theorem freeNorm_le {g : FreeGroup Y} {C : ℝ} (h : ∀ M : GroupSeminorm (FreeGroup Y), Admissible M → M g ≤ C) : freeNorm g ≤ C := by
  refine csSup_le ⟨_, _, admissible_zero, rfl⟩ ?_
  rintro r ⟨M, hM, rfl⟩
  exact h M hM

/-- the Graev norm is a seminorm, too -/
noncomputable def freeSeminorm (Y : Type*) [MetricSpace Y] : GroupSeminorm (FreeGroup Y) where
  toFun := freeNorm
  map_one' := le_antisymm (freeNorm_le fun M _ => (map_one_eq_zero M).le)
    ((map_one_eq_zero (lipNorm fun _ : Y => 0)).symm.le.trans (le_freeNorm admissible_zero 1))
  mul_le' a b := freeNorm_le fun M hM => (map_mul_le_add M a b).trans (add_le_add (le_freeNorm hM a) (le_freeNorm hM b))
  inv' a := by
    have h : ∀ a : FreeGroup Y, freeNorm a⁻¹ ≤ freeNorm a := fun a =>
      freeNorm_le fun M hM => (map_inv_eq_map M a).trans_le (le_freeNorm hM a)
    exact le_antisymm (h a) (by simpa using h a⁻¹)

theorem admissible_freeSeminorm : Admissible (freeSeminorm Y) where
  conj a b := by
    have h : ∀ a b : FreeGroup Y, freeNorm (a * b * a⁻¹) ≤ freeNorm b := fun a b =>
      freeNorm_le fun M hM => (hM.conj a b).trans_le (le_freeNorm hM b)
    refine le_antisymm (h a b) ?_
    have h1 := h a⁻¹ (a * b * a⁻¹)
    rw [show a⁻¹ * (a * b * a⁻¹) * a⁻¹⁻¹ = b by group] at h1
    exact h1
  le_dist x y := freeNorm_le fun M hM => hM.le_dist x y
  le_one x := freeNorm_le fun M hM => hM.le_one x

theorem freeNorm_pow_le (x y : Y) (n : ℕ) : freeNorm ((FreeGroup.of x * (FreeGroup.of y)⁻¹) ^ n) ≤ n * dist x y := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact (map_one_eq_zero (freeSeminorm Y)).le
  | succ n ih =>
    rw [pow_succ]
    refine (map_mul_le_add (freeSeminorm Y) _ _).trans ?_
    push_cast
    linarith [ih, (admissible_freeSeminorm (Y := Y)).le_dist x y, show freeSeminorm Y ((FreeGroup.of x * (FreeGroup.of y)⁻¹) ^ n) =
      freeNorm ((FreeGroup.of x * (FreeGroup.of y)⁻¹) ^ n) from rfl]

theorem le_freeNorm_pow (x y : Y) (n : ℕ) : min 1 (n * dist x y) ≤ freeNorm ((FreeGroup.of x * (FreeGroup.of y)⁻¹) ^ n) := by
  have h1 : Admissible (lipNorm fun z : Y => dist z y) := admissible_lipNorm fun u v => by
    simpa [Real.dist_eq] using abs_dist_sub_le u v y
  refine le_trans (le_of_eq ?_) (le_freeNorm h1 _)
  rw [lipNorm_apply, map_pow, map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, dist_self, ofAdd_zero, inv_one, mul_one, toAdd_pow,
    toAdd_ofAdd, nsmul_eq_mul, abs_of_nonneg (mul_nonneg n.cast_nonneg dist_nonneg)]

/-- the neighbourhoods of the neutral element for the Graev norm -/
@[instance_reducible]
noncomputable def freeBasis (Y : Type*) [MetricSpace Y] : GroupFilterBasis (FreeGroup Y) where
  sets := {U | ∃ ε : ℝ, 0 < ε ∧ U = {g | freeNorm g < ε}}
  nonempty := ⟨_, 1, one_pos, rfl⟩
  inter_sets := by
    rintro _ _ ⟨ε, hε, rfl⟩ ⟨ε', hε', rfl⟩
    refine ⟨_, ⟨min ε ε', lt_min hε hε', rfl⟩, fun g hg => ?_⟩
    have h1 : freeNorm g < min ε ε' := hg
    exact ⟨h1.trans_le (min_le_left _ _), h1.trans_le (min_le_right _ _)⟩
  one' := by
    rintro _ ⟨ε, hε, rfl⟩
    exact (map_one_eq_zero (freeSeminorm Y)).trans_lt hε
  mul' := by
    rintro _ ⟨ε, hε, rfl⟩
    refine ⟨_, ⟨ε / 2, half_pos hε, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have h1 : freeNorm (a * b) ≤ freeNorm a + freeNorm b := map_mul_le_add (freeSeminorm Y) a b
    change freeNorm (a * b) < ε
    linarith [show freeNorm a < ε / 2 from ha, show freeNorm b < ε / 2 from hb]
  inv' := by
    rintro _ ⟨ε, hε, rfl⟩
    exact ⟨_, ⟨ε, hε, rfl⟩, fun g hg => (map_inv_eq_map (freeSeminorm Y) g).trans_lt hg⟩
  conj' := by
    rintro x _ ⟨ε, hε, rfl⟩
    exact ⟨_, ⟨ε, hε, rfl⟩, fun g hg => (admissible_freeSeminorm.conj x g).trans_lt hg⟩

/-- the topology on the free group that is given by the Graev norm -/
@[instance_reducible]
noncomputable def freeTopology (Y : Type*) [MetricSpace Y] : TopologicalSpace (FreeGroup Y) := (freeBasis Y).topology

theorem isTopologicalGroup_free : @IsTopologicalGroup (FreeGroup Y) (freeTopology Y) _ := (freeBasis Y).isTopologicalGroup

theorem nhds_one_free : (@nhds _ (freeTopology Y) 1).HasBasis (fun ε : ℝ => 0 < ε) (fun ε => {g | freeNorm g < ε}) := by
  refine ⟨fun U => (freeBasis Y).nhds_one_hasBasis.mem_iff.trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨ε, hε, rfl⟩, h⟩
    exact ⟨ε, hε, h⟩
  · rintro ⟨ε, hε, h⟩
    exact ⟨_, ⟨ε, hε, rfl⟩, h⟩

end Free

end GraevZeroDim

end FreePart

section FreePositive

open Topology Uniformity Filter Set

universe u

namespace GraevZeroDim

/-! ## The free group of a strongly zero-dimensional space -/

section Representation

variable {X : Type*}

/-- the product of the elements `u * (x * y⁻¹) * u⁻¹` for the triples `(u, x, y)` of `L` -/
def ftotal (L : List (FreeGroup X × X × X)) : FreeGroup X :=
  (L.map fun t => t.1 * (FreeGroup.of t.2.1 * (FreeGroup.of t.2.2)⁻¹) * t.1⁻¹).prod

theorem ftotal_cons (t : FreeGroup X × X × X) (L : List (FreeGroup X × X × X)) :
    ftotal (t :: L) = t.1 * (FreeGroup.of t.2.1 * (FreeGroup.of t.2.2)⁻¹) * t.1⁻¹ * ftotal L := by simp [ftotal]

theorem ftotal_append (L M : List (FreeGroup X × X × X)) : ftotal (L ++ M) = ftotal L * ftotal M := by simp [ftotal]

theorem ftotal_conj (v : FreeGroup X) (L : List (FreeGroup X × X × X)) :
    ftotal (L.map fun t => (v * t.1, t.2)) = v * ftotal L * v⁻¹ := by
  induction L with
  | nil => simp [ftotal]
  | cons t L ih =>
    rw [List.map_cons, ftotal_cons, ftotal_cons, ih]
    group

/-- a homomorphism that has the same values at `x` and `y` for all triples `(u, x, y)` of `L` -/
theorem lift_ftotal {G : Type*} [Group G] (φ : X → G) (L : List (FreeGroup X × X × X)) (h : ∀ t ∈ L, φ t.2.1 = φ t.2.2) :
    FreeGroup.lift φ (ftotal L) = 1 := by
  induction L with
  | nil => simp [ftotal]
  | cons t L ih =>
    rw [ftotal_cons, map_mul, ih fun t ht => h t (List.mem_cons_of_mem _ ht)]
    simp [h t List.mem_cons_self]

variable [MetricSpace X]

/-- the sum of the distances of `x` and `y` for the triples `(u, x, y)` of `L` -/
noncomputable def fcost (L : List (FreeGroup X × X × X)) : ℝ := (L.map fun t => dist t.2.1 t.2.2).sum

theorem fcost_cons (t : FreeGroup X × X × X) (L : List (FreeGroup X × X × X)) :
    fcost (t :: L) = dist t.2.1 t.2.2 + fcost L := by simp [fcost]

theorem fcost_append (L M : List (FreeGroup X × X × X)) : fcost (L ++ M) = fcost L + fcost M := by simp [fcost]

theorem fcost_nonneg (L : List (FreeGroup X × X × X)) : 0 ≤ fcost L := by
  induction L with
  | nil => simp [fcost]
  | cons t L ih =>
    rw [fcost_cons]
    positivity

theorem fcost_conj (v : FreeGroup X) (L : List (FreeGroup X × X × X)) : fcost (L.map fun t => (v * t.1, t.2)) = fcost L := by
  simp [fcost, Function.comp_def]

theorem exists_inv (L : List (FreeGroup X × X × X)) : ∃ M, ftotal M = (ftotal L)⁻¹ ∧ fcost M = fcost L := by
  induction L with
  | nil => exact ⟨[], by simp [ftotal], rfl⟩
  | cons t L ih =>
    obtain ⟨M, h1, h2⟩ := ih
    refine ⟨M ++ [(t.1, t.2.2, t.2.1)], ?_, ?_⟩
    · rw [ftotal_append, ftotal_cons, ftotal_cons, h1, show ftotal ([] : List (FreeGroup X × X × X)) = 1 by simp [ftotal]]
      group
    · rw [fcost_append, h2, fcost_cons, fcost_cons, show fcost ([] : List (FreeGroup X × X × X)) = 0 by simp [fcost],
        dist_comm t.2.2]
      ring

/-- the costs of the representations of `g`, and the number `1` -/
def fcosts (g : FreeGroup X) : Set ℝ := {r | r = 1 ∨ ∃ L, ftotal L = g ∧ fcost L = r}

theorem fcosts_nonempty (g : FreeGroup X) : (fcosts g).Nonempty := ⟨1, Or.inl rfl⟩

theorem fcosts_nonneg {g : FreeGroup X} {r : ℝ} (hr : r ∈ fcosts g) : 0 ≤ r := by
  rcases hr with rfl | ⟨L, -, rfl⟩
  · exact zero_le_one
  · exact fcost_nonneg L

theorem sInf_fcosts_le {g : FreeGroup X} {r : ℝ} (hr : r ∈ fcosts g) : sInf (fcosts g) ≤ r :=
  csInf_le ⟨0, fun _ => fcosts_nonneg⟩ hr

variable (X) in
/-- the seminorm that is given by the representations; it is the Graev norm, cut off at `1` -/
noncomputable def repSeminorm : GroupSeminorm (FreeGroup X) where
  toFun g := sInf (fcosts g)
  map_one' := le_antisymm (sInf_fcosts_le (Or.inr ⟨[], by simp [ftotal], by simp [fcost]⟩))
    (le_csInf (fcosts_nonempty _) fun _ => fcosts_nonneg)
  mul_le' f g := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨r, hr, h1⟩ := exists_lt_of_csInf_lt (fcosts_nonempty f) (lt_add_of_pos_right (sInf (fcosts f)) (half_pos hε))
    obtain ⟨s, hs, h2⟩ := exists_lt_of_csInf_lt (fcosts_nonempty g) (lt_add_of_pos_right (sInf (fcosts g)) (half_pos hε))
    have h3 : sInf (fcosts (f * g)) ≤ r + s := by
      have hr0 := fcosts_nonneg hr
      have hs0 := fcosts_nonneg hs
      have h4 : sInf (fcosts (f * g)) ≤ 1 := sInf_fcosts_le (Or.inl rfl)
      rcases hr with rfl | ⟨L, rfl, rfl⟩
      · linarith
      · rcases hs with rfl | ⟨M, rfl, rfl⟩
        · linarith
        · exact sInf_fcosts_le (Or.inr ⟨L ++ M, ftotal_append L M, fcost_append L M⟩)
    linarith
  inv' := by
    have h : ∀ g : FreeGroup X, sInf (fcosts g⁻¹) ≤ sInf (fcosts g) := by
      intro g
      refine le_csInf (fcosts_nonempty g) ?_
      rintro r (rfl | ⟨L, rfl, rfl⟩)
      · exact sInf_fcosts_le (Or.inl rfl)
      · obtain ⟨M, h1, h2⟩ := exists_inv L
        exact sInf_fcosts_le (Or.inr ⟨M, h1, h2⟩)
    exact fun g => le_antisymm (h g) (by simpa using h g⁻¹)

theorem admissible_rep : Admissible (repSeminorm X) := by
  have h : ∀ a b : FreeGroup X, sInf (fcosts (a * b * a⁻¹)) ≤ sInf (fcosts b) := by
    intro a b
    refine le_csInf (fcosts_nonempty b) ?_
    rintro r (rfl | ⟨L, rfl, rfl⟩)
    · exact sInf_fcosts_le (Or.inl rfl)
    · exact sInf_fcosts_le (Or.inr ⟨_, ftotal_conj a L, fcost_conj a L⟩)
  refine ⟨fun a b => le_antisymm (h a b) ?_, fun x y => ?_, fun x => ?_⟩
  · have h1 := h a⁻¹ (a * b * a⁻¹)
    rwa [show a⁻¹ * (a * b * a⁻¹) * a⁻¹⁻¹ = b by group] at h1
  · exact sInf_fcosts_le (Or.inr ⟨[(1, x, y)], by simp [ftotal], by simp [fcost]⟩)
  · exact sInf_fcosts_le (Or.inl rfl)

/-- **(6.1)** An element with a small Graev norm is a product of conjugates of elements `x * y⁻¹` with a small sum of distances. -/
theorem exists_rep {g : FreeGroup X} {δ : ℝ} (hδ : δ ≤ 1) (hg : freeNorm g < δ) : ∃ L, ftotal L = g ∧ fcost L < δ := by
  have h1 : sInf (fcosts g) < δ := (le_freeNorm admissible_rep g).trans_lt hg
  obtain ⟨r, hr, h2⟩ := exists_lt_of_csInf_lt (fcosts_nonempty g) h1
  rcases hr with rfl | ⟨L, h3, rfl⟩
  · exact (hδ.not_gt h2).elim
  · exact ⟨L, h3, h2⟩

end Representation

end GraevZeroDim

end FreePositive

/-! ## Matched lists and the Graev norm -/

namespace GraevZeroDim

open FreeGroup

variable {Y : Type*} [MetricSpace Y]

theorem freeNorm_mul_le (g h : FreeGroup Y) : freeNorm (g * h) ≤ freeNorm g + freeNorm h :=
  map_mul_le_add (freeSeminorm Y) g h

theorem freeNorm_inv (g : FreeGroup Y) : freeNorm g⁻¹ = freeNorm g := map_inv_eq_map (freeSeminorm Y) g

theorem freeNorm_conj (a b : FreeGroup Y) : freeNorm (a * b * a⁻¹) = freeNorm b := admissible_freeSeminorm.conj a b

theorem freeNorm_one : freeNorm (1 : FreeGroup Y) = 0 := map_one_eq_zero (freeSeminorm Y)

theorem freeNorm_nonneg (g : FreeGroup Y) : 0 ≤ freeNorm g := apply_nonneg (freeSeminorm Y) g

theorem freeNorm_pair (a b : Y) (ε : Bool) : freeNorm (mk [(a, ε)] * mk [(b, !ε)]) ≤ dist a b := by
  cases ε with
  | true => exact admissible_freeSeminorm.le_dist a b
  | false =>
    have h1 : (mk [(a, false)] * mk [(b, !false)] : FreeGroup Y) = (of a)⁻¹ * (of b * (of a)⁻¹) * (of a)⁻¹⁻¹ := by
      rw [show (mk [(a, false)] : FreeGroup Y) = (of a)⁻¹ from rfl, show (mk [(b, !false)] : FreeGroup Y) = of b from rfl]
      group
    rw [h1, freeNorm_conj, dist_comm]
    exact admissible_freeSeminorm.le_dist b a

/-- The Graev norm of a matched list is at most the cost of the matching. -/
theorem Null.freeNorm_le {κ : Y → Y → ℝ} (hκ : ∀ x y, dist x y ≤ κ x y) {w : List (Y × Bool)} {c : ℝ} (h : Null κ w c) :
    freeNorm (mk w) ≤ c := by
  induction h with
  | nil => exact (freeNorm_one (Y := Y)).le
  | @wrap a b ε u v c d _ _ ih1 ih2 =>
    have h1 : (mk ((a, ε) :: (u ++ (b, !ε) :: v)) : FreeGroup Y) =
        (mk [(a, ε)] * mk u * (mk [(a, ε)])⁻¹) * (mk [(a, ε)] * mk [(b, !ε)]) * mk v := by
      have h2 : (mk ((a, ε) :: (u ++ (b, !ε) :: v)) : FreeGroup Y) = mk [(a, ε)] * mk u * mk [(b, !ε)] * mk v := by
        simp [mul_mk]
      rw [h2]
      group
    rw [h1]
    have h3 := freeNorm_mul_le ((mk [(a, ε)] * mk u * (mk [(a, ε)])⁻¹) * (mk [(a, ε)] * mk [(b, !ε)])) (mk v)
    have h4 := freeNorm_mul_le (mk [(a, ε)] * mk u * (mk [(a, ε)])⁻¹) (mk [(a, ε)] * mk [(b, !ε)])
    have h5 := freeNorm_conj (mk [(a, ε)]) (mk u)
    have h6 := freeNorm_pair a b ε
    linarith [hκ a b]

/-- A deletion moves the element of the group by at most its cost. -/
theorem Del.freeNorm_le {κ : Y → Y → ℝ} (hκ : ∀ x y, dist x y ≤ κ x y) {w s : List (Y × Bool)} {c : ℝ} (h : Del κ w s c) :
    freeNorm ((mk w)⁻¹ * mk s) ≤ c := by
  induction h with
  | @null u c h1 =>
    have h2 : ((mk u)⁻¹ * mk [] : FreeGroup Y) = (mk u)⁻¹ := by rw [← one_eq_mk, mul_one]
    rw [h2, freeNorm_inv]
    exact h1.freeNorm_le hκ
  | @keep u w s l c d h1 _ ih =>
    have h2 : ((mk (u ++ l :: w))⁻¹ * mk (l :: s) : FreeGroup Y) =
        ((mk [l] * mk w)⁻¹ * (mk u)⁻¹ * (mk [l] * mk w)⁻¹⁻¹) * ((mk w)⁻¹ * mk s) := by
      have h3 : (mk (u ++ l :: w) : FreeGroup Y) = mk u * mk [l] * mk w := by simp [mul_mk]
      have h4 : (mk (l :: s) : FreeGroup Y) = mk [l] * mk s := by simp [mul_mk]
      rw [h3, h4]
      group
    rw [h2]
    have h5 := freeNorm_mul_le ((mk [l] * mk w)⁻¹ * (mk u)⁻¹ * (mk [l] * mk w)⁻¹⁻¹) ((mk w)⁻¹ * mk s)
    have h6 := freeNorm_conj (mk [l] * mk w)⁻¹ (mk u)⁻¹
    have h7 := freeNorm_inv (mk u)
    linarith [h1.freeNorm_le hκ]

theorem Null.conj {κ : Y → Y → ℝ} (h0 : ∀ a, κ a a = 0) {m : List (Y × Bool)} {c : ℝ} (h : Null κ m c) (v : List (Y × Bool)) :
    Null κ (v ++ m ++ invRev v) c := by
  induction v with
  | nil => exact h.cast (by simp [invRev]) rfl
  | cons l v ih =>
    have h1 : Null κ ((l.1, l.2) :: ((v ++ m ++ invRev v) ++ (l.1, !l.2) :: [])) (c + 0 + κ l.1 l.1) := Null.wrap ih Null.nil
    exact h1.cast (by simp [invRev]) (by rw [h0]; ring)

theorem exists_null_word (L : List (FreeGroup Y × Y × Y)) :
    ∃ W : List (Y × Bool), mk W = ftotal L ∧ Null (fun x y : Y => dist x y) W (fcost L) := by
  classical
  induction L with
  | nil => exact ⟨[], by rw [← one_eq_mk]; simp [ftotal], by simpa [fcost] using Null.nil⟩
  | cons t L ih =>
    obtain ⟨W, h1, h2⟩ := ih
    have h3 : Null (fun x y : Y => dist x y) ((t.2.1, true) :: ([] ++ (t.2.2, !true) :: [])) (0 + 0 + dist t.2.1 t.2.2) :=
      Null.wrap Null.nil Null.nil
    have h4 := (h3.conj (fun a => dist_self a) t.1.toWord).append h2
    refine ⟨_, ?_, h4.cast rfl (by rw [fcost_cons]; ring)⟩
    rw [ftotal_cons, ← h1, ← mul_mk, ← mul_mk, ← mul_mk, ← inv_mk, mk_toWord]
    rfl

theorem Null.of_red {w r : List (Y × Bool)} (h : Red w r) {c : ℝ} (hw : Null (fun x y : Y => dist x y) w c) :
    ∃ c', c' ≤ c ∧ Null (fun x y : Y => dist x y) r c' := by
  induction h with
  | refl => exact ⟨c, le_rfl, hw⟩
  | tail _ h2 ih =>
    obtain ⟨c1, h3, h4⟩ := ih
    cases h2 with
    | not =>
      obtain ⟨c2, h5, h6⟩ := Null.cancel (κ := fun x y : Y => dist x y) (fun a b => dist_nonneg) (fun a => dist_self a) (fun a b => dist_comm a b)
        (fun a b c => dist_triangle a b c) _ _ _ _ _ _ le_rfl h4
      exact ⟨c2, h5.trans h3, h6⟩

theorem Null.of_red' {w r : List (Y × Bool)} (h : Red w r) {c : ℝ} (hr : Null (fun x y : Y => dist x y) r c) :
    Null (fun x y : Y => dist x y) w c := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hr
  | head h1 _ ih =>
    cases h1 with
    | not => exact Null.insert (κ := fun x y : Y => dist x y) (fun a => dist_self a) _ _ _ _ _ _ le_rfl ih

/-- **The matching fact.** If the Graev norm of the element of a list is less than `t ≤ 1`, then the list has a complete
non-crossing matching of cost less than `t`. -/
theorem exists_null {w : List (Y × Bool)} {t : ℝ} (ht : t ≤ 1) (h : freeNorm (mk w) < t) :
    ∃ c, c < t ∧ Null (fun x y : Y => dist x y) w c := by
  obtain ⟨L, h1, h2⟩ := exists_rep ht h
  obtain ⟨W, h3, h4⟩ := exists_null_word L
  obtain ⟨r, h5, h6⟩ := Red.exact.1 (h3.trans h1)
  obtain ⟨c', h7, h8⟩ := h4.of_red h5
  exact ⟨c', h7.trans_lt h2, h8.of_red' h6⟩

theorem Sparse.invRev {a : ℝ} {P : List (Y × Bool)} (h : Sparse (fun x y : Y => dist x y) a P) :
    Sparse (fun x y : Y => dist x y) a (invRev P) := by
  intro u x y ε v h1
  have h2 := congrArg FreeGroup.invRev h1
  rw [invRev_invRev] at h2
  have h3 : a ≤ dist y x :=
    h (FreeGroup.invRev v) y x ε (FreeGroup.invRev u) (by rw [h2]; simp [FreeGroup.invRev])
  rwa [dist_comm] at h3

theorem Del.append_keep {κ : Y → Y → ℝ} {m s v : List (Y × Bool)} {l : Y × Bool} {c d : ℝ} (h : Del κ m s c) (hv : Null κ v d) :
    Del κ (m ++ l :: v) (s ++ [l]) (c + d) := by
  induction h with
  | null h1 => exact (Del.keep h1 (Del.null hv)).cast rfl rfl rfl
  | @keep u w s l' c' d' h1 _ ih => exact (Del.keep (l := l') h1 ih).cast (by simp) (by simp) (by ring)

/-- **The small-distance lemma**, for lists. -/
theorem small_dist {a : ℝ} (P : List (Y × Bool)) : ∀ (W : List (Y × Bool)) (c : ℝ), Sparse (fun x y : Y => dist x y) a P →
    Null (fun x y : Y => dist x y) (invRev P ++ W) c → c < a →
      ∃ S c1 c2, Del (fun x y : Y => dist x y) W S c1 ∧ List.Forall₂ (fun s p => s.2 = p.2 ∧ dist s.1 p.1 ≤ c2) S P ∧
        0 ≤ c2 ∧ c1 + c2 ≤ c := by
  induction P using List.reverseRecOn with
  | nil =>
    intro W c _ h _
    exact ⟨[], c, 0, Del.null (h.cast (by simp [invRev]) rfl), List.Forall₂.nil, le_rfl, by simp⟩
  | append_singleton P₀ p ih =>
    intro W c hP h hc
    have hd : ∀ x y : Y, 0 ≤ (fun x y : Y => dist x y) x y := fun x y => dist_nonneg
    have h1 : invRev (P₀ ++ [p]) ++ W = (p.1, !p.2) :: (invRev P₀ ++ W) := by simp [invRev]
    obtain ⟨u₁, v₁, b, c1, c2, h2, h3, h4, h5⟩ := (h.cast h1 rfl).first
    simp only [Bool.not_not] at h2 h5
    have hc1 := h3.nonneg hd
    have hc2 := h4.nonneg hd
    have hP₀ : Sparse (fun x y : Y => dist x y) a P₀ := fun u x y ε v h6 => hP u x y ε (v ++ [p]) (by simp [h6])
    have key : ∀ m, u₁ = invRev P₀ ++ m → W = m ++ (b, p.2) :: v₁ →
        ∃ S c1 c2, Del (fun x y : Y => dist x y) W S c1 ∧
          List.Forall₂ (fun s p => s.2 = p.2 ∧ dist s.1 p.1 ≤ c2) S (P₀ ++ [p]) ∧ 0 ≤ c2 ∧ c1 + c2 ≤ c := by
      intro m h6 h7
      obtain ⟨S, d1, d2, h8, h9, h10, h11⟩ := ih m c1 hP₀ (h6 ▸ h3) (by linarith [dist_nonneg (x := p.1) (y := b)])
      refine ⟨S ++ [(b, p.2)], d1 + c2, d2 + dist b p.1, h7 ▸ h8.append_keep h4, ?_, by positivity, ?_⟩
      · refine List.rel_append (h9.imp fun s q hsq => ⟨hsq.1, hsq.2.trans (by linarith [dist_nonneg (x := b) (y := p.1)])⟩) ?_
        exact List.Forall₂.cons ⟨rfl, by simpa using h10⟩ List.Forall₂.nil
      · rw [h5, dist_comm p.1 b]
        linarith
    rcases List.append_eq_append_iff.1 h2 with ⟨m, h6, h7⟩ | ⟨m, h6, h7⟩
    · exact key m h6 h7
    · rcases m with _ | ⟨x, m'⟩
      · exact key [] (by simpa using h6.symm) (by simpa using h7.symm)
      · exfalso
        simp only [List.cons_append, List.cons.injEq] at h7
        have hs := hP.invRev
        have h8 : invRev (P₀ ++ [p]) = (p.1, !p.2) :: (u₁ ++ (b, p.2) :: m') := by
          simp [invRev] at h6 ⊢
          rw [h6, h7.1]
        by_cases hu : u₁ = []
        · subst hu
          have h9 := hs [] p.1 b (!p.2) m' (by rw [h8]; simp)
          simp only at h9
          linarith
        · obtain ⟨u0, x', y', ε', v0, h9, h10⟩ := h3.exists_adjacent hd hu
          have h11 := hs ((p.1, !p.2) :: u0) x' y' ε' (v0 ++ (b, p.2) :: m') (by rw [h8, h9]; simp)
          simp only at h10 h11
          linarith [dist_nonneg (x := p.1) (y := b)]

/-- **The small-distance lemma.** -/
theorem small_dist' {a t : ℝ} {P W : List (Y × Bool)} (hP : Sparse (fun x y : Y => dist x y) a P) (ht : t ≤ a) (ht1 : t ≤ 1)
    (h : freeNorm ((mk P)⁻¹ * mk W) < t) :
    ∃ S c1 c2, Del (fun x y : Y => dist x y) W S c1 ∧ List.Forall₂ (fun s p => s.2 = p.2 ∧ dist s.1 p.1 ≤ c2) S P ∧
      0 ≤ c2 ∧ c1 + c2 < t := by
  rw [inv_mk, mul_mk] at h
  obtain ⟨c, h1, h2⟩ := exists_null ht1 h
  obtain ⟨S, c1, c2, h3, h4, h5, h6⟩ := small_dist P W c hP h2 (h1.trans_le ht)
  exact ⟨S, c1, c2, h3, h4, h5, h6.trans_lt h1⟩

end GraevZeroDim

/-! ## The rounds -/

namespace GraevZeroDim

open FreeGroup

section Process

variable {A : Type*}

/-- One round with the budget `r`: `S` is obtained from `W` by a deletion of cost less than `r`, and no such deletion gives a
shorter list. -/
def Out (κ : A → A → ℝ) (r : ℝ) (W S : List (A × Bool)) : Prop :=
  (∃ c, c < r ∧ Del κ W S c) ∧ ∀ S' c', c' < r → Del κ W S' c' → S.length ≤ S'.length

/-- `Reach κ r j W`: starting with the list `W`, the rounds with the budgets `r j`, `r (j - 1)`, ..., `r 0`, in this order, can
end with the empty list. -/
def Reach (κ : A → A → ℝ) (r : ℕ → ℝ) : ℕ → List (A × Bool) → Prop
  | 0, W => Out κ (r 0) W []
  | j + 1, W => ∃ S, Out κ (r (j + 1)) W S ∧ Reach κ r j S

theorem exists_out (κ : A → A → ℝ) {r : ℝ} (hr : 0 < r) (W : List (A × Bool)) : ∃ S, Out κ r W S := by
  classical
  have h : ∃ n, ∃ S c, c < r ∧ Del κ W S c ∧ S.length = n := ⟨W.length, W, 0, hr, Del.refl W, rfl⟩
  obtain ⟨S, c, h1, h2, h3⟩ := Nat.find_spec h
  refine ⟨S, ⟨c, h1, h2⟩, fun S' c' h4 h5 => ?_⟩
  rw [h3]
  exact Nat.find_min' h ⟨S', c', h4, h5, rfl⟩

theorem out_of_sparse {κ : A → A → ℝ} (hκ : ∀ a b, 0 ≤ κ a b) {a r : ℝ} {W S : List (A × Bool)} (hW : Sparse κ a W) (hr : r ≤ a)
    (hr0 : 0 < r) : Out κ r W S ↔ S = W := by
  constructor
  · rintro ⟨⟨c, h1, h2⟩, -⟩
    exact h2.eq_of_sparse hκ hW (h1.trans_le hr)
  · rintro rfl
    refine ⟨⟨0, hr0, Del.refl S⟩, fun S' c' h1 h2 => ?_⟩
    rw [h2.eq_of_sparse hκ hW (h1.trans_le hr)]

theorem out_length {κ : A → A → ℝ} {r : ℝ} {W S : List (A × Bool)} (h : Out κ r W S) : S.length ≤ W.length := by
  obtain ⟨⟨c, -, h2⟩, -⟩ := h
  exact h2.length_le

end Process

section Budget

/-- the budgets -/
noncomputable def bud (C : ℝ) (k b j : ℕ) : ℝ := C / (3 * 2 ^ (k + b * j))

theorem bud_pos {C : ℝ} (hC : 0 < C) (k b j : ℕ) : 0 < bud C k b j := by
  unfold bud
  positivity

theorem bud_succ (C : ℝ) (k b j : ℕ) : bud C k b (j + 1) = bud C k b j / 2 ^ b := by
  unfold bud
  rw [show k + b * (j + 1) = (k + b * j) + b by ring, pow_add]
  field_simp

end Budget

variable {Y : Type*} [MetricSpace Y]

/-- `q` is a rounded form of the metric: it lies between the metric and `K` times the metric, its values are `0` and the numbers
`C / 2 ^ n`, and it is constant near every pair of different points. -/
structure Rounding (C K : ℝ) (q : Y → Y → ℝ) : Prop where
  C_pos : 0 < C
  K_ge : 1 ≤ K
  le : ∀ x y, dist x y ≤ q x y
  le' : ∀ x y, q x y ≤ K * dist x y
  val : ∀ x y, q x y = 0 ∨ ∃ n : ℕ, q x y = C / 2 ^ n
  loc : ∀ x y, x ≠ y → ∃ δ, 0 < δ ∧ ∀ x' y', dist x' x < δ → dist y' y < δ → q x' y' = q x y

theorem Rounding.nonneg {C K : ℝ} {q : Y → Y → ℝ} (hq : Rounding C K q) (x y : Y) : 0 ≤ q x y :=
  dist_nonneg.trans (hq.le x y)

theorem out_freeNorm {C K : ℝ} {q : Y → Y → ℝ} (hq : Rounding C K q) {r : ℝ} {W S : List (Y × Bool)} (h : Out q r W S) :
    freeNorm ((mk W)⁻¹ * mk S) < r := by
  obtain ⟨⟨c, h1, h2⟩, -⟩ := h
  exact (h2.freeNorm_le hq.le).trans_lt h1

end GraevZeroDim

/-! ## Stability of the rounds under small moves of the letters -/

namespace GraevZeroDim

section MapLemmas

variable {A B : Type*}

theorem out_map (q : A → A → ℝ) (f : B → A) (r : ℝ) (I : List (B × Bool)) (S' : List (A × Bool)) :
    Out q r (I.map (Prod.map f id)) S' ↔ ∃ J, S' = J.map (Prod.map f id) ∧ Out (fun i j => q (f i) (f j)) r I J := by
  constructor
  · rintro ⟨⟨c, h1, h2⟩, h3⟩
    obtain ⟨s, h4, h5⟩ := Del.of_map f h2 I rfl
    refine ⟨s, h4.symm, ⟨c, h1, h5⟩, fun J' c' h6 h7 => ?_⟩
    have h8 := h3 _ c' h6 (Del.map (κ := q) f h7)
    rw [← h4] at h8
    simpa using h8
  · rintro ⟨J, rfl, ⟨c, h1, h2⟩, h3⟩
    refine ⟨⟨c, h1, Del.map (κ := q) f h2⟩, fun S'' c' h6 h7 => ?_⟩
    obtain ⟨s, h4, h5⟩ := Del.of_map f h7 I rfl
    have h8 := h3 s c' h6 h5
    rw [← h4]
    simpa using h8

theorem reach_map (q : A → A → ℝ) (f : B → A) (r : ℕ → ℝ) (j : ℕ) : ∀ I : List (B × Bool),
    (Reach q r j (I.map (Prod.map f id)) ↔ Reach (fun i j => q (f i) (f j)) r j I) := by
  induction j with
  | zero =>
    intro I
    show Out q (r 0) (I.map (Prod.map f id)) [] ↔ Out (fun i j => q (f i) (f j)) (r 0) I []
    rw [out_map]
    constructor
    · rintro ⟨J, h1, h2⟩
      have h3 : J = [] := by simpa using h1.symm
      rwa [h3] at h2
    · intro h
      exact ⟨[], rfl, h⟩
  | succ j ih =>
    intro I
    show (∃ S, Out q (r (j + 1)) (I.map (Prod.map f id)) S ∧ Reach q r j S) ↔
      ∃ J, Out (fun i j => q (f i) (f j)) (r (j + 1)) I J ∧ Reach (fun i j => q (f i) (f j)) r j J
    constructor
    · rintro ⟨S, h1, h2⟩
      obtain ⟨J, rfl, h3⟩ := (out_map q f _ I S).1 h1
      exact ⟨J, h3, (ih J).1 h2⟩
    · rintro ⟨J, h1, h2⟩
      exact ⟨_, (out_map q f _ I _).2 ⟨J, rfl, h1⟩, (ih J).2 h2⟩

theorem out_congr {κ κ' : B → B → ℝ} {r : ℝ} {I : List (B × Bool)}
    (h : ∀ I', (∃ c, c < r ∧ Del κ I I' c) ↔ (∃ c, c < r ∧ Del κ' I I' c)) (J : List (B × Bool)) :
    Out κ r I J ↔ Out κ' r I J := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(h J).1 h1, fun S' c' h3 h4 => ?_⟩
    obtain ⟨c, h5, h6⟩ := (h S').2 ⟨c', h3, h4⟩
    exact h2 S' c h5 h6
  · rintro ⟨h1, h2⟩
    refine ⟨(h J).2 h1, fun S' c' h3 h4 => ?_⟩
    obtain ⟨c, h5, h6⟩ := (h S').1 ⟨c', h3, h4⟩
    exact h2 S' c h5 h6

theorem reach_congr {κs κp : B → B → ℝ} {r : ℕ → ℝ} {θ : ℝ} (m j₀ : ℕ) (hθ : 0 ≤ θ) (h1 : ∀ i j, κp i j ≤ κs i j)
    (h2 : ∀ i j, κs i j ≤ κp i j + θ)
    (h3 : ∀ j ≤ j₀, ∀ (I I' : List (B × Bool)) (c : ℝ), Del κp I I' c → c < r j → c + θ * m < r j) :
    ∀ j ≤ j₀, ∀ I : List (B × Bool), I.length ≤ m → (Reach κs r j I ↔ Reach κp r j I) := by
  have hdel : ∀ j ≤ j₀, ∀ I : List (B × Bool), I.length ≤ m → ∀ I',
      ((∃ c, c < r j ∧ Del κs I I' c) ↔ (∃ c, c < r j ∧ Del κp I I' c)) := by
    intro j hj I hI I'
    constructor
    · rintro ⟨c, h4, h5⟩
      obtain ⟨c', h6, h7⟩ := Del.mono (κ := κs) (κ' := κp) (K := 1) (θ := 0) (fun i j => by linarith [h1 i j]) le_rfl h5
      exact ⟨c', by linarith, h7⟩
    · rintro ⟨c, h4, h5⟩
      obtain ⟨c', h6, h7⟩ := Del.mono (κ := κp) (κ' := κs) (K := 1) (θ := θ) (fun i j => by linarith [h2 i j]) hθ h5
      have h8 : (I.length : ℝ) ≤ m := by exact_mod_cast hI
      have h9 : θ * (I.length : ℝ) ≤ θ * m := mul_le_mul_of_nonneg_left h8 hθ
      exact ⟨c', by linarith [h3 j hj I I' c h5 h4], h7⟩
  intro j
  induction j with
  | zero =>
    intro hj I hI
    exact out_congr (hdel 0 hj I hI) []
  | succ j ih =>
    intro hj I hI
    show (∃ S, Out κs (r (j + 1)) I S ∧ Reach κs r j S) ↔ ∃ S, Out κp (r (j + 1)) I S ∧ Reach κp r j S
    constructor
    · rintro ⟨S, h4, h5⟩
      have h6 := (out_congr (hdel (j + 1) hj I hI) S).1 h4
      exact ⟨S, h6, (ih (by omega) S ((out_length h6).trans hI)).1 h5⟩
    · rintro ⟨S, h4, h5⟩
      have h6 := (out_congr (hdel (j + 1) hj I hI) S).2 h4
      exact ⟨S, h6, (ih (by omega) S ((out_length h4).trans hI)).2 h5⟩

end MapLemmas

theorem lattice_gap {C : ℝ} (hC : 0 < C) (N e : ℕ) (z : ℤ) (h : C * z / 2 ^ N < C / (3 * 2 ^ e)) {M : ℕ} (hN : N ≤ M)
    (he : e ≤ M) : C * z / 2 ^ N + C / (3 * 2 ^ M) ≤ C / (3 * 2 ^ e) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le he
  have hpu : (2 : ℝ) ^ N * 2 ^ s = 2 ^ e * 2 ^ t := by rw [← pow_add, ← pow_add, ht]
  have hp : (0 : ℝ) < 2 ^ N := by positivity
  have hu : (0 : ℝ) < 2 ^ s := by positivity
  have hv : (0 : ℝ) < 2 ^ e := by positivity
  have hw : (0 : ℝ) < 2 ^ t := by positivity
  have h1 : C * z * (3 * 2 ^ e) < C * 2 ^ N := by
    have h3v : (0 : ℝ) < 3 * 2 ^ e := by positivity
    exact (div_lt_div_iff₀ hp h3v).1 h
  have h2 : (z : ℝ) * 3 * 2 ^ e < 2 ^ N := by
    have : C * ((z : ℝ) * 3 * 2 ^ e) < C * 2 ^ N := by linarith
    exact lt_of_mul_lt_mul_left this hC.le
  have hz : (z : ℝ) * 3 * 2 ^ s < 2 ^ t := by
    by_contra hcon
    have h3 : (2 : ℝ) ^ t ≤ (z : ℝ) * 3 * 2 ^ s := not_lt.1 hcon
    have h4 : (2 : ℝ) ^ e * 2 ^ t ≤ 2 ^ e * ((z : ℝ) * 3 * 2 ^ s) := mul_le_mul_of_nonneg_left h3 hv.le
    have h5 : ((z : ℝ) * 3 * 2 ^ e) * 2 ^ s < 2 ^ N * 2 ^ s := mul_lt_mul_of_pos_right h2 hu
    linarith
  have hz' : z * 3 * 2 ^ s < (2 : ℤ) ^ t := by exact_mod_cast hz
  have hz'' : (z : ℝ) * 3 * 2 ^ s + 1 ≤ 2 ^ t := by exact_mod_cast Int.add_one_le_iff.2 hz'
  have h3M : (0 : ℝ) < 3 * (2 ^ N * 2 ^ s) := by positivity
  have e1 : C * z / 2 ^ N + C / (3 * 2 ^ (N + s)) = C * ((z : ℝ) * 3 * 2 ^ s + 1) / (3 * (2 ^ N * 2 ^ s)) := by
    rw [pow_add, div_add_div _ _ hp.ne' h3M.ne', div_eq_div_iff (mul_pos hp h3M).ne' h3M.ne']
    ring
  have e2 : C / (3 * 2 ^ e) = C * 2 ^ t / (3 * (2 ^ N * 2 ^ s)) := by
    rw [hpu, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz'' hC.le) h3M.le

theorem exists_pos_le_finset {ι : Type*} (d : ι → ℝ) (hd : ∀ p, 0 < d p) (s : Finset ι) : ∃ δ, 0 < δ ∧ ∀ p ∈ s, δ ≤ d p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun p hp => by simp at hp⟩
  | insert a s _ ih =>
    obtain ⟨δ, h1, h2⟩ := ih
    refine ⟨min δ (d a), lt_min h1 (hd a), fun p hp => ?_⟩
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h2 p hp)

variable {Y : Type*} [MetricSpace Y]

theorem exists_consts {C K : ℝ} {q : Y → Y → ℝ} (hq : Rounding C K q) {m : ℕ} (φ : Fin m → Y) :
    ∃ δ, 0 < δ ∧ ∃ N : ℕ, (∀ i j, φ i ≠ φ j → ∀ x' y', dist x' (φ i) < δ → dist y' (φ j) < δ → q x' y' = q (φ i) (φ j)) ∧
      ∀ i j, ∃ z : ℤ, q (φ i) (φ j) = C * z / 2 ^ N := by
  have hA : ∀ p : Fin m × Fin m, ∃ d, 0 < d ∧ (φ p.1 ≠ φ p.2 →
      ∀ x' y', dist x' (φ p.1) < d → dist y' (φ p.2) < d → q x' y' = q (φ p.1) (φ p.2)) := by
    intro p
    by_cases h : φ p.1 = φ p.2
    · exact ⟨1, one_pos, fun h' => absurd h h'⟩
    · obtain ⟨d, h1, h2⟩ := hq.loc _ _ h
      exact ⟨d, h1, fun _ => h2⟩
  choose d hd0 hd using hA
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_le_finset d hd0 Finset.univ
  have hB : ∀ p : Fin m × Fin m, ∃ n : ℕ, q (φ p.1) (φ p.2) = 0 ∨ q (φ p.1) (φ p.2) = C / 2 ^ n := by
    intro p
    rcases hq.val (φ p.1) (φ p.2) with h | ⟨n, h⟩
    · exact ⟨0, Or.inl h⟩
    · exact ⟨n, Or.inr h⟩
  choose n hn using hB
  refine ⟨δ, hδ, Finset.univ.sup n, fun i j hij x' y' hx hy => ?_, fun i j => ?_⟩
  · have h1 := hδ' (i, j) (Finset.mem_univ _)
    exact hd (i, j) hij x' y' (hx.trans_le h1) (hy.trans_le h1)
  · rcases hn (i, j) with h | h
    · exact ⟨0, by simpa using h⟩
    · have h1 : n (i, j) ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ _)
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le h1
      refine ⟨2 ^ s, ?_⟩
      have h2 : q (φ i) (φ j) = C / 2 ^ n (i, j) := h
      rw [h2, hs, pow_add]
      push_cast
      rw [div_eq_div_iff (by positivity) (by positivity)]
      ring


theorem sparse_near {a η : ℝ} (hη : η ≤ a / 4) {S P : List (Y × Bool)}
    (h : List.Forall₂ (fun s p => s.2 = p.2 ∧ dist s.1 p.1 ≤ η) S P) (hP : Sparse (fun x y : Y => dist x y) a P) :
    Sparse (fun x y : Y => dist x y) (a / 2) S := by
  induction h with
  | nil =>
    intro u x y ε v h1
    simp at h1
  | @cons s p S' P' hsp ht ih =>
    intro u x y ε v h1
    cases u with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      cases ht with
      | @cons s2 p2 _ P'' hsp2 _ =>
        obtain ⟨pa, pe⟩ := p
        obtain ⟨pb, pe2⟩ := p2
        simp only at hsp hsp2
        obtain ⟨rfl, h3⟩ := hsp
        obtain ⟨rfl, h4⟩ := hsp2
        have h5 : a ≤ dist pa pb := hP [] pa pb ε P'' rfl
        show a / 2 ≤ dist x y
        linarith [dist_triangle pa x pb, dist_triangle x y pb, dist_comm pa x]
    | cons l u' =>
      simp only [List.cons_append, List.cons.injEq] at h1
      exact ih (fun u0 x0 y0 ε0 v0 h6 => hP (p :: u0) x0 y0 ε0 v0 (by simp [h6])) u' x y ε v h1.2

theorem reach_stable {C K : ℝ} {q : Y → Y → ℝ} (hq : Rounding C K q) {r : ℕ → ℝ} (hr0 : ∀ j, 0 < r j) {a' : ℝ}
    {W : List (Y × Bool)} (hW : Sparse q a' W) (j : ℕ) (hr : r (j + 1) ≤ a') : Reach q r (j + 1) W ↔ Reach q r j W := by
  show (∃ S, Out q (r (j + 1)) W S ∧ Reach q r j S) ↔ Reach q r j W
  constructor
  · rintro ⟨S, h1, h2⟩
    rw [(out_of_sparse hq.nonneg hW hr (hr0 _)).1 h1] at h2
    exact h2
  · intro h
    exact ⟨W, (out_of_sparse hq.nonneg hW hr (hr0 _)).2 rfl, h⟩

theorem exists_bud_le {C : ℝ} (hC : 0 < C) (k b : ℕ) (hb : 1 ≤ b) {a : ℝ} (ha : 0 < a) :
    ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → bud C k b j ≤ a / 2 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < a / (2 * C) := exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  refine ⟨n, fun j hj => ?_⟩
  rw [one_div_pow, lt_div_iff₀ (by positivity)] at hn
  have e : C / 2 ^ n = (1 / 2 ^ n * (2 * C)) / 2 := by ring
  have h1 : (2 : ℝ) ^ n ≤ 2 ^ j := pow_le_pow_right₀ one_le_two hj
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ (k + b * j) := pow_le_pow_right₀ one_le_two (by nlinarith)
  have h3 : (0 : ℝ) < 2 ^ n := by positivity
  have h4 : (2 : ℝ) ^ n ≤ 3 * 2 ^ (k + b * j) := by linarith
  have h5 : bud C k b j ≤ C / 2 ^ n := div_le_div_of_nonneg_left hC.le h3 h4
  linarith

omit [MetricSpace Y] in
theorem index_P (P : List (Y × Bool)) :
    (List.ofFn fun i : Fin P.length => (i, P[i.1].2)).map (Prod.map (fun i : Fin P.length => P[i.1].1) id) = P := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp

theorem index_S {η : ℝ} {S P : List (Y × Bool)} (h : List.Forall₂ (fun s p => s.2 = p.2 ∧ dist s.1 p.1 ≤ η) S P) :
    ∃ φs : Fin P.length → Y, (List.ofFn fun i : Fin P.length => (i, P[i.1].2)).map (Prod.map φs id) = S ∧
      ∀ i : Fin P.length, dist (φs i) P[i.1].1 ≤ η := by
  have hlen : S.length = P.length := h.length_eq
  refine ⟨fun i => (S[i.1]'(by rw [hlen]; exact i.2)).1, ?_, fun i => ?_⟩
  · apply List.ext_getElem (by simp [hlen])
    intro n h1 h2
    have h3 := h.get h2 (by rw [← hlen]; exact h2)
    simp only [List.get_eq_getElem] at h3
    simp only [List.getElem_map, List.getElem_ofFn, Prod.map_apply, id]
    exact Prod.ext rfl h3.1.symm
  · have h3 := h.get (by rw [hlen]; exact i.2) i.2
    simp only [List.get_eq_getElem] at h3
    exact h3.2

theorem kappa_bounds {C K : ℝ} {q : Y → Y → ℝ} (hq : Rounding C K q) {ι : Type*} (φp φs : ι → Y) {δ η : ℝ} (hη0 : 0 ≤ η)
    (hη : η < δ)
    (hloc : ∀ i j, φp i ≠ φp j → ∀ x' y', dist x' (φp i) < δ → dist y' (φp j) < δ → q x' y' = q (φp i) (φp j))
    (hφ : ∀ i, dist (φs i) (φp i) ≤ η) (i j : ι) :
    q (φp i) (φp j) ≤ q (φs i) (φs j) ∧ q (φs i) (φs j) ≤ q (φp i) (φp j) + 2 * K * η := by
  have hK : (0 : ℝ) ≤ K := zero_le_one.trans hq.K_ge
  have hθ : 0 ≤ 2 * K * η := by positivity
  by_cases hij : φp i = φp j
  · have h0 : q (φp i) (φp j) = 0 := by
      have h1 := hq.le' (φp i) (φp j)
      rw [hij, dist_self, mul_zero] at h1
      rw [hij]
      exact le_antisymm h1 (hq.nonneg _ _)
    have h2 : dist (φs i) (φs j) ≤ 2 * η := by
      have h3 := dist_triangle (φs i) (φp i) (φs j)
      have h4 : dist (φp i) (φs j) ≤ η := by
        rw [hij, dist_comm]
        exact hφ j
      linarith [hφ i]
    have h5 : K * dist (φs i) (φs j) ≤ K * (2 * η) := mul_le_mul_of_nonneg_left h2 hK
    rw [h0]
    exact ⟨hq.nonneg _ _, by linarith [hq.le' (φs i) (φs j)]⟩
  · have h1 := hloc i j hij (φs i) (φs j) ((hφ i).trans_lt hη) ((hφ j).trans_lt hη)
    rw [h1]
    exact ⟨le_rfl, by linarith⟩

theorem reach_early {C K : ℝ} {q : Y → Y → ℝ} (hq : Rounding C K q) (k b j₀ : ℕ) (P : List (Y × Bool)) :
    ∃ η, 0 < η ∧ ∀ S : List (Y × Bool), List.Forall₂ (fun s p => s.2 = p.2 ∧ dist s.1 p.1 ≤ η) S P →
      ∀ j ≤ j₀, (Reach q (bud C k b) j S ↔ Reach q (bud C k b) j P) := by
  have hC := hq.C_pos
  have hK : (0 : ℝ) < K := zero_lt_one.trans_le hq.K_ge
  obtain ⟨φp, hφp⟩ : ∃ φp : Fin P.length → Y, φp = fun i => P[i.1].1 := ⟨_, rfl⟩
  obtain ⟨I₀, hI⟩ : ∃ I₀ : List (Fin P.length × Bool), I₀ = List.ofFn fun i : Fin P.length => (i, P[i.1].2) := ⟨_, rfl⟩
  have hPm : I₀.map (Prod.map φp id) = P := by
    rw [hI, hφp]
    exact index_P P
  have hI₀ : I₀.length ≤ P.length := by
    rw [hI]
    simp
  obtain ⟨δ, hδ, N, hloc, hval⟩ := exists_consts hq φp
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = C / (3 * 2 ^ (max N (k + b * j₀))) := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by
    rw [hγ]
    positivity
  have hm : (0 : ℝ) < 2 * K * (P.length + 1) := by positivity
  refine ⟨min (δ / 2) (γ / (2 * K * (P.length + 1))), lt_min (by positivity) (by positivity), fun S hS j hj => ?_⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (δ / 2) (γ / (2 * K * (P.length + 1))) := ⟨_, rfl⟩
  rw [← hη] at hS
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min (by positivity) (by positivity)
  have hη1 : η < δ := by
    have : η ≤ δ / 2 := by
      rw [hη]
      exact min_le_left _ _
    linarith
  have hη2 : 2 * K * η * P.length < γ := by
    have h1 : η ≤ γ / (2 * K * (P.length + 1)) := by
      rw [hη]
      exact min_le_right _ _
    rw [le_div_iff₀ hm] at h1
    have h2 : 0 < 2 * K * η := by positivity
    have h3 : 2 * K * η * P.length = η * (2 * K * (P.length + 1)) - 2 * K * η := by ring
    linarith
  obtain ⟨φs, hSm, hφ⟩ := index_S hS
  rw [← hI] at hSm
  have hφ' : ∀ i, dist (φs i) (φp i) ≤ η := by
    intro i
    rw [hφp]
    exact hφ i
  have hb := kappa_bounds hq φp φs hη0.le hη1 hloc hφ'
  have e1 := reach_map q φs (bud C k b) j I₀
  have e2 := reach_map q φp (bud C k b) j I₀
  rw [hSm] at e1
  rw [hPm] at e2
  refine e1.trans (Iff.trans ?_ e2.symm)
  refine reach_congr (θ := 2 * K * η) P.length j₀ (by positivity) (fun i j => (hb i j).1) (fun i j => (hb i j).2) ?_ j hj I₀ hI₀
  intro j' hj' I I' c hdel hlt
  obtain ⟨z, hz⟩ : ∃ z : ℤ, c = C * z / 2 ^ N :=
    Del.cost_mem (P := fun c => ∃ z : ℤ, c = C * z / 2 ^ N) ⟨0, by simp⟩
      (by rintro x y ⟨z1, rfl⟩ ⟨z2, rfl⟩; exact ⟨z1 + z2, by push_cast; ring⟩) (fun i j => hval i j) hdel
  have hlt' : C * z / 2 ^ N < C / (3 * 2 ^ (k + b * j')) := by
    rw [← hz]
    exact hlt
  have hle : k + b * j' ≤ max N (k + b * j₀) := (Nat.add_le_add_left (Nat.mul_le_mul_left b hj') k).trans (le_max_right _ _)
  have h4 := lattice_gap hC N (k + b * j') z hlt' (le_max_left N (k + b * j₀)) hle
  rw [← hz, ← hγ] at h4
  have h5 : bud C k b j' = C / (3 * 2 ^ (k + b * j')) := rfl
  linarith

theorem reach_aligned {Y : Type*} [MetricSpace Y] {C K : ℝ} {q : Y → Y → ℝ} (hq : Rounding C K q) (k b : ℕ) (hb : 1 ≤ b) {a : ℝ}
    (ha : 0 < a) (P : List (Y × Bool)) (hP : Sparse (fun x y : Y => dist x y) a P) :
    ∃ η, 0 < η ∧ ∀ S : List (Y × Bool), List.Forall₂ (fun s p => s.2 = p.2 ∧ dist s.1 p.1 ≤ η) S P →
      ∀ j, (Reach q (bud C k b) j S ↔ Reach q (bud C k b) j P) := by
  obtain ⟨j₀, hj₀⟩ := exists_bud_le hq.C_pos k b hb ha
  obtain ⟨η₁, hη₁, hearly⟩ := reach_early hq k b j₀ P
  refine ⟨min η₁ (a / 4), lt_min hη₁ (by positivity), fun S hS j => ?_⟩
  have hS1 : List.Forall₂ (fun s p => s.2 = p.2 ∧ dist s.1 p.1 ≤ η₁) S P :=
    hS.imp fun s p h => ⟨h.1, h.2.trans (min_le_left _ _)⟩
  have hSs : Sparse q (a / 2) S := fun u x y ε v h =>
    (sparse_near (min_le_right η₁ (a / 4)) hS hP u x y ε v h).trans (hq.le x y)
  have hPs : Sparse q a P := fun u x y ε v h => (hP u x y ε v h).trans (hq.le x y)
  have hr0 : ∀ j, 0 < bud C k b j := bud_pos hq.C_pos k b
  have hlate : ∀ n, (Reach q (bud C k b) (j₀ + n) S ↔ Reach q (bud C k b) (j₀ + n) P) := by
    intro n
    induction n with
    | zero => exact hearly S hS1 j₀ le_rfl
    | succ n ih =>
      have h1 : bud C k b (j₀ + n + 1) ≤ a / 2 := hj₀ _ (by omega)
      have h2 := reach_stable hq hr0 hSs (j₀ + n) h1
      have h3 := reach_stable hq hr0 hPs (j₀ + n) (by linarith)
      exact h2.trans (ih.trans h3.symm)
  by_cases hj : j ≤ j₀
  · exact hearly S hS1 j hj
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_le.1 hj).le
    exact hlate n

end GraevZeroDim

/-! ## The clopen neighbourhoods of the neutral element -/

namespace GraevZeroDim

open FreeGroup Topology Filter Set

variable {Y : Type*} [MetricSpace Y]

theorem Del.eq_of_length {A : Type*} {κ : A → A → ℝ} {w s : List (A × Bool)} {c : ℝ} (h : Del κ w s c)
    (hl : w.length ≤ s.length) : s = w := by
  induction h with
  | null _ =>
    simp only [List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hl
    exact hl.symm
  | @keep u w s l c d _ h2 ih =>
    have h3 := h2.length_le
    simp only [List.length_append, List.length_cons] at hl
    have hu : u = [] := List.length_eq_zero_iff.1 (by omega)
    subst hu
    rw [ih (by omega)]
    rfl

section

variable {C K : ℝ} {q : Y → Y → ℝ} {k b : ℕ}

theorem bud_succ_le (hC : 0 < C) (hK : 1 ≤ K) (hb : 4 * K ≤ 2 ^ b) (j : ℕ) : bud C k b (j + 1) ≤ bud C k b j / (4 * K) := by
  rw [bud_succ]
  exact div_le_div_of_nonneg_left (bud_pos hC k b j).le (by positivity) hb

theorem two_mul_bud_succ_le (hC : 0 < C) (hK : 1 ≤ K) (hb : 4 * K ≤ 2 ^ b) (j : ℕ) : 2 * bud C k b (j + 1) ≤ bud C k b j := by
  have h1 := bud_succ_le (k := k) hC hK hb j
  have h2 := bud_pos hC k b j
  have h3 : bud C k b j / (4 * K) ≤ bud C k b j / 4 := div_le_div_of_nonneg_left h2.le (by norm_num) (by linarith)
  linarith

theorem one_le_of_pow (hK : 1 ≤ K) (hb : 4 * K ≤ 2 ^ b) : 1 ≤ b := by
  rcases Nat.eq_zero_or_pos b with h | h
  · subst h
    norm_num at hb
    linarith
  · exact h

theorem exists_bud_succ_le (hC : 0 < C) (hK : 1 ≤ K) (hb : 4 * K ≤ 2 ^ b) {x : ℝ} (hx : 0 < x) : ∃ J, bud C k b (J + 1) ≤ x := by
  have h1 : ∀ j, bud C k b j ≤ bud C k b 0 / 2 ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h2 := two_mul_bud_succ_le (k := k) hC hK hb j
      rw [pow_succ, ← div_div]
      linarith
  obtain ⟨J, hJ⟩ := exists_nat_gt (bud C k b 0 / x)
  refine ⟨J, (h1 (J + 1)).trans ?_⟩
  have h3 : (J : ℝ) < 2 ^ (J + 1) := by
    have : J < 2 ^ (J + 1) := (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self J))
    exact_mod_cast this
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hx] at hJ
  nlinarith [bud_pos hC k b 0]

theorem reach_norm (hq : Rounding C K q) (hb : 4 * K ≤ 2 ^ b) : ∀ (j : ℕ) (W : List (Y × Bool)),
    Reach q (bud C k b) j W → freeNorm (mk W) < 2 * bud C k b 0 - bud C k b j := by
  intro j
  induction j with
  | zero =>
    intro W h
    have h1 := out_freeNorm hq h
    rw [← one_eq_mk, mul_one, freeNorm_inv] at h1
    linarith
  | succ j ih =>
    rintro W ⟨S, h1, h2⟩
    have h3 := out_freeNorm hq h1
    have h4 := ih S h2
    have h5 : (mk W : FreeGroup Y)⁻¹ = ((mk W)⁻¹ * mk S) * (mk S)⁻¹ := by group
    have h6 := freeNorm_mul_le ((mk W : FreeGroup Y)⁻¹ * mk S) (mk S)⁻¹
    rw [← h5, freeNorm_inv, freeNorm_inv] at h6
    linarith [two_mul_bud_succ_le (k := k) hq.C_pos hq.K_ge hb j]

theorem reach_nil {A : Type*} (κ : A → A → ℝ) {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) : ∀ j, Reach κ r j [] := by
  have h : ∀ j, Out κ (r j) [] [] := fun j =>
    ⟨⟨0, hr j, Del.refl []⟩, fun S' c' _ h2 => by simp⟩
  intro j
  induction j with
  | zero => exact h 0
  | succ j ih => exact ⟨[], h (j + 1), ih⟩

/-- Near a list `P` the result of the rounds is constant. -/
theorem local_const (hq : Rounding C K q) (hb : 4 * K ≤ 2 ^ b) (P : List (Y × Bool)) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hP : Sparse (fun x y : Y => dist x y) a P) :
    ∃ (J : ℕ) (D : Prop) (δ : ℝ), 0 < δ ∧ ∀ W : List (Y × Bool), freeNorm ((mk P)⁻¹ * mk W) < δ →
      ∀ j, J ≤ j → (Reach q (bud C k b) j W ↔ D) := by
  have hC := hq.C_pos
  have hK := hq.K_ge
  obtain ⟨η, hη, hal⟩ := reach_aligned hq k b (one_le_of_pow hK hb) ha P hP
  obtain ⟨J, hJ⟩ := exists_bud_succ_le (k := k) hC hK hb (x := min η a / 2) (by positivity)
  set ρ := bud C k b (J + 1) with hρ
  have hρ0 : 0 < ρ := bud_pos hC k b (J + 1)
  have hρη : 2 * ρ ≤ η := by linarith [min_le_left η a]
  have hρa : 2 * ρ ≤ a := by linarith [min_le_right η a]
  have hρK : ρ / K ≤ ρ := div_le_self hρ0.le hK
  have htri : ∀ W S : List (Y × Bool), freeNorm ((mk P)⁻¹ * mk S) ≤
      freeNorm ((mk P)⁻¹ * mk W) + freeNorm ((mk W)⁻¹ * mk S) := by
    intro W S
    have h1 : ((mk P : FreeGroup Y)⁻¹ * mk S) = ((mk P)⁻¹ * mk W) * ((mk W)⁻¹ * mk S) := by group
    rw [h1]
    exact freeNorm_mul_le _ _
  -- the round with the budget `ρ`
  have hA : ∀ W : List (Y × Bool), freeNorm ((mk P)⁻¹ * mk W) < ρ / K →
      (Reach q (bud C k b) (J + 1) W ↔ Reach q (bud C k b) J P) := by
    intro W hW
    have key : ∀ S, Out q ρ W S → (Reach q (bud C k b) J S ↔ Reach q (bud C k b) J P) := by
      intro S hS
      obtain ⟨S₁, c1, c2, h1, h2, h3, h4⟩ := small_dist' hP (by linarith) (by linarith) hW
      obtain ⟨c', h5, h6⟩ := h1.mono (κ' := q) (K := K) (θ := 0) (fun x y => by simpa using hq.le' x y) le_rfl
      have h7 : c' < ρ := by
        have : K * c1 < ρ := by
          have h8 : c1 < ρ / K := by linarith
          rw [lt_div_iff₀ (by linarith)] at h8
          linarith
        linarith
      have h8 : S.length ≤ P.length := (hS.2 S₁ c' h7 h6).trans h2.length_eq.le
      have h9 : freeNorm ((mk P)⁻¹ * mk S) < 2 * ρ := by
        have := htri W S
        have := out_freeNorm hq hS
        linarith
      obtain ⟨S₂, d1, d2, h10, h11, h12, h13⟩ := small_dist' hP hρa (by linarith) h9
      have h14 : S₂ = S := h10.eq_of_length (by rw [h11.length_eq]; exact h8)
      rw [h14] at h11
      have hd1 := h10.nonneg (fun _ _ => dist_nonneg)
      exact hal S (h11.imp fun s p hsp => ⟨hsp.1, hsp.2.trans (by linarith)⟩) J
    constructor
    · rintro ⟨S, h1, h2⟩
      exact (key S h1).1 h2
    · intro h
      obtain ⟨S, hS⟩ := exists_out q hρ0 W
      exact ⟨S, hS, (key S hS).2 h⟩
  -- the rounds before it
  have hB : ∀ (n : ℕ) (W : List (Y × Bool)),
      freeNorm ((mk P)⁻¹ * mk W) < ρ / K - 2 * bud C k b (J + 2) + 2 * bud C k b (J + 2 + n) →
        (Reach q (bud C k b) (J + 1 + n) W ↔ Reach q (bud C k b) J P) := by
    intro n
    induction n with
    | zero =>
      intro W hW
      exact hA W (by simpa using hW)
    | succ n ih =>
      intro W hW
      have h0 := bud_pos hC k b (J + 2 + n)
      have key : ∀ S, Out q (bud C k b (J + 1 + n + 1)) W S →
          (Reach q (bud C k b) (J + 1 + n) S ↔ Reach q (bud C k b) J P) := by
        intro S hS
        refine ih S ?_
        have h1 := htri W S
        have h2 := out_freeNorm hq hS
        have h3 := two_mul_bud_succ_le (k := k) hC hK hb (J + 2 + n)
        rw [show J + 1 + n + 1 = J + 2 + n by ring] at h2
        rw [show J + 2 + (n + 1) = J + 2 + n + 1 by ring] at hW
        linarith
      constructor
      · rintro ⟨S, h1, h2⟩
        exact (key S h1).1 h2
      · intro h
        obtain ⟨S, hS⟩ := exists_out q (bud_pos hC k b (J + 1 + n + 1)) W
        exact ⟨S, hS, (key S hS).2 h⟩
  refine ⟨J + 1, Reach q (bud C k b) J P, ρ / (2 * K), by positivity, fun W hW j hj => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  refine hB n W (hW.trans_le ?_)
  have h1 := bud_succ_le (k := k) hC hK hb (J + 1)
  have h2 := bud_pos hC k b (J + 2 + n)
  have h3 : ρ / (4 * K) = ρ / (2 * K) / 2 := by rw [div_div]; ring_nf
  have h4 : ρ / K = 2 * (ρ / (2 * K)) := by field_simp
  rw [← hρ, h3] at h1
  linarith

end

theorem exists_sparse : ∀ P : List (Y × Bool), (∀ u x ε v, P ≠ u ++ (x, ε) :: (x, !ε) :: v) →
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ Sparse (fun x y : Y => dist x y) a P := by
  intro P
  induction P with
  | nil => exact fun _ => ⟨1, one_pos, le_rfl, fun u x y ε v h => by simp at h⟩
  | cons l P ih =>
    intro hP
    obtain ⟨a', h1, h2, h3⟩ := ih fun u x ε v h => hP (l :: u) x ε v (by simp [h])
    cases P with
    | nil => exact ⟨1, one_pos, le_rfl, fun u x y ε v h => by
        have := congrArg List.length h
        simp at this
        omega⟩
    | cons l' P' =>
      by_cases hε : l'.2 = !l.2
      · have hne : l.1 ≠ l'.1 := by
          intro h
          refine hP [] l.1 l.2 P' ?_
          have e2 : l' = (l.1, !l.2) := Prod.ext h.symm hε
          rw [e2]
          rfl
        refine ⟨min a' (dist l.1 l'.1), lt_min h1 (dist_pos.2 hne), (min_le_left _ _).trans h2, ?_⟩
        intro u x y ε v h
        cases u with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          exact min_le_right _ _
        | cons l₀ u' =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact (min_le_left _ _).trans (h3 u' x y ε v h.2)
      · refine ⟨a', h1, h2, ?_⟩
        intro u x y ε v h
        cases u with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          exact absurd rfl hε
        | cons l₀ u' =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact h3 u' x y ε v h.2

theorem mem_nhds_free {g : FreeGroup Y} {s : Set (FreeGroup Y)} :
    s ∈ @nhds _ (freeTopology Y) g ↔ ∃ δ, 0 < δ ∧ ∀ h, freeNorm (g⁻¹ * h) < δ → h ∈ s := by
  let := freeTopology Y
  have := isTopologicalGroup_free (Y := Y)
  rw [← map_mul_left_nhds_one g, Filter.mem_map, (nhds_one_free (Y := Y)).mem_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun h' hh => by simpa using h (show g⁻¹ * h' ∈ {k | freeNorm k < δ} from hh)⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun k hk => h (g * k) (by simpa using hk)⟩

/-- **The main step.** For a rounded metric the neutral element of the free group has arbitrarily small clopen neighbourhoods. -/
theorem exists_clopen {C K : ℝ} {q : Y → Y → ℝ} (hq : Rounding C K q) {ε : ℝ} (hε : 0 < ε) :
    ∃ O : Set (FreeGroup Y), @IsClopen _ (freeTopology Y) O ∧ 1 ∈ O ∧ O ⊆ {g | freeNorm g < ε} := by
  classical
  have hC := hq.C_pos
  have hK := hq.K_ge
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (4 * K) (one_lt_two (α := ℝ))
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * C / (3 * ε)) (one_lt_two (α := ℝ))
  have hb' : 4 * K ≤ 2 ^ b := hb.le
  have h0 : 2 * bud C k b 0 < ε := by
    unfold bud
    rw [mul_zero, add_zero]
    rw [div_lt_iff₀ (by positivity)] at hk
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have hr : ∀ j, 0 < bud C k b j := bud_pos hC k b
  let O : Set (FreeGroup Y) := {g | ∃ J, ∀ j, J ≤ j → Reach q (bud C k b) j g.toWord}
  have hloc : ∀ f : FreeGroup Y, ∃ δ, 0 < δ ∧ ∀ h, freeNorm (f⁻¹ * h) < δ → (h ∈ O ↔ f ∈ O) := by
    intro f
    obtain ⟨a, ha, ha1, hP⟩ := exists_sparse f.toWord (fun u x ε v h => by
      have h1 := reduce_toWord f
      rw [h] at h1
      exact reduce.not h1)
    obtain ⟨J, D, δ, hδ, hD⟩ := local_const (k := k) hq hb' f.toWord ha ha1 hP
    have hmem : ∀ h : FreeGroup Y, freeNorm (f⁻¹ * h) < δ → (h ∈ O ↔ D) := by
      intro h hh
      have h1 := hD h.toWord (by rw [mk_toWord, mk_toWord]; exact hh)
      constructor
      · rintro ⟨J', hJ'⟩
        exact (h1 (max J J') (le_max_left _ _)).1 (hJ' _ (le_max_right _ _))
      · intro hd
        exact ⟨J, fun j hj => (h1 j hj).2 hd⟩
    refine ⟨δ, hδ, fun h hh => (hmem h hh).trans (hmem f ?_).symm⟩
    rw [inv_mul_cancel, freeNorm_one]
    exact hδ
  refine ⟨O, ⟨@IsClosed.mk _ (freeTopology Y) _ ?_, ?_⟩, ?_, ?_⟩
  · refine (@isOpen_iff_mem_nhds _ (freeTopology Y) _).2 fun f hf => ?_
    obtain ⟨δ, hδ, h⟩ := hloc f
    exact mem_nhds_free.2 ⟨δ, hδ, fun h' hh hO => hf ((h h' hh).1 hO)⟩
  · refine (@isOpen_iff_mem_nhds _ (freeTopology Y) _).2 fun f hf => ?_
    obtain ⟨δ, hδ, h⟩ := hloc f
    exact mem_nhds_free.2 ⟨δ, hδ, fun h' hh => (h h' hh).2 hf⟩
  · refine ⟨0, fun j _ => ?_⟩
    rw [toWord_one]
    exact reach_nil q hr j
  · rintro g ⟨J, hJ⟩
    have h1 := reach_norm (k := k) hq hb' J g.toWord (hJ J le_rfl)
    rw [mk_toWord] at h1
    have := hr J
    show freeNorm g < ε
    linarith

/-- For a rounded metric the free group with the topology of the Graev norm has a base of clopen sets. -/
theorem zeroDimensional_of_rounding {C K : ℝ} {q : Y → Y → ℝ} (hq : Rounding C K q) :
    @ZeroDimensionalSpace (FreeGroup Y) (freeTopology Y) := by
  let := freeTopology Y
  have := isTopologicalGroup_free (Y := Y)
  refine ZeroDimensionalSpace.of_isTopologicalBasis (u := {s | IsClopen s}) (fun s hs => hs) ?_
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun s hs => hs.2) fun g U hg hU => ?_
  obtain ⟨δ, hδ, h⟩ := mem_nhds_free.1 (hU.mem_nhds hg)
  obtain ⟨O, hO, h1, h2⟩ := exists_clopen hq hδ
  refine ⟨(fun h => g⁻¹ * h) ⁻¹' O, hO.preimage (continuous_const.mul continuous_id), ?_, fun h' hh => h h' (h2 hh)⟩
  show g⁻¹ * g ∈ O
  rw [inv_mul_cancel]
  exact h1

end GraevZeroDim

/-! ## The criterion -/

namespace GraevZeroDim

open FreeGroup Topology Filter Set

variable {Y : Type*} [MetricSpace Y]

/-- The condition on the metric: there is a number `C` such that for every `s > 0` the set of the pairs with distance at most
`s` and the set of the pairs with distance at least `C * s` are separated by a clopen subset of `Y × Y`. -/
def Separated (Y : Type*) [MetricSpace Y] : Prop :=
  ∃ C : ℝ, ∀ s : ℝ, 0 < s → ∃ U : Set (Y × Y), IsClopen U ∧ {p : Y × Y | dist p.1 p.2 ≤ s} ⊆ U ∧
    U ⊆ {p : Y × Y | dist p.1 p.2 < C * s}

/-- A metric with the condition has a rounded form. -/
theorem exists_rounding (hY : ∀ x y : Y, dist x y ≤ 1) (h : Separated Y) : ∃ (C K : ℝ) (q : Y → Y → ℝ), Rounding C K q := by
  classical
  obtain ⟨C₀, hC₀⟩ := h
  have hpow : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => by positivity
  choose U hU1 hU2 hU3 using fun n : ℕ => hC₀ ((1 / 2) ^ n) (hpow n)
  set C := max C₀ 2 with hCdef
  have hC2 : (2 : ℝ) ≤ C := le_max_right _ _
  let V : ℕ → Set (Y × Y) := fun n => {p | ∀ i, 1 ≤ i → i ≤ n → p ∈ U i ∧ p.swap ∈ U i}
  have hVcl : ∀ n, IsClopen (V n) := by
    intro n
    have h1 : V n = ⋂ i ∈ Finset.Icc 1 n, (U i ∩ Prod.swap ⁻¹' U i) := by
      ext p
      simp only [V, mem_iInter, Finset.mem_Icc, mem_inter_iff, mem_preimage, and_imp]
      rfl
    rw [h1]
    exact isClopen_biInter_finset fun i _ => (hU1 i).inter ((hU1 i).preimage continuous_swap)
  have hanti : ∀ {m n}, m ≤ n → V n ⊆ V m := fun hmn p hp i h1 h2 => hp i h1 (h2.trans hmn)
  have hin : ∀ (n : ℕ) (p : Y × Y), dist p.1 p.2 ≤ (1 / 2) ^ n → p ∈ V n := by
    intro n p hp i _ hi
    have h1 : ((1 : ℝ) / 2) ^ n ≤ (1 / 2) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
    exact ⟨hU2 i (hp.trans h1), hU2 i (by simpa [dist_comm] using hp.trans h1)⟩
  have hout : ∀ (n : ℕ) (p : Y × Y), p ∈ V n → dist p.1 p.2 ≤ C * (1 / 2) ^ n := by
    intro n p hp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using (hY p.1 p.2).trans (by linarith)
    · have h1 : dist p.1 p.2 < C₀ * (1 / 2) ^ n := hU3 n (hp n hn le_rfl).1
      have h2 : C₀ * (1 / 2) ^ n ≤ C * (1 / 2) ^ n := mul_le_mul_of_nonneg_right (le_max_left _ _) (hpow n).le
      linarith
  have hsep : ∀ x y : Y, x ≠ y → ∃ n, (x, y) ∉ V (n + 1) := by
    intro x y hxy
    by_contra hcon
    push Not at hcon
    have h1 : 0 < dist x y / C := div_pos (dist_pos.2 hxy) (by linarith)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h1 (show (1 / 2 : ℝ) < 1 by norm_num)
    have h2 := hout (n + 1) (x, y) (hcon n)
    have h3 : ((1 : ℝ) / 2) ^ (n + 1) ≤ (1 / 2) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    rw [lt_div_iff₀ (by linarith)] at hn
    nlinarith
  let q : Y → Y → ℝ := fun x y => if h : ∃ n, (x, y) ∉ V (n + 1) then C / 2 ^ Nat.find h else 0
  have hmem : ∀ (x y : Y) (h : ∃ n, (x, y) ∉ V (n + 1)), (x, y) ∈ V (Nat.find h) := by
    intro x y h
    rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
    · rw [h0]
      intro i h1 h2
      omega
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      have h1 := Nat.find_min h (m := n) (by omega)
      rw [hn]
      exact not_not.1 h1
  have hdiv : ∀ n : ℕ, C / 2 ^ n = C * (1 / 2) ^ n := fun n => by rw [one_div, inv_pow, div_eq_mul_inv]
  refine ⟨C, 2 * C, q, by linarith, by linarith, fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y hxy => ?_⟩
  · by_cases h : ∃ n, (x, y) ∉ V (n + 1)
    · have e : q x y = C / 2 ^ Nat.find h := dite_eq_left h
      rw [e, hdiv]
      exact hout _ (x, y) (hmem x y h)
    · have h1 : x = y := by
        by_contra hxy
        exact h (hsep x y hxy)
      have e : q x y = 0 := dite_eq_right h
      rw [e, h1, dist_self]
  · by_cases h : ∃ n, (x, y) ∉ V (n + 1)
    · have e : q x y = C / 2 ^ Nat.find h := dite_eq_left h
      rw [e]
      have h1 : (1 / 2 : ℝ) ^ (Nat.find h + 1) < dist x y := by
        by_contra hcon
        exact Nat.find_spec h (hin _ (x, y) (not_lt.1 hcon))
      rw [hdiv]
      rw [pow_succ] at h1
      nlinarith [hpow (Nat.find h)]
    · have e : q x y = 0 := dite_eq_right h
      rw [e]
      have := dist_nonneg (x := x) (y := y)
      nlinarith
  · by_cases h : ∃ n, (x, y) ∉ V (n + 1)
    · exact Or.inr ⟨Nat.find h, dite_eq_left h⟩
    · exact Or.inl (dite_eq_right h)
  · have h := hsep x y hxy
    have hG : IsOpen (V (Nat.find h) \ V (Nat.find h + 1)) := (hVcl _).2.sdiff (hVcl _).1
    obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 hG (x, y) ⟨hmem x y h, Nat.find_spec h⟩
    refine ⟨δ, hδ, fun x' y' hx' hy' => ?_⟩
    have h2 : (x', y') ∈ V (Nat.find h) \ V (Nat.find h + 1) := h1 (by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hx' hy')
    have h' : ∃ n, (x', y') ∉ V (n + 1) := ⟨_, h2.2⟩
    have h3 : Nat.find h' = Nat.find h := by
      rw [Nat.find_eq_iff]
      exact ⟨h2.2, fun n hn hcon => hcon (hanti (by omega) h2.1)⟩
    have e1 : q x y = C / 2 ^ Nat.find h := dite_eq_left h
    have e2 : q x' y' = C / 2 ^ Nat.find h' := dite_eq_left h'
    rw [e1, e2, h3]

theorem continuous_of : @Continuous Y (FreeGroup Y) _ (freeTopology Y) FreeGroup.of := by
  let := freeTopology Y
  refine continuous_iff_continuousAt.2 fun x => ?_
  intro s hs
  obtain ⟨δ, hδ, h⟩ := mem_nhds_free.1 hs
  refine Filter.mem_map.2 (Filter.mem_of_superset (Metric.ball_mem_nhds x hδ) fun x' hx' => h _ ?_)
  have h1 := freeNorm_pair x x' false
  rw [Metric.mem_ball, dist_comm] at hx'
  exact h1.trans_lt hx'

/-- The condition is necessary. -/
theorem separated_of_zeroDimensional (hY : ∀ x y : Y, dist x y ≤ 1) (h : @ZeroDimensionalSpace (FreeGroup Y) (freeTopology Y)) :
    Separated Y := by
  let := freeTopology Y
  have := isTopologicalGroup_free (Y := Y)
  have h1 : {g : FreeGroup Y | freeNorm g < 1} ∈ 𝓝 (1 : FreeGroup Y) := (nhds_one_free (Y := Y)).mem_of_mem one_pos
  obtain ⟨O, ⟨hOc, hO1⟩, hO⟩ := (nhds_basis_isClopen (1 : FreeGroup Y)).mem_iff.1 h1
  obtain ⟨δ₀, hδ₀, h2⟩ := (nhds_one_free (Y := Y)).mem_iff.1 (hOc.2.mem_nhds hO1)
  set δ := min δ₀ 1 with hδdef
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have h3 : ∀ g : FreeGroup Y, freeNorm g < δ → g ∈ O := fun g hg => h2 (lt_of_lt_of_le hg (min_le_left _ _))
  refine ⟨4 / δ, fun s hs => ?_⟩
  by_cases hs1 : 1 < 4 / δ * s
  · exact ⟨univ, isClopen_univ, subset_univ _, fun p _ => (hY p.1 p.2).trans_lt hs1⟩
  · rw [not_lt] at hs1
    have hCs : 0 < 4 / δ * s := by positivity
    set n := ⌈1 / (4 / δ * s)⌉₊ with hn
    have hn1 : 1 / (4 / δ * s) ≤ n := Nat.le_ceil _
    have hn2 : (n : ℝ) < 1 / (4 / δ * s) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hcont : Continuous fun p : Y × Y => (FreeGroup.of p.1 * (FreeGroup.of p.2)⁻¹) ^ n :=
      ((continuous_of.comp continuous_fst).mul (continuous_of.comp continuous_snd).inv).pow n
    refine ⟨(fun p : Y × Y => (FreeGroup.of p.1 * (FreeGroup.of p.2)⁻¹) ^ n) ⁻¹' O, hOc.preimage hcont, fun p hp => ?_,
      fun p hp => ?_⟩
    · refine h3 _ ((freeNorm_pow_le p.1 p.2 n).trans_lt ?_)
      have hp' : dist p.1 p.2 ≤ s := hp
      have h4 : (n : ℝ) * dist p.1 p.2 ≤ n * s := mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg n)
      have h5 : 1 / (4 / δ * s) * s = δ / 4 := by field_simp
      have h6 : s ≤ δ / 4 := by
        have : 4 / δ * s = 4 * s / δ := by ring
        rw [this, div_le_iff₀ hδ] at hs1
        linarith
      nlinarith
    · by_contra hcon
      have hp' : 4 / δ * s ≤ dist p.1 p.2 := not_lt.1 hcon
      have h4 := le_freeNorm_pow p.1 p.2 n
      have h5 : freeNorm ((FreeGroup.of p.1 * (FreeGroup.of p.2)⁻¹) ^ n) < 1 := hO hp
      have h6 : (1 : ℝ) ≤ n * dist p.1 p.2 := by
        have h7 : (1 : ℝ) ≤ n * (4 / δ * s) := by
          rw [div_le_iff₀ hCs] at hn1
          linarith
        exact h7.trans (mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg n))
      rw [min_eq_left h6] at h4
      linarith

/-- **The criterion.** For a metric with distances at most `1`, the free group with the topology of the Graev norm has a base of
clopen sets if and only if the metric satisfies the condition `Separated`. -/
theorem zeroDimensional_free_iff (hY : ∀ x y : Y, dist x y ≤ 1) :
    @ZeroDimensionalSpace (FreeGroup Y) (freeTopology Y) ↔ Separated Y := by
  refine ⟨separated_of_zeroDimensional hY, fun h => ?_⟩
  obtain ⟨C, K, q, hq⟩ := exists_rounding hY h
  exact zeroDimensional_of_rounding hq

end GraevZeroDim

/-!
A uniform space with a countable base of clopen entourages carries a compatible metric bounded by `1` whose "balls" in the square
are separated by clopen sets. Adapted from `exists_step` / `exists_good` of `CompleteSpaceInZeroDimGroup.lean` (Apache License 2.0).
-/

namespace GraevZeroDim

open Filter Set Uniformity NNReal Topology

private theorem exists_step {X : Type*} [UniformSpace X] (hW : ∀ s ∈ 𝓤 X, ∃ t ∈ 𝓤 X, IsClopen t ∧ t ⊆ s) (s : Set (X × X))
    (hs : s ∈ 𝓤 X) :
    ∃ t ∈ 𝓤 X, IsClopen t ∧ (∀ a b, (a, b) ∈ t → (b, a) ∈ t) ∧
      ∀ a b c e, (a, b) ∈ t → (b, c) ∈ t → (c, e) ∈ t → (a, e) ∈ s := by
  obtain ⟨t₁, ht₁, h1⟩ := comp_mem_uniformity_sets hs
  obtain ⟨t₂, ht₂, h2⟩ := comp_mem_uniformity_sets ht₁
  obtain ⟨t₃, ht₃, h3, h4⟩ := hW t₂ ht₂
  refine ⟨t₃ ∩ Prod.swap ⁻¹' t₃, inter_mem ht₃ (tendsto_swap_uniformity ht₃), h3.inter (h3.preimage continuous_swap),
    fun a b hab => ⟨hab.2, hab.1⟩, fun a b c e hab hbc hce => ?_⟩
  have k1 : (a, c) ∈ t₁ := h2 ⟨b, h4 hab.1, h4 hbc.1⟩
  have k2 : (c, e) ∈ t₁ := h2 ⟨e, h4 hce.1, refl_mem_uniformity ht₂⟩
  exact h1 ⟨c, k1, k2⟩

/-- A T0 uniform space with a countable base of the uniformity consisting of clopen entourages has a metric inducing exactly the
given uniform structure, bounded by `1`, such that for every `s > 0` some clopen subset of the square lies between
`{dist ≤ s}` and `{dist < 3 * s}`. -/
theorem exists_metric_separated {X : Type*} [u : UniformSpace X] [T0Space X] [(uniformity X).IsCountablyGenerated]
    (hW : ∀ s ∈ uniformity X, ∃ t ∈ uniformity X, IsClopen t ∧ t ⊆ s) :
    ∃ m : MetricSpace X, m.toUniformSpace = u ∧ (∀ x y : X, @dist X m.toDist x y ≤ 1) ∧
      ∀ s : ℝ, 0 < s → ∃ U : Set (X × X), IsClopen U ∧ {p : X × X | @dist X m.toDist p.1 p.2 ≤ s} ⊆ U ∧
        U ⊆ {p : X × X | @dist X m.toDist p.1 p.2 < 3 * s} := by
  classical
  obtain ⟨V, hV⟩ := (𝓤 X).exists_antitone_basis
  have hstep : ∀ s : {s // s ∈ 𝓤 X}, ∃ t : {s // s ∈ 𝓤 X}, IsClopen t.1 ∧ (∀ a b, (a, b) ∈ t.1 → (b, a) ∈ t.1) ∧
      ∀ a b c e, (a, b) ∈ t.1 → (b, c) ∈ t.1 → (c, e) ∈ t.1 → (a, e) ∈ s.1 := by
    rintro ⟨s, hs⟩
    obtain ⟨t, ht, h1⟩ := exists_step hW s hs
    exact ⟨⟨t, ht⟩, h1⟩
  choose f hf1 hf2 hf3 using hstep
  have hVm : ∀ n, V n ∈ 𝓤 X := fun n => hV.1.mem_of_mem trivial
  let W : ℕ → {s // s ∈ 𝓤 X} := fun n =>
    Nat.rec (f ⟨V 0, hVm 0⟩) (fun n s => f ⟨s.1 ∩ V (n + 1), inter_mem s.2 (hVm (n + 1))⟩) n
  have hW1 : ∀ n, W (n + 1) = f ⟨(W n).1 ∩ V (n + 1), inter_mem (W n).2 (hVm (n + 1))⟩ := fun n => rfl
  have hrefl : ∀ n x, (x, x) ∈ (W n).1 := fun n x => refl_mem_uniformity (W n).2
  have hcl : ∀ n, IsClopen (W n).1 := by
    intro n
    cases n with
    | zero => exact hf1 _
    | succ n => rw [hW1]; exact hf1 _
  have hsym : ∀ n a b, (a, b) ∈ (W n).1 → (b, a) ∈ (W n).1 := by
    intro n
    cases n with
    | zero => exact hf2 _
    | succ n => rw [hW1]; exact hf2 _
  have hcomp : ∀ n a b c e, (a, b) ∈ (W (n + 1)).1 → (b, c) ∈ (W (n + 1)).1 → (c, e) ∈ (W (n + 1)).1 → (a, e) ∈ (W n).1 := by
    intro n a b c e h1 h2 h3
    rw [hW1] at h1 h2 h3
    exact (hf3 _ a b c e h1 h2 h3).1
  have hsub : ∀ n, (W n).1 ⊆ V n := by
    intro n
    cases n with
    | zero => exact fun p hp => hf3 ⟨V 0, hVm 0⟩ p.1 p.2 p.2 p.2 hp (hrefl 0 _) (hrefl 0 _)
    | succ n =>
      rintro ⟨a, b⟩ hp
      have h1 := hrefl (n + 1) b
      rw [hW1] at hp h1
      exact (hf3 _ a b b b hp h1 h1).2
  have hanti : ∀ {m n}, m ≤ n → (W n).1 ⊆ (W m).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact fun _ h => h
    | @step k _ ih => exact fun p hp => ih (hcomp k p.1 p.2 p.2 p.2 hp (hrefl (k + 1) _) (hrefl (k + 1) _))
  have hbas : ∀ s ∈ 𝓤 X, ∃ n, (W n).1 ⊆ s := by
    intro s hs
    obtain ⟨n, -, h1⟩ := hV.1.mem_iff.1 hs
    exact ⟨n, (hsub n).trans h1⟩
  have hsep : ∀ x y, x ≠ y → ∃ n, (x, y) ∉ (W n).1 := by
    intro x y hxy
    by_contra hcon
    push Not at hcon
    refine hxy (t0Space_iff_uniformity.1 inferInstance x y fun r hr => ?_)
    obtain ⟨n, hn⟩ := hbas r hr
    exact hn (hcon n)
  -- the function `c`
  let c : X → X → ℝ≥0 := fun x y => if h : ∃ n, (x, y) ∉ (W n).1 then (1 / 2) ^ Nat.find h else 0
  have hr : (1 / 2 : ℝ≥0) ∈ Ioo (0 : ℝ≥0) 1 := ⟨half_pos one_pos, NNReal.half_lt_self one_ne_zero⟩
  have hle : ∀ {x y : X} {n : ℕ}, (1 / 2) ^ n ≤ c x y ↔ (x, y) ∉ (W n).1 := by
    intro x y n
    dsimp only [c]
    split_ifs with h
    · rw [(pow_right_strictAnti₀ hr.1 hr.2).le_iff_ge, Nat.find_le_iff]
      exact ⟨fun ⟨m, hmn, hm⟩ hn => hm (hanti hmn hn), fun h => ⟨n, le_rfl, h⟩⟩
    · push Not at h
      simp only [h, not_true, (pow_pos hr.1 _).not_ge]
  have hval : ∀ (x y : X) (n : ℕ), (x, y) ∈ (W n).1 → c x y ≤ (1 / 2) ^ (n + 1) := by
    intro x y n hp
    dsimp only [c]
    split_ifs with h
    · refine (pow_right_strictAnti₀ hr.1 hr.2).antitone ?_
      by_contra hcon
      exact Nat.find_spec h (hanti (show Nat.find h ≤ n by omega) hp)
    · positivity
  have hc0 : ∀ x, c x x = 0 := fun x => dite_eq_right fun ⟨n, hn⟩ => hn (hrefl n x)
  have hcs : ∀ x y, c x y = c y x := by
    intro x y
    have h1 : ∀ n, (x, y) ∉ (W n).1 ↔ (y, x) ∉ (W n).1 := fun n => not_congr ⟨hsym n x y, hsym n y x⟩
    simp only [c, h1]
  have hc1 : ∀ x y, c x y ≤ 1 := by
    intro x y
    dsimp only [c]
    split_ifs with h
    · exact pow_le_one₀ hr.1.le hr.2.le
    · exact zero_le_one
  let I := PseudoMetricSpace.ofPreNNDist c hc0 hcs
  let ρ : X → X → ℝ := I.dist
  have hρ1 : ∀ x y, ρ x y ≤ c x y := PseudoMetricSpace.dist_ofPreNNDist_le _ _ _
  have hρ2 : ∀ x y, (c x y : ℝ) ≤ 2 * ρ x y := by
    refine PseudoMetricSpace.le_two_mul_dist_ofPreNNDist _ _ _ fun x₁ x₂ x₃ x₄ => ?_
    by_cases H : ∃ n, (x₁, x₄) ∉ (W n).1
    · refine (dite_eq_left H).trans_le ?_
      rw [← div_le_iff₀' zero_lt_two, ← mul_one_div (_ ^ _), ← pow_succ]
      simp only [le_max_iff, hle, ← not_and_or]
      rintro ⟨h₁₂, h₂₃, h₃₄⟩
      exact Nat.find_spec H (hcomp _ _ _ _ _ h₁₂ h₂₃ h₃₄)
    · exact (dite_eq_right H).trans_le zero_le
  have hcpos : ∀ x y, x ≠ y → (0 : ℝ) < c x y := by
    intro x y hxy
    obtain ⟨n, hn⟩ := hsep x y hxy
    have := (pow_pos hr.1 n).trans_le (hle.2 hn)
    exact_mod_cast this
  have hρpos : ∀ x y, x ≠ y → 0 < ρ x y := fun x y hxy => by linarith [hcpos x y hxy, hρ2 x y]
  have hc1' : ∀ x y, (c x y : ℝ) ≤ 1 := fun x y => by exact_mod_cast hc1 x y
  have hbasis : (𝓤 X).HasBasis (fun ε : ℝ => 0 < ε) (fun ε => {p : X × X | @dist X I.toDist p.1 p.2 < ε}) := by
    refine ⟨fun s => ⟨fun hs => ?_, fun ⟨ε, hε, h1⟩ => mem_of_superset ?_ h1⟩⟩
    · obtain ⟨n, hn⟩ := hbas s hs
      refine ⟨(1 / 2) ^ (n + 1), by positivity, fun p hp => hn ?_⟩
      by_contra hcon
      have h1 : ((1 / 2 : ℝ≥0) ^ n : ℝ≥0) ≤ c p.1 p.2 := hle.2 hcon
      have h2 : ((1 / 2 : ℝ)) ^ n ≤ c p.1 p.2 := by exact_mod_cast h1
      have h3 : ρ p.1 p.2 < (1 / 2) ^ (n + 1) := hp
      rw [pow_succ] at h3
      linarith [hρ2 p.1 p.2]
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
      refine mem_of_superset (W n).2 fun p hp => ?_
      have h1 : c p.1 p.2 < (1 / 2) ^ n := not_le.1 fun h => (hle.1 h) hp
      have h2 : (c p.1 p.2 : ℝ) < (1 / 2) ^ n := by exact_mod_cast h1
      exact ((hρ1 _ _).trans_lt h2).trans hn
  have H : 𝓤 X = @uniformity X I.toUniformSpace := hbasis.eq_of_same_basis (@Metric.uniformity_basis_dist X I)
  refine ⟨@MetricSpace.mk X (I.replaceUniformity H) (fun {x y} h => ?_), rfl, fun x y => (hρ1 x y).trans (hc1' x y),
    fun s hs => ?_⟩
  · by_contra hxy
    exact (hρpos x y hxy).ne' h
  rcases le_or_gt 1 (2 * s) with h2s | h2s
  · refine ⟨univ, isClopen_univ, subset_univ _, fun p _ => ?_⟩
    change ρ p.1 p.2 < 3 * s
    linarith [hρ1 p.1 p.2, hc1' p.1 p.2]
  have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n ≤ 2 * s :=
    (exists_pow_lt_of_lt_one (show 0 < 2 * s by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)).imp fun n h => h.le
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have h := Nat.find_spec hex
    rw [h0, pow_zero] at h
    linarith
  have hj1 : (1 / 2 : ℝ) ^ (j + 1) ≤ 2 * s := by
    have h := Nat.find_spec hex
    rw [hj] at h
    exact h
  have hj2 : 2 * s < (1 / 2 : ℝ) ^ j := not_le.1 (Nat.find_min hex (by rw [hj]; exact Nat.lt_succ_self j))
  refine ⟨(W j).1, hcl j, fun p hp => ?_, fun p hp => ?_⟩
  · have hp' : ρ p.1 p.2 ≤ s := hp
    by_contra hcon
    have h1 : ((1 / 2 : ℝ≥0) ^ j : ℝ≥0) ≤ c p.1 p.2 := hle.2 hcon
    have h2 : ((1 / 2 : ℝ)) ^ j ≤ c p.1 p.2 := by exact_mod_cast h1
    linarith [hρ2 p.1 p.2]
  · have h1 : c p.1 p.2 ≤ ((1 / 2 : ℝ≥0) ^ (j + 1) : ℝ≥0) := hval p.1 p.2 j hp
    have h2 : (c p.1 p.2 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 1) := by exact_mod_cast h1
    change ρ p.1 p.2 < 3 * s
    linarith [hρ1 p.1 p.2]

end GraevZeroDim

/-! # Part 1: a complete example

This part is taken unchanged from https://github.com/m5991/graev-metric-not-zero-dimensional (Apache License 2.0). -/

/-- Two disjoint closed sets can be separated by a clopen set. For a normal space this means that the
covering dimension is at most zero. -/
def StronglyZeroDimensional (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B → ∃ C, IsClopen C ∧ A ⊆ C ∧ Disjoint C B

section

open TopologicalSpace Set Topology Ordinal Order Filter Uniformity

namespace SelectionDimension

/-! ## Words and the space -/

section Words

section Words

variable {A : Type*}

/-- the word of the first `k` letters of the sequence `t` -/
def pre (t : ℕ → A) (k : ℕ) : List A := (List.range k).map t

/-- the sequence `c, t 0, t 1, …` -/
def cons (c : A) (t : ℕ → A) : ℕ → A
  | 0 => c
  | k + 1 => t k

/-- the sequence that begins with the word `s` and continues with `t` -/
def app (s : List A) (t : ℕ → A) : ℕ → A := s.foldr cons t

theorem pre_length (t : ℕ → A) (k : ℕ) : (pre t k).length = k := by simp [pre]

theorem pre_succ (t : ℕ → A) (k : ℕ) : pre t (k + 1) = pre t k ++ [t k] := by
  simp [pre, List.range_succ]

theorem pre_add (t : ℕ → A) (m k : ℕ) : pre t (m + k) = pre t m ++ pre (fun n => t (m + n)) k := by
  induction k with
  | zero => simp [pre]
  | succ k ih => rw [← add_assoc, pre_succ, ih, pre_succ, List.append_assoc]

theorem take_pre (t : ℕ → A) {m n : ℕ} (h : m ≤ n) : (pre t n).take m = pre t m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pre_add, List.take_left' (pre_length t m)]

theorem pre_cons (c : A) (t : ℕ → A) (k : ℕ) : pre (cons c t) (k + 1) = c :: pre t k := by
  simp [pre, List.range_succ_eq_map, cons, Function.comp_def]

theorem app_nil (t : ℕ → A) : app [] t = t := rfl

theorem app_cons (c : A) (s : List A) (t : ℕ → A) : app (c :: s) t = cons c (app s t) := rfl

theorem app_append (s s' : List A) (t : ℕ → A) : app (s ++ s') t = app s (app s' t) := by
  simp [app, List.foldr_append]

theorem pre_app (s : List A) (t : ℕ → A) (k : ℕ) : pre (app s t) (s.length + k) = s ++ pre t k := by
  induction s with
  | nil => simp [app_nil]
  | cons c s ih =>
    have h : (c :: s).length + k = (s.length + k) + 1 := by simp only [List.length_cons]; ring
    rw [h, app_cons, pre_cons, ih, List.cons_append]

theorem pre_app_self (s : List A) (t : ℕ → A) : pre (app s t) s.length = s := by
  simpa [pre] using pre_app s t 0

end Words

/-- there is a sequence whose letters are chosen one after another -/
theorem exists_seq {A : Type*} (J : List A → A → Prop) (h : ∀ u, ∃ c, J u c) :
    ∃ z : ℕ → A, ∀ n, J (pre z n) (z n) := by
  choose c hJ using h
  let st : ℕ → List A := fun n => Nat.rec ([] : List A) (fun _ p => p ++ [c p]) n
  have hst : ∀ n, st (n + 1) = st n ++ [c (st n)] := fun n => rfl
  let z : ℕ → A := fun n => c (st n)
  have h1 : ∀ n, pre z n = st n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pre_succ, ih, hst]
  refine ⟨z, fun n => ?_⟩
  rw [h1 n]
  exact hJ _

/-- The space: sequences of countable ordinals. If the letter `g = x i` is a limit ordinal, then it belongs to the set
`L u` of the word `u` before it, the next letter is `g + (i + 1)`, and all later letters have the form
`h + (i + 1)` with a limit ordinal `h`. The topology is the subspace topology of the product, where
the ordinals carry the order topology. -/
def space (L : List Ordinal.{0} → Set Ordinal.{0}) : Set (ℕ → Ordinal.{0}) :=
  {x | (∀ i, x i < ω₁) ∧ ∀ i, IsSuccLimit (x i) →
    x i ∈ L (pre x i) ∧ x (i + 1) = x i + ((i + 1 : ℕ) : Ordinal) ∧
      ∀ j, i < j → ∃ h : Ordinal.{0}, IsSuccLimit h ∧ x j = h + ((i + 1 : ℕ) : Ordinal)}

/-- an ordinary letter: a countable ordinal that is not a limit -/
def Ok (a : Ordinal.{0}) : Prop := a < ω₁ ∧ ¬ IsSuccLimit a

theorem not_limit_add (h : Ordinal.{0}) (n : ℕ) : ¬ IsSuccLimit (h + ((n + 1 : ℕ) : Ordinal)) := by
  have : h + ((n + 1 : ℕ) : Ordinal) = Order.succ (h + (n : Ordinal)) := by
    rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
  rw [this]
  exact fun hl => absurd hl (Order.not_isSuccLimit_succ _)

theorem ordinary_mem {L : List Ordinal.{0} → Set Ordinal.{0}} {x : ℕ → Ordinal.{0}} (hx : ∀ i, Ok (x i)) :
    x ∈ space L := ⟨fun i => (hx i).1, fun i h => absurd h (hx i).2⟩

theorem succ_lt_omega1 {a : Ordinal.{0}} (ha : a < ω₁) : Order.succ a < ω₁ :=
  (Cardinal.isSuccLimit_omega 1).succ_lt ha

theorem add_nat_lt_omega1 {a : Ordinal.{0}} (ha : a < ω₁) (n : ℕ) : a + (n : Ordinal) < ω₁ := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
    exact succ_lt_omega1 ih

theorem app_lt (s : List Ordinal.{0}) (t : ℕ → Ordinal.{0}) (i : ℕ) (hi : i < s.length) :
    app s t i = s[i] := by
  induction s generalizing i with
  | nil => simp at hi
  | cons c s ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using hi)

theorem app_add (s : List Ordinal.{0}) (t : ℕ → Ordinal.{0}) (i : ℕ) : app s t (s.length + i) = t i := by
  induction s with
  | nil => simp [app_nil]
  | cons c s ih =>
    have h : (c :: s).length + i = (s.length + i) + 1 := by simp only [List.length_cons]; ring
    rw [h]
    exact ih

/-- the sequences `s, g, g + (k + 1), t` are points of the space -/
theorem exceptional_mem {L : List Ordinal.{0} → Set Ordinal.{0}} {s : List Ordinal.{0}} (hs : ∀ a ∈ s, Ok a)
    {g : Ordinal.{0}} (hg : g ∈ L s) (hg1 : g < ω₁) {t : ℕ → Ordinal.{0}}
    (h0 : t 0 = g + ((s.length + 1 : ℕ) : Ordinal))
    (ht : ∀ j, t j < ω₁ ∧ ∃ h : Ordinal.{0}, IsSuccLimit h ∧ t j = h + ((s.length + 1 : ℕ) : Ordinal)) :
    app s (cons g t) ∈ space L := by
  have key : ∀ i, i < s.length ∨ i = s.length ∨ ∃ j, i = s.length + (j + 1) := by
    intro i
    rcases lt_trichotomy i s.length with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨i - s.length - 1, by omega⟩)
  have hk : app s (cons g t) s.length = g := app_add s (cons g t) 0
  have hj : ∀ j, app s (cons g t) (s.length + (j + 1)) = t j := fun j => app_add s (cons g t) (j + 1)
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rcases key i with h | rfl | ⟨j, rfl⟩
    · rw [app_lt s _ i h]
      exact (hs _ (List.getElem_mem h)).1
    · rwa [hk]
    · rw [hj]
      exact (ht j).1
  · rcases key i with h | rfl | ⟨j, rfl⟩
    · rw [app_lt s _ i h] at hi
      exact absurd hi (hs _ (List.getElem_mem h)).2
    · refine ⟨?_, ?_, fun j hij => ?_⟩
      · rw [hk, pre_app_self]
        exact hg
      · rw [hk]
        exact (hj 0).trans h0
      · obtain ⟨m, rfl⟩ : ∃ m, j = s.length + (m + 1) := ⟨j - s.length - 1, by omega⟩
        rw [hj]
        exact (ht m).2
    · rw [hj] at hi
      obtain ⟨-, h, -, h2⟩ := ht j
      rw [h2] at hi
      exact absurd hi (not_limit_add h _)

/-- cylinders are contained in small neighbourhoods -/
theorem exists_pre_subset {L : List Ordinal.{0} → Set Ordinal.{0}} {U : Set (space L)} (hU : IsOpen U) {x : space L}
    (hx : x ∈ U) : ∃ n, ∀ y : space L, pre y.1 n = pre x.1 n → y ∈ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨I, u, h1, h2⟩ := isOpen_pi_iff.1 hV x.1 hx
  refine ⟨I.sup id + 1, fun y hy => h2 fun i hi => ?_⟩
  have h3 : i < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have h4 : y.1 i = x.1 i := by
    have h5 := congrArg (fun l => l[i]?) hy
    simpa [pre, h3] using h5
  rw [h4]
  exact (h1 i hi).2

end Words

/-! ## Pairwise disjoint stationary sets -/

section Stationary

/-- `T` contains, for every function `H` on the countable ordinals, a countable limit ordinal closed under `H`.
(This is stationarity, stated with functions.) -/
def Stat (T : Set Ordinal.{0}) : Prop :=
  ∀ H : Ordinal.{0} → Ordinal.{0}, (∀ a < ω₁, H a < ω₁) →
    ∃ g ∈ T, IsSuccLimit g ∧ g < ω₁ ∧ ∀ a < g, H a < g

theorem countable_Iio {b : Ordinal.{0}} (hb : b < ω₁) : (Iio b).Countable := by
  have := Cardinal.countable_Iio_of_lt_omega_one hb
  exact this

theorem iSup_nat_lt {f : ℕ → Ordinal.{0}} (hf : ∀ n, f n < ω₁) : (⨆ n, f n) < ω₁ :=
  Ordinal.iSup_lt_omega_one hf

/-- a function on the countable ordinals is bounded on every countable set -/
theorem exists_bound {s : Set Ordinal.{0}} (hs : s.Countable) {H : Ordinal.{0} → Ordinal.{0}}
    (hH : ∀ a ∈ s, H a < ω₁) : ∃ b < ω₁, ∀ a ∈ s, H a ≤ b := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, Ordinal.omega_pos 1, by simp⟩
  · obtain ⟨e, he⟩ := hs.exists_eq_range hne
    have h1 : ∀ n, H (e n) < ω₁ := fun n => hH _ (he ▸ mem_range_self n)
    refine ⟨⨆ n, H (e n), iSup_nat_lt h1, fun a ha => ?_⟩
    rw [he] at ha
    obtain ⟨n, rfl⟩ := ha
    exact Ordinal.le_iSup (fun n => H (e n)) n

/-- limit ordinals above `α` closed under `H` exist -/
theorem stat_Ioi {α : Ordinal.{0}} (hα : α < ω₁) : Stat {g | α < g} := by
  intro H hH
  have hb : ∀ b : Ordinal.{0}, ∃ c, b < ω₁ → (c < ω₁ ∧ b < c ∧ ∀ a ≤ b, H a < c) := by
    intro b
    by_cases hb : b < ω₁
    · have h1 : (Iic b).Countable := by
        have := countable_Iio (succ_lt_omega1 hb)
        rwa [Order.Iio_succ] at this
      obtain ⟨c, hc, h2⟩ := exists_bound h1 (H := H) (fun a ha => hH a (lt_of_le_of_lt ha hb))
      refine ⟨Order.succ (max b c), fun _ => ⟨succ_lt_omega1 (max_lt hb hc), ?_, fun a ha => ?_⟩⟩
      · exact lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _)
      · exact lt_of_le_of_lt ((h2 a ha).trans (le_max_right _ _)) (Order.lt_succ _)
    · exact ⟨0, fun h => absurd h hb⟩
  choose N hN using hb
  let q : ℕ → Ordinal.{0} := fun n => Nat.rec α (fun _ b => N b) n
  have hq : ∀ n, q n < ω₁ := by
    intro n
    induction n with
    | zero => exact hα
    | succ n ih => exact (hN _ ih).1
  have hq1 : ∀ n, q n < q (n + 1) := fun n => (hN _ (hq n)).2.1
  have hq2 : ∀ n, ∀ a ≤ q n, H a < q (n + 1) := fun n => (hN _ (hq n)).2.2
  have hle : ∀ n, q n ≤ ⨆ n, q n := fun n => Ordinal.le_iSup q n
  have hlt : ∀ n, q n < ⨆ n, q n := fun n => lt_of_lt_of_le (hq1 n) (hle (n + 1))
  have hbelow : ∀ a < ⨆ n, q n, ∃ n, a < q n := fun a ha => Ordinal.lt_iSup_iff.1 ha
  refine ⟨⨆ n, q n, hlt 0, ?_, iSup_nat_lt hq, fun a ha => ?_⟩
  · refine ⟨?_, ?_⟩
    · intro hmin
      exact absurd (hlt 0) (not_lt.2 (hmin (hlt 0).le))
    · intro a ha
      obtain ⟨n, hn⟩ := hbelow a ha.1
      exact ha.2 hn (hlt n)
  · obtain ⟨n, hn⟩ := hbelow a ha
    exact (hq2 n a hn.le).trans (hlt (n + 1))

/-- a stationary set is not a countable union of sets that are not stationary -/
theorem Stat.exists_of_iUnion {T : ℕ → Set Ordinal.{0}} (h : Stat (⋃ n, T n)) : ∃ n, Stat (T n) := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ n, ∃ H : Ordinal.{0} → Ordinal.{0}, (∀ a < ω₁, H a < ω₁) ∧
      ∀ g ∈ T n, IsSuccLimit g → g < ω₁ → ∃ a < g, g ≤ H a := by
    intro n
    have := hcon n
    unfold Stat at this
    push Not at this
    exact this
  choose H hH hT using h1
  obtain ⟨g, hg, hlim, hlt, hcl⟩ := h (fun a => ⨆ n, H n a) (fun a ha => iSup_nat_lt fun n => hH n a ha)
  obtain ⟨n, hn⟩ := mem_iUnion.1 hg
  obtain ⟨a, ha, h2⟩ := hT n g hn hlim hlt
  exact absurd (hcl a ha) (not_lt.2 (h2.trans (Ordinal.le_iSup (fun n => H n a) n)))

theorem Stat.mono {T T' : Set Ordinal.{0}} (h : Stat T) (hT : ∀ g ∈ T, IsSuccLimit g → g < ω₁ → g ∈ T') :
    Stat T' := by
  intro H hH
  obtain ⟨g, hg, h1, h2, h3⟩ := h H hH
  exact ⟨g, hT g hg h1 h2, h1, h2, h3⟩

/-- Ulam: a disjoint family of stationary sets, indexed by the finite words of countable ordinals -/
theorem exists_disjoint_stat : ∃ L : List Ordinal.{0} → Set Ordinal.{0},
    (∀ u v g, g ∈ L u → g ∈ L v → u = v) ∧ ∀ u : List Ordinal.{0}, (∀ a ∈ u, a < ω₁) → Stat (L u) := by
  classical
  have he : ∀ b : Ordinal.{0}, ∃ e : Ordinal.{0} → ℕ, b < ω₁ → InjOn e (Iio b) := by
    intro b
    by_cases hb : b < ω₁
    · obtain ⟨e, he⟩ := Set.countable_iff_exists_injOn.1 (countable_Iio hb)
      exact ⟨e, fun _ => he⟩
    · exact ⟨fun _ => 0, fun h => absurd h hb⟩
  choose e he using he
  let U : ℕ → Ordinal.{0} → Set Ordinal.{0} := fun n α => {b | α < b ∧ b < ω₁ ∧ e b α = n}
  have hU : ∀ α : Ordinal.{0}, ∃ n, α < ω₁ → Stat (U n α) := by
    intro α
    by_cases hα : α < ω₁
    · have h1 : Stat (⋃ n, U n α) :=
        (stat_Ioi hα).mono fun g hg _ hlt => mem_iUnion.2 ⟨e g α, hg, hlt, rfl⟩
      obtain ⟨n, hn⟩ := h1.exists_of_iUnion
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hα⟩
  choose n hn using hU
  have hunc : ∃ m, ¬ {α : Ordinal.{0} | α < ω₁ ∧ n α = m}.Countable := by
    by_contra hcon
    push Not at hcon
    have h1 : (Iio (ω₁ : Ordinal.{0})).Countable := by
      refine (countable_iUnion hcon).mono fun α hα => ?_
      exact mem_iUnion.2 ⟨n α, hα, rfl⟩
    have h2 := Cardinal.mk_le_aleph0_iff.2 (countable_coe_iff.2 h1)
    rw [Ordinal.cardinalMk_Iio, Ordinal.card_omega] at h2
    simp at h2
  obtain ⟨m, hm⟩ := hunc
  have hcard : Cardinal.mk (List (Iio (ω₁ : Ordinal.{0}))) ≤
      Cardinal.mk {α : Ordinal.{0} | α < ω₁ ∧ n α = m} := by
    have : Infinite (Iio (ω₁ : Ordinal.{0})) := by
      refine Set.infinite_coe_iff.2 (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k : Ordinal.{0})) ?_ ?_)
      · exact Nat.cast_injective
      · exact fun k => lt_trans (Ordinal.natCast_lt_omega0 k) (Ordinal.omega0_lt_omega_one)
    rw [Cardinal.mk_list_eq_mk, Ordinal.cardinalMk_Iio, Ordinal.card_omega]
    have h3 := not_le.1 (fun h => hm (countable_coe_iff.1 (Cardinal.mk_le_aleph0_iff.1 h)))
    have h4 := Order.succ_le_of_lt h3
    rw [Cardinal.succ_aleph0] at h4
    simpa using h4
  obtain ⟨j⟩ := hcard
  refine ⟨fun u => {g | ∃ h : ∀ a ∈ u, a < ω₁, g ∈ U m (j (u.pmap (fun a ha => ⟨a, ha⟩) h) : Ordinal.{0})}, ?_, ?_⟩
  · rintro u v g ⟨hu, h1⟩ ⟨hv, h2⟩
    have h3 : (j (u.pmap (fun a ha => ⟨a, ha⟩) hu) : Ordinal.{0}) = j (v.pmap (fun a ha => ⟨a, ha⟩) hv) :=
      he g h1.2.1 h1.1 h2.1 (h1.2.2.trans h2.2.2.symm)
    have h4 := j.injective (Subtype.ext h3)
    have h5 := congrArg (List.map Subtype.val) h4
    simpa [List.map_pmap] using h5
  · intro u hu
    have h1 := (j (u.pmap (fun a ha => ⟨a, ha⟩) hu)).2
    have h2 := hn _ h1.1
    rw [h1.2] at h2
    exact h2.mono fun g hg _ _ => ⟨hu, hg⟩

end Stationary

/-! ## Complete metrizability -/

section Complete

theorem add_nat_inj {h h' : Ordinal.{0}} (hh : IsSuccLimit h) (hh' : IsSuccLimit h') {m n : ℕ}
    (he : h + (m : Ordinal) = h' + (n : Ordinal)) : h = h' ∧ m = n := by
  have key : ∀ {h h' : Ordinal.{0}}, IsSuccLimit h → ∀ (m r : ℕ), h + (m : Ordinal) = h' + ((m + r : ℕ) : Ordinal) →
      h = h' ∧ r = 0 := by
    intro h h' hh m
    induction m with
    | zero =>
      intro r he
      cases r with
      | zero => exact ⟨by simpa using he, rfl⟩
      | succ r =>
        exfalso
        have h1 : h = h' + ((r + 1 : ℕ) : Ordinal) := by simpa using he
        rw [h1] at hh
        exact not_limit_add _ _ hh
    | succ m ih =>
      intro r he
      refine ih r ?_
      have h1 : m + 1 + r = (m + r) + 1 := by omega
      rw [h1, Nat.cast_succ, Nat.cast_succ, ← add_assoc, ← add_assoc, ← Order.succ_eq_add_one,
        ← Order.succ_eq_add_one] at he
      exact Order.succ_injective he
  rcases le_total m n with hmn | hmn
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
    obtain ⟨h1, h2⟩ := key hh m r he
    exact ⟨h1, by omega⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
    obtain ⟨h1, h2⟩ := key hh' n r he.symm
    exact ⟨h1.symm, by omega⟩

theorem exists_ladder : ∃ lad : Ordinal.{0} → ℕ → Ordinal.{0}, ∀ g, IsSuccLimit g → g < ω₁ →
    Monotone (lad g) ∧ (∀ n, lad g n < g) ∧ ∀ a < g, ∃ n, a ≤ lad g n := by
  have h : ∀ g : Ordinal.{0}, ∃ l : ℕ → Ordinal.{0}, IsSuccLimit g → g < ω₁ →
      Monotone l ∧ (∀ n, l n < g) ∧ ∀ a < g, ∃ n, a ≤ l n := by
    intro g
    by_cases hg : IsSuccLimit g ∧ g < ω₁
    · have hne : (Iio g).Nonempty := by
        by_contra hcon
        refine hg.1.1 fun a _ => ?_
        by_contra h1
        exact hcon ⟨a, not_le.1 h1⟩
      obtain ⟨e, he⟩ := (countable_Iio hg.2).exists_eq_range hne
      have h1 : ∀ n, e n < g := fun n => by
        have : e n ∈ Iio g := he ▸ mem_range_self n
        exact this
      refine ⟨fun n => (Finset.range (n + 1)).sup' ⟨0, by simp⟩ e, fun _ _ => ⟨?_, fun n => ?_, fun a ha => ?_⟩⟩
      · intro a b hab
        exact Finset.sup'_mono e (by intro x hx; simp at hx ⊢; omega) _
      · exact (Finset.sup'_lt_iff _).2 fun i _ => h1 i
      · have : a ∈ range e := he ▸ ha
        obtain ⟨n, rfl⟩ := this
        exact ⟨n, Finset.le_sup' e (by simp)⟩
    · exact ⟨fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hg⟩
  choose lad hlad using h
  exact ⟨lad, hlad⟩

variable {L : List Ordinal.{0} → Set Ordinal.{0}}

theorem limit_unique (z : space L) {k j : ℕ} (hk : IsSuccLimit (z.1 k)) (hj : IsSuccLimit (z.1 j)) : k = j := by
  rcases lt_trichotomy k j with h | h | h
  · obtain ⟨a, -, ha⟩ := (z.2.2 k hk).2.2 j h
    rw [ha] at hj
    exact absurd hj (not_limit_add _ _)
  · exact h
  · obtain ⟨a, -, ha⟩ := (z.2.2 j hj).2.2 k h
    rw [ha] at hk
    exact absurd hk (not_limit_add _ _)

/-- the neighbourhoods `N m z` in section 5 of `PROOF.md` -/
def ladNbhd (lad : Ordinal.{0} → ℕ → Ordinal.{0}) (m : ℕ) (z : space L) : Set (space L) :=
  {y | ∀ i < m, y.1 i = z.1 i ∨ (IsSuccLimit (z.1 i) ∧ lad (z.1 i) m < y.1 i ∧ y.1 i ≤ z.1 i)}

/-- the uniformity in section 5 of `PROOF.md`: it induces the topology, it is complete, and the sets
`{(x, y) | x and y are in a common N m z}` are a base -/
theorem exists_uniformity_basis (L : List Ordinal.{0} → Set Ordinal.{0}) {lad : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hlad : ∀ g, IsSuccLimit g → g < ω₁ → Monotone (lad g) ∧ (∀ n, lad g n < g) ∧ ∀ a < g, ∃ n, a ≤ lad g n) :
    ∃ u : UniformSpace (space L), u.toTopologicalSpace = instTopologicalSpaceSubtype ∧ @CompleteSpace _ u ∧
      (@uniformity _ u).HasBasis (fun _ : ℕ => True)
        (fun m => {p | ∃ z, p.1 ∈ ladNbhd lad m z ∧ p.2 ∈ ladNbhd lad m z}) := by
  classical
  have lad' : ∀ (z : space L) (i : ℕ), IsSuccLimit (z.1 i) → Monotone (lad (z.1 i)) ∧ (∀ n, lad (z.1 i) n < z.1 i) ∧
      ∀ a < z.1 i, ∃ n, a ≤ lad (z.1 i) n := fun z i h => hlad _ h (z.2.1 i)
  let N : ℕ → space L → Set (space L) := fun m z =>
    {y | ∀ i < m, y.1 i = z.1 i ∨ (IsSuccLimit (z.1 i) ∧ lad (z.1 i) m < y.1 i ∧ y.1 i ≤ z.1 i)}
  have hself : ∀ m z, z ∈ N m z := fun m z i _ => Or.inl rfl
  have hanti : ∀ {m n : ℕ} (z : space L), m ≤ n → N n z ⊆ N m z := by
    intro m n z hmn y hy i hi
    rcases hy i (by omega) with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, ((lad' z i h1).1 hmn).trans_lt h2, h3⟩
  -- the letters of the points of `N m z` at the other places
  have heq : ∀ {m : ℕ} {z y : space L}, y ∈ N m z → ∀ i < m, ¬ IsSuccLimit (z.1 i) → y.1 i = z.1 i := by
    intro m z y hy i hi h
    exact (hy i hi).resolve_right fun h1 => h h1.1
  have heq' : ∀ {m : ℕ} {z y : space L} {k : ℕ}, IsSuccLimit (z.1 k) → y ∈ N m z → ∀ i < m, i ≠ k → y.1 i = z.1 i :=
    fun hk hy i hi hik => heq hy i hi fun h => hik (limit_unique _ h hk)
  -- the place and the limit letter can be read off
  have hread : ∀ {m k k' : ℕ} {z z' y : space L}, IsSuccLimit (z.1 k) → IsSuccLimit (z'.1 k') → k < m → k' < m →
      y ∈ N (m + 1) z → y ∈ N (m + 1) z' → k = k' ∧ z.1 k = z'.1 k' := by
    intro m k k' z z' y hk hk' hkm hkm' hy hy'
    have h1 := heq' hk hy m (by omega) (by omega)
    have h2 := heq' hk' hy' m (by omega) (by omega)
    obtain ⟨a, ha, h3⟩ := (z.2.2 k hk).2.2 m hkm
    obtain ⟨a', ha', h4⟩ := (z'.2.2 k' hk').2.2 m hkm'
    have h5 := (add_nat_inj ha ha' (h3.symm.trans (h1.symm.trans (h2.trans h4)))).2
    obtain rfl : k = k' := by omega
    have h6 := heq' hk hy (k + 1) (by omega) (by omega)
    have h7 := heq' hk' hy' (k + 1) (by omega) (by omega)
    rw [(z.2.2 k hk).2.1] at h6
    rw [(z'.2.2 k hk').2.1] at h7
    exact ⟨rfl, (add_nat_inj hk hk' (h6.symm.trans h7)).1⟩
  -- B and C
  have hBC : ∀ {m k : ℕ} {z z' y : space L}, IsSuccLimit (z.1 k) → k < m → y ∈ N (m + 1) z → y ∈ N (m + 1) z' →
      N (m + 1) z' ⊆ N m z := by
    intro m k z z' y hk hkm hy hy' x hx i hi
    by_cases h : ∃ k' < m, IsSuccLimit (z'.1 k')
    · obtain ⟨k', hkm', hk'⟩ := h
      obtain ⟨rfl, h1⟩ := hread hk hk' hkm hkm' hy hy'
      by_cases hik : i = k
      · subst hik
        rcases hx i (by omega) with h2 | ⟨h2, h3, h4⟩
        · exact Or.inl (h2.trans h1.symm)
        · rw [← h1] at h3 h4
          exact Or.inr ⟨hk, ((lad' z i hk).1 (Nat.le_succ m)).trans_lt h3, h4⟩
      · left
        rw [heq' hk' hx i (by omega) hik, ← heq' hk' hy' i (by omega) hik, heq' hk hy i (by omega) hik]
    · have h2 : ¬ IsSuccLimit (z'.1 i) := fun h1 => h ⟨i, hi, h1⟩
      have h3 : x.1 i = y.1 i := by rw [heq hx i (by omega) h2, heq hy' i (by omega) h2]
      rw [h3]
      exact hanti z (Nat.le_succ m) hy i hi
  -- the star of a point
  have hstar : ∀ (m : ℕ) (x : space L), ∃ z₀ : space L, ∀ z, x ∈ N (m + 1) z → N (m + 1) z ⊆ N m z₀ := by
    intro m x
    by_cases h : ∃ z : space L, x ∈ N (m + 1) z ∧ ∃ k < m, IsSuccLimit (z.1 k)
    · obtain ⟨z₀, hx, k, hkm, hk⟩ := h
      exact ⟨z₀, fun z hz => hBC hk hkm hx hz⟩
    · refine ⟨x, fun z hz y hy i hi => Or.inl ?_⟩
      have h1 : ¬ IsSuccLimit (z.1 i) := fun h1 => h ⟨z, hz, i, hi, h1⟩
      rw [heq hy i (by omega) h1, heq hz i (by omega) h1]
  let V : ℕ → Set (space L × space L) := fun m => {p | ∃ z, p.1 ∈ N m z ∧ p.2 ∈ N m z}
  have hVanti : ∀ {m n : ℕ}, m ≤ n → V n ⊆ V m := fun hmn p ⟨z, h1, h2⟩ => ⟨z, hanti z hmn h1, hanti z hmn h2⟩
  -- the neighbourhoods
  have hnhds : ∀ x : space L, (𝓝 x).HasBasis (fun _ : ℕ => True) (fun m => N m x) := by
    intro x
    refine ⟨fun U => ⟨fun hU => ?_, fun ⟨m, _, hm⟩ => mem_of_superset ?_ hm⟩⟩
    · obtain ⟨W, hW, hWU⟩ := mem_nhds_subtype _ x U |>.1 hU
      rw [nhds_pi, Filter.mem_pi] at hW
      obtain ⟨I, hI, u, hu, huW⟩ := hW
      have h1 : ∀ i, ∃ n, ∀ y : Ordinal.{0}, (y = x.1 i ∨ (IsSuccLimit (x.1 i) ∧ lad (x.1 i) n < y ∧ y ≤ x.1 i)) → y ∈ u i := by
        intro i
        by_cases hi : IsSuccLimit (x.1 i)
        · obtain ⟨a, ha, h2⟩ := exists_Ioc_subset_of_mem_nhds (hu i) ⟨_, (lad' x i hi).2.1 0⟩
          obtain ⟨n, hn⟩ := (lad' x i hi).2.2 a ha
          refine ⟨n, fun y hy => ?_⟩
          rcases hy with rfl | ⟨-, h3, h4⟩
          · exact mem_of_mem_nhds (hu i)
          · exact h2 ⟨hn.trans_lt h3, h4⟩
        · refine ⟨0, fun y hy => ?_⟩
          rcases hy with rfl | ⟨h3, -⟩
          · exact mem_of_mem_nhds (hu i)
          · exact absurd h3 hi
      choose n hn using h1
      refine ⟨hI.toFinset.sup (fun i => max (n i) (i + 1)), trivial, fun y hy => hWU (huW fun i hi => ?_)⟩
      have h2 : max (n i) (i + 1) ≤ hI.toFinset.sup (fun i => max (n i) (i + 1)) :=
        Finset.le_sup (f := fun i => max (n i) (i + 1)) (hI.mem_toFinset.2 hi)
      refine hn i _ ?_
      rcases hy i (by omega) with h3 | ⟨h3, h4, h5⟩
      · exact Or.inl h3
      · exact Or.inr ⟨h3, ((lad' x i h3).1 (by omega)).trans_lt h4, h5⟩
    · have h1 : ∀ i ∈ Iio m, ∀ᶠ y : space L in 𝓝 x,
          (y.1 i = x.1 i ∨ (IsSuccLimit (x.1 i) ∧ lad (x.1 i) m < y.1 i ∧ y.1 i ≤ x.1 i)) := by
        intro i _
        have hc : Tendsto (fun y : space L => y.1 i) (𝓝 x) (𝓝 (x.1 i)) :=
          ((continuous_apply i).comp continuous_subtype_val).tendsto x
        by_cases hi : IsSuccLimit (x.1 i)
        · have h2 : Ioo (lad (x.1 i) m) (Order.succ (x.1 i)) ∈ 𝓝 (x.1 i) :=
            Ioo_mem_nhds ((lad' x i hi).2.1 m) (Order.lt_succ _)
          exact (hc.eventually h2).mono fun y hy => Or.inr ⟨hi, hy.1, Order.lt_succ_iff.1 hy.2⟩
        · have h2 : ({x.1 i} : Set Ordinal.{0}) ∈ 𝓝 (x.1 i) := (SuccOrder.isOpen_singleton_iff.2 hi).mem_nhds rfl
          exact (hc.eventually h2).mono fun y hy => Or.inl hy
      exact (Filter.eventually_all_finite (Set.finite_Iio m)).2 h1
  -- balls and neighbourhoods
  have hball : ∀ (x : space L) (m : ℕ), ∃ n, ∀ y, (x, y) ∈ V n → y ∈ N m x := by
    intro x m
    by_cases h : ∃ k, IsSuccLimit (x.1 k)
    · obtain ⟨k, hk⟩ := h
      refine ⟨max m (k + 1) + 1, fun y ⟨z, h1, h2⟩ => ?_⟩
      exact hanti x (le_max_left _ _) (hBC hk (by omega) (hself _ x) h1 h2)
    · have h1 : ∀ k, ∃ n, ∀ g, IsSuccLimit g → g < ω₁ → x.1 (k + 1) = g + ((k + 1 : ℕ) : Ordinal) → x.1 k < g →
          x.1 k ≤ lad g n := by
        intro k
        by_cases h2 : ∃ g, IsSuccLimit g ∧ g < ω₁ ∧ x.1 (k + 1) = g + ((k + 1 : ℕ) : Ordinal) ∧ x.1 k < g
        · obtain ⟨g, h3, h4, h5, h6⟩ := h2
          obtain ⟨n, hn⟩ := (hlad g h3 h4).2.2 _ h6
          refine ⟨n, fun g' h3' _ h5' _ => ?_⟩
          rw [← (add_nat_inj h3 h3' (h5.symm.trans h5')).1]
          exact hn
        · exact ⟨0, fun g h3 h4 h5 h6 => absurd ⟨g, h3, h4, h5, h6⟩ h2⟩
      choose n hn using h1
      refine ⟨(Finset.range m).sup n + m + 1, fun y ⟨z, h1, h2⟩ i hi => Or.inl ?_⟩
      have h3 : ¬ IsSuccLimit (z.1 i) := by
        intro hz
        have h4 : x.1 i < z.1 i := by
          rcases h1 i (by omega) with h5 | ⟨-, -, h5⟩
          · exact absurd (h5 ▸ hz) fun h6 => h ⟨i, h6⟩
          · exact lt_of_le_of_ne h5 fun h6 => h ⟨i, h6 ▸ hz⟩
        have h5 : x.1 (i + 1) = z.1 (i + 1) := heq' hz h1 (i + 1) (by omega) (by omega)
        have h6 := hn i (z.1 i) hz (z.2.1 i) (h5.trans (z.2.2 i hz).2.1) h4
        have h7 : n i ≤ (Finset.range m).sup n := Finset.le_sup (f := n) (Finset.mem_range.2 hi)
        rcases h1 i (by omega) with h8 | ⟨-, h8, -⟩
        · exact absurd h8 h4.ne
        · exact absurd (h6.trans ((lad' z i hz).1 (by omega))) (not_le.2 h8)
      rw [heq h2 i (by omega) h3, heq h1 i (by omega) h3]
  -- the uniformity
  let B : FilterBasis (space L × space L) :=
    { sets := range V
      nonempty := ⟨V 0, 0, rfl⟩
      inter_sets := by
        rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
        exact ⟨V (max m n), ⟨_, rfl⟩, fun p hp => ⟨hVanti (le_max_left _ _) hp, hVanti (le_max_right _ _) hp⟩⟩ }
  have hB : B.filter.HasBasis (fun _ : ℕ => True) V := by
    refine ⟨fun s => ?_⟩
    rw [FilterBasis.mem_filter_iff]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, h⟩
      exact ⟨m, trivial, h⟩
    · rintro ⟨m, -, h⟩
      exact ⟨V m, ⟨m, rfl⟩, h⟩
  let core : UniformSpace.Core (space L) := UniformSpace.Core.mkOfBasis B
    (by rintro _ ⟨m, rfl⟩ x; exact ⟨x, hself m x, hself m x⟩)
    (by rintro _ ⟨m, rfl⟩; exact ⟨V m, ⟨m, rfl⟩, fun p ⟨z, h1, h2⟩ => ⟨z, h2, h1⟩⟩)
    (by
      rintro _ ⟨m, rfl⟩
      refine ⟨V (m + 1), ⟨m + 1, rfl⟩, ?_⟩
      rintro ⟨a, b⟩ ⟨c, ⟨z, h1, h2⟩, ⟨z', h3, h4⟩⟩
      obtain ⟨z₀, hz₀⟩ := hstar m c
      exact ⟨z₀, hz₀ z h2 h1, hz₀ z' h3 h4⟩)
  let u : UniformSpace (space L) := UniformSpace.ofCoreEq core instTopologicalSpaceSubtype (by
    refine TopologicalSpace.ext_nhds fun x => ?_
    rw [UniformSpace.Core.nhds_toTopologicalSpace]
    refine (hnhds x).ext (hB.comap _) ?_ ?_
    · intro m _
      obtain ⟨n, hn⟩ := hball x m
      exact ⟨n, trivial, fun y hy => hn y hy⟩
    · intro m _
      exact ⟨m, trivial, fun y hy => ⟨x, hself m x, hy⟩⟩)
  have hU : (𝓤 (space L)).HasBasis (fun _ : ℕ => True) V := hB
  have : (𝓤 (space L)).IsCountablyGenerated := hU.isCountablyGenerated
  have : CompleteSpace (space L) := by
    refine UniformSpace.complete_of_convergent_controlled_sequences (fun m => V (m + 1))
      (fun m => hU.mem_of_mem trivial) fun p hp => ?_
    have h1 : ∀ m, ∃ z : space L, ∀ j, m ≤ j → p j ∈ N m z := by
      intro m
      obtain ⟨z₀, hz₀⟩ := hstar m (p m)
      refine ⟨z₀, fun j hj => ?_⟩
      obtain ⟨z, h2, h3⟩ := hp m m j le_rfl hj
      exact hz₀ z h2 h3
    choose z hz using h1
    by_cases hk : ∃ k, ∀ M, ∃ m ≥ M, IsSuccLimit ((z m).1 k)
    · obtain ⟨k, hk⟩ := hk
      choose q hq hql using hk
      have h2 : ∀ m m' : ℕ, k + 2 ≤ m → k + 2 ≤ m' → IsSuccLimit ((z m).1 k) → IsSuccLimit ((z m').1 k) →
          ∀ i, i < m → i < m' → (z m).1 i = (z m').1 i := by
        intro m m' hm hm' h3 h4 i hi hi'
        have h5 := hz m (max m m') (le_max_left _ _)
        have h6 := hz m' (max m m') (le_max_right _ _)
        by_cases hik : i = k
        · subst hik
          have h7 := heq' h3 h5 (i + 1) (by omega) (by omega)
          have h8 := heq' h4 h6 (i + 1) (by omega) (by omega)
          rw [((z m).2.2 i h3).2.1] at h7
          rw [((z m').2.2 i h4).2.1] at h8
          exact (add_nat_inj h3 h4 (h7.symm.trans h8)).1
        · rw [← heq' h3 h5 i hi hik, ← heq' h4 h6 i hi' hik]
      let r : ℕ → ℕ := fun i => q (max (k + 2) (i + 2))
      have hr : ∀ i, k + 2 ≤ r i ∧ i + 2 ≤ r i := fun i =>
        ⟨(le_max_left _ _).trans (hq _), (le_max_right _ _).trans (hq _)⟩
      let x : ℕ → Ordinal.{0} := fun i => (z (r i)).1 i
      have hx : ∀ m, k + 2 ≤ m → IsSuccLimit ((z m).1 k) → ∀ i < m, x i = (z m).1 i := fun m hm h3 i hi =>
        h2 _ _ (hr i).1 hm (hql _) h3 i (by have := (hr i).2; omega) hi
      have hxk : IsSuccLimit (x k) := hql _
      have hxmem : x ∈ space L := by
        refine ⟨fun i => (z (r i)).2.1 i, fun i hi => ?_⟩
        have hik : i = k := by
          have h4 := hx (r i) (hr i).1 (hql _) i (by have := (hr i).2; omega)
          rw [h4] at hi
          exact limit_unique _ hi (hql _)
        subst hik
        obtain ⟨h5, h6, -⟩ := (z (r i)).2.2 i (hql _)
        refine ⟨?_, ?_, fun j hj => ?_⟩
        · have h7 : pre x i = pre (z (r i)).1 i := by
            refine List.map_congr_left fun l hl => ?_
            have := List.mem_range.1 hl
            exact hx (r i) (hr i).1 (hql _) l (by have := (hr i).2; omega)
          rw [h7]
          exact h5
        · rw [hx (r i) (hr i).1 (hql _) (i + 1) (by have := (hr i).2; omega)]
          exact h6
        · exact ((z (r j)).2.2 i (hql _)).2.2 j hj
      refine ⟨⟨x, hxmem⟩, (hnhds _).tendsto_right_iff.2 fun m _ => ?_⟩
      have hm := hq (max (k + 2) m)
      filter_upwards [eventually_ge_atTop (q (max (k + 2) m))] with j hj
      refine hanti _ ((le_max_right _ _).trans hm) fun i hi => ?_
      have h4 := hx _ ((le_max_left _ _).trans hm) (hql _) i hi
      change (p j).1 i = x i ∨ (IsSuccLimit (x i) ∧ lad (x i) _ < (p j).1 i ∧ (p j).1 i ≤ x i)
      rw [h4]
      exact hz _ j hj i hi
    · push Not at hk
      choose M hM using hk
      let r : ℕ → ℕ := fun i => max (M i) (i + 1)
      let x : ℕ → Ordinal.{0} := fun i => (z (r i)).1 i
      have hlim : ∀ i, ¬ IsSuccLimit (x i) := fun i => hM i (r i) (le_max_left _ _)
      have hxmem : x ∈ space L := ⟨fun i => (z (r i)).2.1 i, fun i hi => absurd hi (hlim i)⟩
      refine ⟨⟨x, hxmem⟩, (hnhds _).tendsto_right_iff.2 fun m _ => ?_⟩
      filter_upwards [eventually_ge_atTop ((Finset.range m).sup r)] with j hj
      intro i hi
      left
      have h3 : r i ≤ j := (Finset.le_sup (f := r) (Finset.mem_range.2 hi)).trans hj
      exact heq (hz (r i) j h3) i (lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _)) (hlim i)
  exact ⟨u, rfl, this, hU⟩

/-- the points that agree with `z` at the first places, except for the place `k` of the limit letter of `z`, where the
letter is in an interval below `z k` -/
def ladBox (lad : Ordinal.{0} → ℕ → Ordinal.{0}) (m : ℕ) (z : space L) (k : ℕ) : Set (space L) :=
  {y | (∀ i < max m (k + 2), i ≠ k → y.1 i = z.1 i) ∧ lad (z.1 k) m < y.1 k ∧ y.1 k ≤ z.1 k}

/-- the clopen entourages -/
def clopenEnt (L : List Ordinal.{0} → Set Ordinal.{0}) (lad : Ordinal.{0} → ℕ → Ordinal.{0}) (m : ℕ) :
    Set (space L × space L) :=
  {p | (∀ i < m, p.1.1 i = p.2.1 i) ∨
    ∃ (z : space L) (k : ℕ), k < m ∧ IsSuccLimit (z.1 k) ∧ p.1 ∈ ladBox lad m z k ∧ p.2 ∈ ladBox lad m z k}

theorem subset_clopenEnt {lad : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hlad : ∀ g, IsSuccLimit g → g < ω₁ → Monotone (lad g) ∧ (∀ n, lad g n < g) ∧ ∀ a < g, ∃ n, a ≤ lad g n) (m : ℕ) :
    {p : space L × space L | ∃ z, p.1 ∈ ladNbhd lad (m + 1) z ∧ p.2 ∈ ladNbhd lad (m + 1) z} ⊆ clopenEnt L lad m := by
  rintro ⟨x, y⟩ ⟨z, hx, hy⟩
  by_cases h : ∃ k < m, IsSuccLimit (z.1 k)
  · obtain ⟨k, hkm, hk⟩ := h
    have hl := hlad _ hk (z.2.1 k)
    have key : ∀ {w : space L}, w ∈ ladNbhd lad (m + 1) z → w ∈ ladBox lad m z k := by
      intro w hw
      refine ⟨fun i hi hik => ?_, ?_⟩
      · rcases hw i (by omega) with h1 | ⟨h1, -⟩
        · exact h1
        · exact absurd (limit_unique _ h1 hk) hik
      · rcases hw k (by omega) with h1 | ⟨-, h1, h2⟩
        · rw [h1]
          exact ⟨hl.2.1 m, le_rfl⟩
        · exact ⟨(hl.1 (Nat.le_succ m)).trans_lt h1, h2⟩
    exact Or.inr ⟨z, k, hkm, hk, key hx, key hy⟩
  · refine Or.inl fun i hi => ?_
    have h1 : ¬ IsSuccLimit (z.1 i) := fun h1 => h ⟨i, hi, h1⟩
    have h2 : x.1 i = z.1 i := (hx i (by omega)).resolve_right fun h3 => h1 h3.1
    have h3 : y.1 i = z.1 i := (hy i (by omega)).resolve_right fun h3 => h1 h3.1
    exact h2.trans h3.symm

theorem clopenEnt_subset (lad : Ordinal.{0} → ℕ → Ordinal.{0}) (m : ℕ) :
    clopenEnt L lad m ⊆ {p : space L × space L | ∃ z, p.1 ∈ ladNbhd lad m z ∧ p.2 ∈ ladNbhd lad m z} := by
  rintro ⟨x, y⟩ (h | ⟨z, k, hkm, hk, hx, hy⟩)
  · exact ⟨x, fun i _ => Or.inl rfl, fun i hi => Or.inl (h i hi).symm⟩
  · have key : ∀ {w : space L}, w ∈ ladBox lad m z k → w ∈ ladNbhd lad m z := by
      intro w hw i hi
      by_cases hik : i = k
      · subst hik
        exact Or.inr ⟨hk, hw.2⟩
      · exact Or.inl (hw.1 i (lt_of_lt_of_le hi (le_max_left _ _)) hik)
    exact ⟨z, key hx, key hy⟩

theorem continuous_letter (i : ℕ) : Continuous fun w : space L => w.1 i :=
  (continuous_apply i).comp continuous_subtype_val

/-- an ordinary letter is locally constant -/
theorem eventually_letter (x : space L) {i : ℕ} (hi : ¬ IsSuccLimit (x.1 i)) :
    ∀ᶠ y : space L in 𝓝 x, y.1 i = x.1 i :=
  ((continuous_letter i).tendsto x).eventually ((SuccOrder.isOpen_singleton_iff.2 hi).mem_nhds rfl)

/-- the intervals `(a, g]` are clopen -/
theorem eventually_interval (x : space L) (i : ℕ) (a g : Ordinal.{0}) :
    ∀ᶠ y : space L in 𝓝 x, ((a < y.1 i ∧ y.1 i ≤ g) ↔ (a < x.1 i ∧ x.1 i ≤ g)) := by
  have hc := (continuous_letter (L := L) i).tendsto x
  by_cases h : a < x.1 i ∧ x.1 i ≤ g
  · have h2 : Ioo a (Order.succ g) ∈ 𝓝 (x.1 i) := Ioo_mem_nhds h.1 (Order.lt_succ_iff.2 h.2)
    exact (hc.eventually h2).mono fun y hy => ⟨fun _ => h, fun _ => ⟨hy.1, Order.lt_succ_iff.1 hy.2⟩⟩
  · rcases not_and_or.1 h with h1 | h1
    · have h2 : Iio (Order.succ a) ∈ 𝓝 (x.1 i) := Iio_mem_nhds (Order.lt_succ_iff.2 (not_lt.1 h1))
      exact (hc.eventually h2).mono fun y hy =>
        ⟨fun h3 => absurd (Order.lt_succ_iff.1 hy) (not_le.2 h3.1), fun h3 => absurd h3 h⟩
    · have h2 : Ioi g ∈ 𝓝 (x.1 i) := Ioi_mem_nhds (not_le.1 h1)
      exact (hc.eventually h2).mono fun y hy => ⟨fun h3 => absurd h3.2 (not_le.2 hy), fun h3 => absurd h3 h⟩

theorem isOpen_ladBox (lad : Ordinal.{0} → ℕ → Ordinal.{0}) (m : ℕ) {z : space L} {k : ℕ} (hk : IsSuccLimit (z.1 k)) :
    IsOpen (ladBox lad m z k) := by
  rw [isOpen_iff_eventually]
  intro y hy
  have h1 : ∀ i ∈ Iio (max m (k + 2)), ∀ᶠ y' : space L in 𝓝 y, i ≠ k → y'.1 i = z.1 i := by
    intro i hi
    by_cases hik : i = k
    · exact Eventually.of_forall fun _ h => absurd hik h
    · have h2 : y.1 i = z.1 i := hy.1 i hi hik
      have h3 : ¬ IsSuccLimit (y.1 i) := by
        rw [h2]
        exact fun h => hik (limit_unique _ h hk)
      exact (eventually_letter y h3).mono fun y' hy' _ => hy'.trans h2
  filter_upwards [(Filter.eventually_all_finite (Set.finite_Iio (max m (k + 2)))).2 h1,
    eventually_interval y k (lad (z.1 k) m) (z.1 k)] with y' h2 h3
  exact ⟨h2, h3.2 hy.2⟩

theorem isOpen_clopenEnt {lad : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hlad : ∀ g, IsSuccLimit g → g < ω₁ → Monotone (lad g) ∧ (∀ n, lad g n < g) ∧ ∀ a < g, ∃ n, a ≤ lad g n) (m : ℕ) :
    IsOpen (clopenEnt L lad m) := by
  rw [isOpen_iff_eventually]
  rintro ⟨x, y⟩ h
  by_cases h1 : ∃ (z : space L) (k : ℕ), k < m ∧ IsSuccLimit (z.1 k) ∧ x ∈ ladBox lad m z k ∧ y ∈ ladBox lad m z k
  · obtain ⟨z, k, hkm, hk, hx, hy⟩ := h1
    have h2 : ladBox lad m z k ×ˢ ladBox lad m z k ∈ 𝓝 (x, y) :=
      ((isOpen_ladBox lad m hk).prod (isOpen_ladBox lad m hk)).mem_nhds ⟨hx, hy⟩
    filter_upwards [h2] with p hp
    exact Or.inr ⟨z, k, hkm, hk, hp.1, hp.2⟩
  · have h2 : ∀ i < m, x.1 i = y.1 i := Or.resolve_right h h1
    have h3 : ∀ i < m, ¬ IsSuccLimit (x.1 i) := by
      intro k hkm hk
      have hk' : IsSuccLimit (y.1 k) := by
        rw [← h2 k hkm]
        exact hk
      have hl := (hlad _ hk (x.2.1 k)).2.1 m
      refine h1 ⟨x, k, hkm, hk, ⟨fun _ _ _ => rfl, hl, le_rfl⟩, fun i hi hik => ?_, ?_⟩
      · by_cases him : i < m
        · exact (h2 i him).symm
        · obtain rfl : i = k + 1 := by omega
          rw [(x.2.2 k hk).2.1, (y.2.2 k hk').2.1, h2 k hkm]
      · rw [← h2 k hkm]
        exact ⟨hl, le_rfl⟩
    have h4 : ∀ i ∈ Iio m, ∀ᶠ p : space L × space L in 𝓝 (x, y), p.1.1 i = p.2.1 i := by
      intro i hi
      have h5 : ¬ IsSuccLimit (y.1 i) := by
        rw [← h2 i hi]
        exact h3 i hi
      have h6 : ∀ᶠ p : space L × space L in 𝓝 (x, y), p.1.1 i = x.1 i :=
        (continuous_fst.tendsto (x, y)).eventually (eventually_letter x (h3 i hi))
      have h7 : ∀ᶠ p : space L × space L in 𝓝 (x, y), p.2.1 i = y.1 i :=
        (continuous_snd.tendsto (x, y)).eventually (eventually_letter y h5)
      filter_upwards [h6, h7] with p h8 h9
      rw [h8, h9, h2 i hi]
    exact ((Filter.eventually_all_finite (Set.finite_Iio m)).2 h4).mono fun p hp => Or.inl hp

theorem isClosed_clopenEnt (hdisj : ∀ u v g, g ∈ L u → g ∈ L v → u = v) (lad : Ordinal.{0} → ℕ → Ordinal.{0}) (m : ℕ) :
    IsClosed (clopenEnt L lad m) := by
  refine isClosed_of_closure_subset ?_
  rintro ⟨x, y⟩ hxy
  rw [mem_closure_iff_frequently] at hxy
  by_contra hW
  obtain ⟨k, hkm, hne⟩ : ∃ k, k < m ∧ x.1 k ≠ y.1 k := by
    by_contra h
    push Not at h
    exact hW (Or.inl h)
  have hfst : Tendsto (Prod.fst : space L × space L → space L) (𝓝 (x, y)) (𝓝 x) := continuous_fst.tendsto (x, y)
  have hsnd : Tendsto (Prod.snd : space L × space L → space L) (𝓝 (x, y)) (𝓝 y) := continuous_snd.tendsto (x, y)
  -- different letters stay different
  have hnear : ∀ i, x.1 i ≠ y.1 i → ∀ᶠ p : space L × space L in 𝓝 (x, y), p.1.1 i ≠ p.2.1 i := fun i hi =>
    (isOpen_ne_fun ((continuous_letter i).comp continuous_fst) ((continuous_letter i).comp continuous_snd)).mem_nhds hi
  -- points of the set near `(x, y)`: the place of the limit letter is `k`
  have hF : ∀ {P : space L × space L → Prop}, (∀ᶠ p in 𝓝 (x, y), P p) → ∃ p : space L × space L, P p ∧
      ∃ z : space L, IsSuccLimit (z.1 k) ∧ p.1 ∈ ladBox lad m z k ∧ p.2 ∈ ladBox lad m z k := by
    intro P hP
    obtain ⟨p, hp, h3, h4⟩ := (hxy.and_eventually (hP.and (hnear k hne))).exists
    refine ⟨p, h3, ?_⟩
    rcases hp with h5 | ⟨z, k', hk'm, hk', h6, h7⟩
    · exact absurd (h5 k hkm) h4
    · have h8 : k' = k := by
        by_contra h8
        have h9 : k ≠ k' := fun h => h8 h.symm
        have h10 : k < max m (k' + 2) := lt_of_lt_of_le hkm (le_max_left _ _)
        exact h4 ((h6.1 k h10 h9).trans (h7.1 k h10 h9).symm)
      subst h8
      exact ⟨z, hk', h6, h7⟩
  have hk1 : k + 1 < max m (k + 2) := by omega
  -- the other letters of `x` and `y` agree
  have hA : ∀ i < max m (k + 2), i ≠ k → x.1 i = y.1 i := by
    intro i hi hik
    by_contra h
    obtain ⟨p, hp, z, -, h6, h7⟩ := hF (hnear i h)
    exact hp ((h6.1 i hi hik).trans (h7.1 i hi hik).symm)
  -- the letters after the place `k` are ordinary
  have hB : ∀ i < max m (k + 2), k < i → ¬ IsSuccLimit (x.1 i) := by
    intro i hi hki hl
    have h1 := hA i hi (by omega)
    have h2 : x.1 i ∈ L (pre x.1 i) := (x.2.2 i hl).1
    have hl' : IsSuccLimit (y.1 i) := by
      rw [← h1]
      exact hl
    have h3 : y.1 i ∈ L (pre y.1 i) := (y.2.2 i hl').1
    rw [← h1] at h3
    have h4 := congrArg (fun l => l[k]?) (hdisj _ _ _ h2 h3)
    exact hne (by simpa [pre, hki] using h4)
  -- the letters before the place `k` are ordinary
  have hC : ∀ i < k, ¬ IsSuccLimit (x.1 i) := by
    intro i hik hl
    obtain ⟨h, hh, h1⟩ := (x.2.2 i hl).2.2 (k + 1) (by omega)
    obtain ⟨p, hp, z, hz, h6, -⟩ := hF (hfst.eventually (eventually_letter x (hB (k + 1) hk1 (by omega))))
    have hp' : p.1.1 (k + 1) = x.1 (k + 1) := hp
    have h2 := h6.1 (k + 1) hk1 (by omega)
    rw [(z.2.2 k hz).2.1] at h2
    have h3 := (add_nat_inj hh hz (h1.symm.trans (hp'.symm.trans h2))).2
    omega
  have hD : ∀ i < max m (k + 2), i ≠ k → ¬ IsSuccLimit (x.1 i) := by
    intro i hi hik
    rcases lt_or_gt_of_ne hik with h | h
    · exact hC i h
    · exact hB i hi h
  have hE : ∀ᶠ p : space L × space L in 𝓝 (x, y), ∀ i ∈ Iio (max m (k + 2)), i ≠ k →
      p.1.1 i = x.1 i ∧ p.2.1 i = y.1 i := by
    refine (Filter.eventually_all_finite (Set.finite_Iio (max m (k + 2)))).2 fun i hi => ?_
    by_cases hik : i = k
    · exact Eventually.of_forall fun _ h => absurd hik h
    · have h1 : ¬ IsSuccLimit (y.1 i) := by
        rw [← hA i hi hik]
        exact hD i hi hik
      filter_upwards [hfst.eventually (eventually_letter x (hD i hi hik)), hsnd.eventually (eventually_letter y h1)]
        with p h2 h3 _
      exact ⟨h2, h3⟩
  -- the limit letter is determined by the letter `x (k + 1)`
  obtain ⟨p, hp, z, hz, h6, -⟩ := hF hE
  obtain ⟨p', ⟨hp1, hp2, hp3⟩, z', hz', h6', h7'⟩ := hF (hE.and
    ((hfst.eventually (eventually_interval x k (lad (z.1 k) m) (z.1 k))).and
      (hsnd.eventually (eventually_interval y k (lad (z.1 k) m) (z.1 k)))))
  have h8 : z.1 k = z'.1 k := by
    have h9 := h6.1 (k + 1) hk1 (by omega)
    have h10 := h6'.1 (k + 1) hk1 (by omega)
    rw [(z.2.2 k hz).2.1] at h9
    rw [(z'.2.2 k hz').2.1] at h10
    have h11 : p.1.1 (k + 1) = x.1 (k + 1) := (hp (k + 1) hk1 (by omega)).1
    have h12 : p'.1.1 (k + 1) = x.1 (k + 1) := (hp1 (k + 1) hk1 (by omega)).1
    exact (add_nat_inj hz hz' (h9.symm.trans (h11.trans (h12.symm.trans h10)))).1
  rw [h8] at hp2 hp3
  refine hW (Or.inr ⟨z', k, hkm, hz', ⟨fun i hi hik => ?_, hp2.1 h6'.2⟩, ⟨fun i hi hik => ?_, hp3.1 h7'.2⟩⟩)
  · exact (hp1 i hi hik).1.symm.trans (h6'.1 i hi hik)
  · exact (hp1 i hi hik).2.symm.trans (h7'.1 i hi hik)

/-- If the sets `L u` are pairwise disjoint, then the topology of the space comes from a complete uniformity that has a
countable base of clopen subsets of the square. -/
theorem exists_clopen_uniformity (hdisj : ∀ u v g, g ∈ L u → g ∈ L v → u = v) :
    ∃ u : UniformSpace (space L), u.toTopologicalSpace = instTopologicalSpaceSubtype ∧
      (@uniformity _ u).IsCountablyGenerated ∧ @CompleteSpace _ u ∧
      ∀ s ∈ @uniformity _ u, ∃ t ∈ @uniformity _ u, IsClopen t ∧ t ⊆ s := by
  obtain ⟨lad, hlad⟩ := exists_ladder
  obtain ⟨u, hu, hc, hU⟩ := exists_uniformity_basis L hlad
  refine ⟨u, hu, hU.isCountablyGenerated, hc, fun s hs => ?_⟩
  obtain ⟨m, -, hm⟩ := hU.mem_iff.1 hs
  exact ⟨clopenEnt L lad m, hU.mem_iff.2 ⟨m + 1, trivial, subset_clopenEnt hlad m⟩,
    ⟨isClosed_clopenEnt hdisj lad m, isOpen_clopenEnt hlad m⟩, (clopenEnt_subset lad m).trans hm⟩

end Complete

/-! ## Positive dimension -/

section Dimension

variable {L : List Ordinal.{0} → Set Ordinal.{0}}

/-- typical points that begin with `s` are in `C` -/
def Reg (C : Set (space L)) (s : List Ordinal.{0}) : Prop :=
  ∃ F : List Ordinal.{0} → Ordinal.{0}, (∀ v, F v < ω₁) ∧ ∀ t : ℕ → Ordinal.{0}, (∀ i, Ok (t i)) →
    (∀ i, F (pre t i) < t i) → ∀ h : app s t ∈ space L, (⟨app s t, h⟩ : space L) ∈ C

/-- a set of ordinary letters that is unbounded in the countable ordinals -/
def Unb (E : Set Ordinal.{0}) : Prop := (∀ b ∈ E, Ok b) ∧ ∀ a < ω₁, ∃ b ∈ E, a < b

theorem app_ok {s : List Ordinal.{0}} (hs : ∀ a ∈ s, Ok a) {t : ℕ → Ordinal.{0}} (ht : ∀ i, Ok (t i)) :
    ∀ i, Ok (app s t i) := by
  intro i
  rcases lt_or_ge i s.length with h | h
  · rw [app_lt s t i h]
    exact hs _ (List.getElem_mem h)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [app_add]
    exact ht j

theorem cons_ok {c : Ordinal.{0}} (hc : Ok c) {t : ℕ → Ordinal.{0}} (ht : ∀ i, Ok (t i)) : ∀ i, Ok (cons c t i) := by
  intro i
  cases i with
  | zero => exact hc
  | succ i => exact ht i

theorem mem_of_closed {T : Set Ordinal.{0}} (hT : IsClosed T) {g : Ordinal.{0}} (hg : IsSuccLimit g)
    (h : ∀ a < g, ∃ b ∈ T, a < b ∧ b < g) : g ∈ T := by
  by_contra hn
  have h1 : Tᶜ ∈ 𝓝 g := hT.isOpen_compl.mem_nhds hn
  have h0 : ∃ l, l < g := by
    by_contra hcon
    push Not at hcon
    exact hg.1 fun a _ => hcon a
  obtain ⟨l, hl, h2⟩ := exists_Ioc_subset_of_mem_nhds h1 h0
  obtain ⟨b, hb, h3, h4⟩ := h l hl
  exact h2 ⟨h3, h4.le⟩ hb

/-- The main step: an exceptional point that is a limit of typical points of two kinds. -/
theorem limit_point {s : List Ordinal.{0}} (hs : ∀ a ∈ s, Ok a) (hL : Stat (L s)) {E₁ E₂ : Set Ordinal.{0}}
    (h₁ : Unb E₁) (h₂ : Unb E₂) {C₁ C₂ : Set (space L)} (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂)
    (hE₁ : ∀ b ∈ E₁, Reg C₁ (s ++ [b])) (hE₂ : ∀ b ∈ E₂, Reg C₂ (s ++ [b])) :
    ∃ p : space L, p ∈ C₁ ∧ p ∈ C₂ ∧ pre p.1 s.length = s ∧ IsSuccLimit (p.1 s.length) := by
  classical
  have hF : ∀ {E : Set Ordinal.{0}} {C : Set (space L)}, (∀ b ∈ E, Reg C (s ++ [b])) →
      ∃ F : Ordinal.{0} → List Ordinal.{0} → Ordinal.{0}, (∀ b v, F b v < ω₁) ∧ ∀ b ∈ E, ∀ t : ℕ → Ordinal.{0},
        (∀ i, Ok (t i)) → (∀ i, F b (pre t i) < t i) → ∀ h : app (s ++ [b]) t ∈ space L,
          (⟨app (s ++ [b]) t, h⟩ : space L) ∈ C := by
    intro E C hE
    have h1 : ∀ b, ∃ F : List Ordinal.{0} → Ordinal.{0}, (∀ v, F v < ω₁) ∧ (b ∈ E → ∀ t : ℕ → Ordinal.{0},
        (∀ i, Ok (t i)) → (∀ i, F (pre t i) < t i) → ∀ h : app (s ++ [b]) t ∈ space L,
          (⟨app (s ++ [b]) t, h⟩ : space L) ∈ C) := by
      intro b
      by_cases hb : b ∈ E
      · obtain ⟨F, h2, h3⟩ := hE b hb
        exact ⟨F, h2, fun _ => h3⟩
      · exact ⟨fun _ => 0, fun _ => Ordinal.omega_pos 1, fun h => absurd h hb⟩
    choose F h2 h3 using h1
    exact ⟨F, h2, h3⟩
  obtain ⟨F₁, hF₁, hF₁'⟩ := hF hE₁
  obtain ⟨F₂, hF₂, hF₂'⟩ := hF hE₂
  have hn : ∀ {E : Set Ordinal.{0}}, Unb E → ∃ N : Ordinal.{0} → Ordinal.{0}, ∀ a < ω₁, N a ∈ E ∧ a < N a := by
    intro E hE
    have h1 : ∀ a : Ordinal.{0}, ∃ b, a < ω₁ → b ∈ E ∧ a < b := by
      intro a
      by_cases ha : a < ω₁
      · obtain ⟨b, hb⟩ := hE.2 a ha
        exact ⟨b, fun _ => hb⟩
      · exact ⟨0, fun h => absurd h ha⟩
    choose N hN using h1
    exact ⟨N, hN⟩
  obtain ⟨N₁, hN₁⟩ := hn h₁
  obtain ⟨N₂, hN₂⟩ := hn h₂
  obtain ⟨g, hgL, hlim, hg, hcl⟩ := hL
    (fun a => max (max (N₁ a) (N₂ a)) (max (F₁ a []) (F₂ a []))) (fun a ha =>
      max_lt (max_lt (h₁.1 _ (hN₁ a ha).1).1 (h₂.1 _ (hN₂ a ha).1).1) (max_lt (hF₁ _ _) (hF₂ _ _)))
  have hcl1 : ∀ a < g, N₁ a < g ∧ N₂ a < g ∧ F₁ a [] < g ∧ F₂ a [] < g := by
    intro a ha
    have := hcl a ha
    simp only [max_lt_iff] at this
    exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩
  have hcount := countable_Iio hg
  -- the tail
  obtain ⟨t, ht⟩ := exists_seq (fun (v : List Ordinal.{0}) (c : Ordinal.{0}) =>
      (v = [] → c = g + ((s.length + 1 : ℕ) : Ordinal)) ∧
      (c < ω₁ ∧ ∃ h : Ordinal.{0}, IsSuccLimit h ∧ c = h + ((s.length + 1 : ℕ) : Ordinal)) ∧
      ∀ b < g, F₁ b v < c ∧ F₂ b v < c) (by
    intro v
    by_cases hv : v = []
    · subst hv
      refine ⟨g + ((s.length + 1 : ℕ) : Ordinal), fun _ => rfl, ⟨add_nat_lt_omega1 hg _, g, hlim, rfl⟩, fun b hb => ?_⟩
      have h3 : g ≤ g + ((s.length + 1 : ℕ) : Ordinal) := le_self_add
      exact ⟨(hcl1 b hb).2.2.1.trans_le h3, (hcl1 b hb).2.2.2.trans_le h3⟩
    · obtain ⟨b₁, hb₁, h3⟩ := exists_bound hcount (H := fun b => F₁ b v) (fun b _ => hF₁ b v)
      obtain ⟨b₂, hb₂, h4⟩ := exists_bound hcount (H := fun b => F₂ b v) (fun b _ => hF₂ b v)
      obtain ⟨h, h5, h6, h7, -⟩ := stat_Ioi (max_lt hb₁ hb₂) (fun _ => 0) (fun _ _ => Ordinal.omega_pos 1)
      have h8 : h ≤ h + ((s.length + 1 : ℕ) : Ordinal) := le_self_add
      refine ⟨h + ((s.length + 1 : ℕ) : Ordinal), fun h => absurd h hv, ⟨add_nat_lt_omega1 h7 _, h, h6, rfl⟩,
        fun b hb => ⟨?_, ?_⟩⟩
      · exact ((h3 b hb).trans (le_max_left _ _)).trans_lt (h5.trans_le h8)
      · exact ((h4 b hb).trans (le_max_right _ _)).trans_lt (h5.trans_le h8))
  have ht0 : t 0 = g + ((s.length + 1 : ℕ) : Ordinal) := (ht 0).1 rfl
  have htok : ∀ i, Ok (t i) := by
    intro i
    obtain ⟨h1, h, -, h2⟩ := (ht i).2.1
    exact ⟨h1, by rw [h2]; exact not_limit_add h _⟩
  have hp : app s (cons g t) ∈ space L := exceptional_mem hs hgL hg ht0 fun j => (ht j).2.1
  have hcont : Continuous fun b : Ordinal.{0} => app s (cons b t) := by
    refine continuous_pi fun i => ?_
    rcases lt_or_ge i s.length with h | h
    · have : (fun b : Ordinal.{0} => app s (cons b t) i) = fun _ => s[i] := funext fun b => app_lt s _ i h
      rw [this]
      exact continuous_const
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have : (fun b : Ordinal.{0} => app s (cons b t) (s.length + j)) = fun b => cons b t j :=
        funext fun b => app_add s _ j
      rw [this]
      cases j with
      | zero => exact continuous_id
      | succ j => exact continuous_const
  have hmain : ∀ {E : Set Ordinal.{0}} {C : Set (space L)} (F : Ordinal.{0} → List Ordinal.{0} → Ordinal.{0}),
      Unb E → IsClosed C → (∀ b ∈ E, ∀ t : ℕ → Ordinal.{0}, (∀ i, Ok (t i)) → (∀ i, F b (pre t i) < t i) →
        ∀ h : app (s ++ [b]) t ∈ space L, (⟨app (s ++ [b]) t, h⟩ : space L) ∈ C) →
      (∀ a < g, ∃ b ∈ E, a < b ∧ b < g) → (∀ b < g, ∀ i, F b (pre t i) < t i) →
      (⟨app s (cons g t), hp⟩ : space L) ∈ C := by
    intro E C F hE hC hF hN hFt
    obtain ⟨K, hK, rfl⟩ := isClosed_induced_iff.1 hC
    refine mem_of_closed (hK.preimage hcont) hlim fun a ha => ?_
    obtain ⟨b, hb, h1, h2⟩ := hN a ha
    refine ⟨b, ?_, h1, h2⟩
    have h3 : app (s ++ [b]) t = app s (cons b t) := by rw [app_append]; rfl
    have h4 : app (s ++ [b]) t ∈ space L := by
      rw [h3]
      exact ordinary_mem (app_ok hs (cons_ok (hE.1 b hb) htok))
    have h5 := hF b hb t htok (hFt b h2) h4
    change app s (cons b t) ∈ K
    rw [← h3]
    exact h5
  refine ⟨⟨app s (cons g t), hp⟩, ?_, ?_, pre_app_self _ _, ?_⟩
  · exact hmain F₁ h₁ hC₁ hF₁' (fun a ha => ⟨N₁ a, (hN₁ a (ha.trans hg)).1, (hN₁ a (ha.trans hg)).2, (hcl1 a ha).1⟩)
      fun b hb i => ((ht i).2.2 b hb).1
  · exact hmain F₂ h₂ hC₂ hF₂' (fun a ha => ⟨N₂ a, (hN₂ a (ha.trans hg)).1, (hN₂ a (ha.trans hg)).2, (hcl1 a ha).2.1⟩)
      fun b hb i => ((ht i).2.2 b hb).2
  · have h1 : app s (cons g t) s.length = g := app_add s (cons g t) 0
    change IsSuccLimit (app s (cons g t) s.length)
    rw [h1]
    exact hlim

theorem reg_of_bounded {C : Set (space L)} {s : List Ordinal.{0}} {a : Ordinal.{0}} (ha : a < ω₁)
    (h : ∀ b, Ok b → a < b → Reg C (s ++ [b])) : Reg C s := by
  classical
  have h1 : ∀ b : Ordinal.{0}, ∃ F : List Ordinal.{0} → Ordinal.{0}, (∀ v, F v < ω₁) ∧ (Ok b → a < b →
      ∀ t : ℕ → Ordinal.{0}, (∀ i, Ok (t i)) → (∀ i, F (pre t i) < t i) → ∀ h : app (s ++ [b]) t ∈ space L,
          (⟨app (s ++ [b]) t, h⟩ : space L) ∈ C) := by
    intro b
    by_cases hb : Ok b ∧ a < b
    · obtain ⟨F, h2, h3⟩ := h b hb.1 hb.2
      exact ⟨F, h2, fun _ _ => h3⟩
    · exact ⟨fun _ => 0, fun _ => Ordinal.omega_pos 1, fun h1 h2 => absurd ⟨h1, h2⟩ hb⟩
  choose F h2 h3 using h1
  refine ⟨fun v => match v with
    | [] => a
    | b :: v => F b v, ?_, ?_⟩
  · intro v
    cases v with
    | nil => exact ha
    | cons b v => exact h2 b v
  · intro t ht htF hmem
    have h4 : t = cons (t 0) fun i => t (i + 1) := by
      funext i
      cases i <;> rfl
    have h5 : app s t = app (s ++ [t 0]) fun i => t (i + 1) := by
      rw [app_append]
      exact congrArg _ h4
    have h6 := h3 (t 0) (ht 0) (htF 0) (fun i => t (i + 1)) (fun i => ht (i + 1)) (fun i => by
      have h7 := htF (i + 1)
      rw [h4, pre_cons] at h7
      exact h7) (h5 ▸ hmem)
    have h8 : (⟨app s t, hmem⟩ : space L) = ⟨app (s ++ [t 0]) fun i => t (i + 1), h5 ▸ hmem⟩ := Subtype.ext h5
    rw [h8]
    exact h6

theorem reg_step {C : Set (space L)} (hC : IsClopen C) {s : List Ordinal.{0}} (hs : ∀ a ∈ s, Ok a) (hL : Stat (L s))
    (h : ∀ b, Ok b → Reg C (s ++ [b]) ∨ Reg Cᶜ (s ++ [b])) : Reg C s ∨ Reg Cᶜ s := by
  by_cases h1 : Unb {b | Ok b ∧ Reg C (s ++ [b])}
  · by_cases h2 : Unb {b | Ok b ∧ Reg Cᶜ (s ++ [b])}
    · obtain ⟨p, h3, h4, -⟩ := limit_point hs hL h1 h2 hC.1 hC.compl.1 (fun b hb => hb.2) (fun b hb => hb.2)
      exact absurd h3 h4
    · left
      have h3 : ∃ a < ω₁, ∀ b, Ok b → a < b → ¬ Reg Cᶜ (s ++ [b]) := by
        by_contra hcon
        push Not at hcon
        refine h2 ⟨fun b hb => hb.1, fun a ha => ?_⟩
        obtain ⟨b, h4, h5, h6⟩ := hcon a ha
        exact ⟨b, ⟨h4, h6⟩, h5⟩
      obtain ⟨a, ha, h4⟩ := h3
      exact reg_of_bounded ha fun b hb hab => (h b hb).resolve_right (h4 b hb hab)
  · right
    have h3 : ∃ a < ω₁, ∀ b, Ok b → a < b → ¬ Reg C (s ++ [b]) := by
      by_contra hcon
      push Not at hcon
      refine h1 ⟨fun b hb => hb.1, fun a ha => ?_⟩
      obtain ⟨b, h4, h5, h6⟩ := hcon a ha
      exact ⟨b, ⟨h4, h6⟩, h5⟩
    obtain ⟨a, ha, h4⟩ := h3
    exact reg_of_bounded ha fun b hb hab => (h b hb).resolve_left (h4 b hb hab)

theorem ok_zero : Ok (0 : Ordinal.{0}) :=
  ⟨Ordinal.omega_pos 1, fun h => h.1 fun a _ => by simp⟩

theorem reg_or {C : Set (space L)} (hC : IsClopen C) (hL : ∀ u : List Ordinal.{0}, (∀ a ∈ u, a < ω₁) → Stat (L u))
    {s : List Ordinal.{0}} (hs : ∀ a ∈ s, Ok a) : Reg C s ∨ Reg Cᶜ s := by
  by_contra hcon
  let K : List Ordinal.{0} → Prop := fun v => (∀ a ∈ v, Ok a) ∧ ¬ (Reg C (s ++ v) ∨ Reg Cᶜ (s ++ v))
  obtain ⟨z, hz⟩ := exists_seq (fun v c => Ok c ∧ (K v → K (v ++ [c]))) (by
    intro v
    by_cases hv : K v
    · have hsv : ∀ a ∈ s ++ v, Ok a := by
        intro a ha
        rcases List.mem_append.1 ha with h | h
        exacts [hs a h, hv.1 a h]
      have h1 : ∃ b, Ok b ∧ ¬ (Reg C (s ++ v ++ [b]) ∨ Reg Cᶜ (s ++ v ++ [b])) := by
        by_contra h2
        push Not at h2
        exact hv.2 (reg_step hC hsv (hL _ fun a ha => (hsv a ha).1) h2)
      obtain ⟨b, hb, h2⟩ := h1
      refine ⟨b, hb, fun _ => ⟨?_, by rwa [← List.append_assoc]⟩⟩
      intro a ha
      rcases List.mem_append.1 ha with h | h
      · exact hv.1 a h
      · rw [List.mem_singleton.1 h]; exact hb
    · exact ⟨0, ok_zero, fun h => absurd h hv⟩)
  have hK : ∀ n, K (pre z n) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [pre], by simpa [pre] using hcon⟩
    | succ n ih =>
      rw [pre_succ]
      exact (hz n).2 ih
  have hzok : ∀ i, Ok (z i) := fun i => (hz i).1
  have hx : app s z ∈ space L := ordinary_mem (app_ok hs hzok)
  have hcyl : ∀ (D : Set (space L)) (n : ℕ), (∀ y : space L, pre y.1 n = pre (app s z) n → y ∈ D) →
      Reg D (s ++ pre z n) := by
    intro D n h
    refine ⟨fun _ => 0, fun _ => Ordinal.omega_pos 1, fun t _ _ hmem => h _ ?_⟩
    have h1 : (s ++ pre z n).length = s.length + n := by simp [pre_length]
    have h2 : pre (app (s ++ pre z n) t) (s.length + n) = pre (app s z) (s.length + n) := by
      rw [pre_app, ← h1, pre_app_self]
    have h3 := congrArg (List.take n) h2
    rwa [take_pre _ (Nat.le_add_left n s.length), take_pre _ (Nat.le_add_left n s.length)] at h3
  by_cases hxC : (⟨app s z, hx⟩ : space L) ∈ C
  · obtain ⟨n, hn⟩ := exists_pre_subset hC.2 hxC
    exact (hK n).2 (Or.inl (hcyl C n hn))
  · obtain ⟨n, hn⟩ := exists_pre_subset hC.compl.2 hxC
    exact (hK n).2 (Or.inr (hcyl Cᶜ n hn))

/-- `dim ≠ 0`: two disjoint closed sets that are not separated by a clopen set -/
theorem not_separated (hL : ∀ u : List Ordinal.{0}, (∀ a ∈ u, a < ω₁) → Stat (L u)) :
    ∃ A B : Set (space L), IsClosed A ∧ IsClosed B ∧ Disjoint A B ∧
      ¬ ∃ C : Set (space L), IsClopen C ∧ A ⊆ C ∧ Disjoint C B := by
  have hopen : ∀ i, IsOpen {x : space L | ¬ IsSuccLimit (x.1 i)} := by
    intro i
    have h1 : IsOpen {a : Ordinal.{0} | ¬ IsSuccLimit a} := by
      rw [isOpen_iff_mem_nhds]
      intro a ha
      have : IsOpen ({a} : Set Ordinal.{0}) := SuccOrder.isOpen_singleton_iff.2 ha
      exact Filter.mem_of_superset (this.mem_nhds rfl) (by rintro b rfl; exact ha)
    have h2 : Continuous fun x : space L => x.1 i := (continuous_apply i).comp continuous_subtype_val
    exact h1.preimage h2
  refine ⟨{x | IsSuccLimit (x.1 0)}, {x | IsSuccLimit (x.1 1)}, ?_, ?_, ?_, ?_⟩
  · exact ⟨hopen 0⟩
  · exact ⟨hopen 1⟩
  · rw [Set.disjoint_left]
    intro x h0 h1
    obtain ⟨-, h2, -⟩ := x.2.2 0 h0
    have h3 : IsSuccLimit (x.1 (0 + 1)) := h1
    rw [h2] at h3
    exact not_limit_add _ 0 h3
  · rintro ⟨C, hC, hA, hB⟩
    have hsplit : ∀ {D : Set (space L)} {s : List Ordinal.{0}}, Reg D s → ∃ a < ω₁, ∀ b, Ok b → a < b → Reg D (s ++ [b]) := by
      rintro D s ⟨F, h1, h2⟩
      refine ⟨F [], h1 [], fun b hb hab => ⟨fun v => F (b :: v), fun v => h1 _, fun t ht htF hmem => ?_⟩⟩
      have h3 : app (s ++ [b]) t = app s (cons b t) := by rw [app_append]; rfl
      have h4 := h2 (cons b t) (cons_ok hb ht) (fun i => by
        cases i with
        | zero => exact hab
        | succ i => rw [pre_cons]; exact htF i) (h3 ▸ hmem)
      have h5 : (⟨app (s ++ [b]) t, hmem⟩ : space L) = ⟨app s (cons b t), h3 ▸ hmem⟩ := Subtype.ext h3
      rw [h5]
      exact h4
    have hunb : ∀ a < ω₁, Unb {b | Ok b ∧ a < b} := by
      intro a ha
      refine ⟨fun b hb => hb.1, fun c hc => ⟨Order.succ (max a c), ⟨⟨succ_lt_omega1 (max_lt ha hc), ?_⟩, ?_⟩, ?_⟩⟩
      · exact fun hl => absurd hl (Order.not_isSuccLimit_succ _)
      · exact (le_max_left a c).trans_lt (Order.lt_succ _)
      · exact (le_max_right a c).trans_lt (Order.lt_succ _)
    rcases reg_or hC hL (s := []) (by simp) with h | h
    · obtain ⟨a, ha, h1⟩ := hsplit h
      obtain ⟨b, hb, -⟩ := (hunb a ha).2 0 (Ordinal.omega_pos 1)
      obtain ⟨a', ha', h2⟩ := hsplit (h1 b hb.1 hb.2)
      have hs : ∀ a ∈ ([] ++ [b] : List Ordinal.{0}), Ok a := by simpa using hb.1
      obtain ⟨p, h3, -, -, h4⟩ := limit_point hs (hL _ fun a ha => (hs a ha).1) (hunb a' ha') (hunb a' ha') hC.1 hC.1
        (fun c hc => h2 c hc.1 hc.2) (fun c hc => h2 c hc.1 hc.2)
      exact Set.disjoint_left.1 hB h3 h4
    · obtain ⟨a, ha, h1⟩ := hsplit h
      obtain ⟨p, h3, -, -, h4⟩ := limit_point (s := []) (by simp) (hL _ (by simp)) (hunb a ha) (hunb a ha)
        hC.compl.1 hC.compl.1 (fun c hc => h1 c hc.1 hc.2) (fun c hc => h1 c hc.1 hc.2)
      exact h3 (hA h4)

end Dimension

end SelectionDimension

end

section SpacePart

open Topology Uniformity Filter Set Ordinal Order SelectionDimension

namespace ZeroDimensionalGroup

theorem stronglyZeroDimensional_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    (hX : StronglyZeroDimensional X) : StronglyZeroDimensional Y := by
  intro A B hA hB hAB
  obtain ⟨C, hC, h1, h2⟩ := hX (h ⁻¹' A) (h ⁻¹' B) (hA.preimage h.continuous) (hB.preimage h.continuous)
    (hAB.preimage h)
  refine ⟨h.symm ⁻¹' C, hC.preimage h.symm.continuous, fun y hy => h1 (by simpa using hy), ?_⟩
  rw [Set.disjoint_left]
  intro y hy hyB
  exact Set.disjoint_left.1 h2 hy (by simpa using hyB)

/-- the properties of a uniform space can be moved to another set of the same size -/
theorem transport {X : Type*} {Y : Type*} [UniformSpace X] (e : Y ≃ X) (h0 : T0Space X) (h1 : (𝓤 X).IsCountablyGenerated)
    (h2 : CompleteSpace X) (h3 : ∀ s ∈ 𝓤 X, ∃ t ∈ 𝓤 X, IsClopen t ∧ t ⊆ s) (h4 : ¬ StronglyZeroDimensional X) :
    ∃ _ : UniformSpace Y, T0Space Y ∧ (𝓤 Y).IsCountablyGenerated ∧ CompleteSpace Y ∧
      (∀ s ∈ 𝓤 Y, ∃ t ∈ 𝓤 Y, IsClopen t ∧ t ⊆ s) ∧ ¬ StronglyZeroDimensional Y := by
  let u : UniformSpace Y := UniformSpace.comap e inferInstance
  have he : IsUniformInducing e := ⟨rfl⟩
  let E : Y ≃ᵤ X := e.toUniformEquivOfIsUniformInducing he
  have hc : Continuous (Prod.map e e) := he.uniformContinuous.continuous.prodMap he.uniformContinuous.continuous
  refine ⟨u, E.toHomeomorph.isEmbedding.t0Space, he.comap_uniformity ▸ inferInstance, E.completeSpace_iff.2 h2, fun s hs => ?_,
    fun h => h4 (stronglyZeroDimensional_homeomorph E.toHomeomorph h)⟩
  rw [← he.comap_uniformity] at hs
  obtain ⟨t, ht, hts⟩ := hs
  obtain ⟨t', ht', h5, h6⟩ := h3 t ht
  exact ⟨Prod.map e e ⁻¹' t', he.uniformContinuous ht', h5.preimage hc, (preimage_mono h6).trans hts⟩

/-- **Theorem.** There is a complete uniform space with a countable base of entourages that are open and closed in the square,
which is not strongly zero-dimensional. -/
theorem exists_space : ∃ (X : Type) (_ : UniformSpace X), T0Space X ∧ (𝓤 X).IsCountablyGenerated ∧ CompleteSpace X ∧
    (∀ s ∈ 𝓤 X, ∃ t ∈ 𝓤 X, IsClopen t ∧ t ⊆ s) ∧ ¬ StronglyZeroDimensional X := by
  obtain ⟨L₀, h1, h2⟩ := exists_disjoint_stat
  let L : List Ordinal.{0} → Set Ordinal.{0} := fun u => {g | g ∈ L₀ u ∧ IsSuccLimit g ∧ g < ω₁}
  have hdisj : ∀ u v g, g ∈ L u → g ∈ L v → u = v := fun u v g hu hv => h1 u v g hu.1 hv.1
  have hstat : ∀ u : List Ordinal.{0}, (∀ a ∈ u, a < ω₁) → Stat (L u) := fun u hu =>
    (h2 u hu).mono fun g h3 h4 h5 => ⟨h3, h4, h5⟩
  have hsmall : Small.{0} (space L) := by
    have : Small.{0} (Iio (ω₁ : Ordinal.{0})) := inferInstance
    exact small_of_injective (β := ℕ → Iio (ω₁ : Ordinal.{0})) (f := fun x i => ⟨x.1 i, x.2.1 i⟩) fun x y h =>
      Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  have h4 : ¬ StronglyZeroDimensional (space L) := by
    intro h
    obtain ⟨A, B, hA, hB, hAB, h3⟩ := not_separated hstat
    exact h3 (h A B hA hB hAB)
  have h0 : T0Space (space L) := inferInstance
  obtain ⟨u, hu, hcg, hcomp, hcl⟩ := exists_clopen_uniformity hdisj
  rw [← hu] at h4 h0 hcl
  exact ⟨Shrink.{0} (space L), @transport _ _ u (equivShrink _).symm h0 hcg hcomp hcl h4⟩

end ZeroDimensionalGroup

end SpacePart

/-! ## The results -/

namespace GraevZeroDim

open Uniformity Topology

/-- **Theorem 2.** Every Hausdorff uniformity with a countable base of sets that are clopen in `X × X` comes from a metric with
distances at most `1` for which the free group with the topology of the Graev norm has a base of clopen sets. -/
theorem exists_metric_zeroDimensional {X : Type*} [u : UniformSpace X] [T0Space X] [(𝓤 X).IsCountablyGenerated]
    (hW : ∀ s ∈ 𝓤 X, ∃ t ∈ 𝓤 X, IsClopen t ∧ t ⊆ s) :
    ∃ m : MetricSpace X, m.toUniformSpace = u ∧ (∀ x y : X, @dist X m.toDist x y ≤ 1) ∧
      @ZeroDimensionalSpace (FreeGroup X) (@freeTopology X m) := by
  obtain ⟨m, rfl, h1, h2⟩ := exists_metric_separated hW
  exact ⟨m, rfl, h1, (zeroDimensional_free_iff h1).2 ⟨3, h2⟩⟩

/-- **Theorem 3.** There is a complete metric space `Y` that is not strongly zero-dimensional, such that the free group of `Y`
with the topology of the Graev norm has a base of clopen sets. -/
theorem exists_complete : ∃ (Y : Type) (_ : MetricSpace Y), CompleteSpace Y ∧ ¬ StronglyZeroDimensional Y ∧
    (∀ x y : Y, dist x y ≤ 1) ∧ @ZeroDimensionalSpace (FreeGroup Y) (freeTopology Y) := by
  obtain ⟨X, u, h0, h1, h2, h3, h4⟩ := ZeroDimensionalGroup.exists_space
  obtain ⟨m, rfl, h5, h6⟩ := exists_metric_zeroDimensional h3
  exact ⟨X, m, h2, h4, h5, h6⟩

end GraevZeroDim

/-! ## The free Abelian group with the Graev norm

This part is taken from https://github.com/m5991/graev-metric-not-zero-dimensional (Apache License 2.0). -/

section AbelianPart

open Topology Filter Set

namespace GraevZeroDim

section Norm

variable {Y : Type*}

/-- the sum of the elements `x - y` of the free Abelian group for the pairs `(x, y)` of `L` -/
noncomputable def total (L : Multiset (Y × Y)) : Y →₀ ℤ :=
  (L.map fun p => (Finsupp.single p.1 1 - Finsupp.single p.2 1 : Y →₀ ℤ)).sum

theorem total_cons (p : Y × Y) (L : Multiset (Y × Y)) :
    total (p ::ₘ L) = (Finsupp.single p.1 1 - Finsupp.single p.2 1) + total L := by simp [total]

theorem total_add (L M : Multiset (Y × Y)) : total (L + M) = total L + total M := by simp [total]

theorem total_swap (L : Multiset (Y × Y)) : total (L.map Prod.swap) = - total L := by
  induction L using Multiset.induction_on with
  | empty => simp [total]
  | cons p L ih =>
    rw [Multiset.map_cons, total_cons, total_cons, ih, Prod.fst_swap, Prod.snd_swap]
    abel

variable [MetricSpace Y]

/-- the sum of the distances of the pairs of `L` -/
noncomputable def cost (L : Multiset (Y × Y)) : ℝ := (L.map fun p => dist p.1 p.2).sum

theorem cost_cons (p : Y × Y) (L : Multiset (Y × Y)) : cost (p ::ₘ L) = dist p.1 p.2 + cost L := by simp [cost]

theorem cost_add (L M : Multiset (Y × Y)) : cost (L + M) = cost L + cost M := by simp [cost]

theorem cost_swap (L : Multiset (Y × Y)) : cost (L.map Prod.swap) = cost L := by
  rw [cost, cost, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun p _ => dist_comm _ _)

theorem cost_nonneg (L : Multiset (Y × Y)) : 0 ≤ cost L := by
  refine Multiset.sum_nonneg fun r hr => ?_
  obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hr
  exact dist_nonneg

/-- the costs of the representations of `g`, and the number `1` -/
def costs (g : Y →₀ ℤ) : Set ℝ := {r | r = 1 ∨ ∃ L, total L = g ∧ cost L = r}

theorem costs_nonempty (g : Y →₀ ℤ) : (costs g).Nonempty := ⟨1, Or.inl rfl⟩

theorem costs_nonneg {g : Y →₀ ℤ} {r : ℝ} (hr : r ∈ costs g) : 0 ≤ r := by
  rcases hr with rfl | ⟨L, -, rfl⟩
  · exact zero_le_one
  · exact cost_nonneg L

/-- the Graev norm that belongs to the metric of `Y`, cut off at `1` -/
noncomputable def gnorm (g : Y →₀ ℤ) : ℝ := sInf (costs g)

theorem gnorm_nonneg (g : Y →₀ ℤ) : 0 ≤ gnorm g := le_csInf (costs_nonempty g) fun _ => costs_nonneg

theorem gnorm_le {g : Y →₀ ℤ} {r : ℝ} (hr : r ∈ costs g) : gnorm g ≤ r := csInf_le ⟨0, fun _ => costs_nonneg⟩ hr

theorem gnorm_le_cost (L : Multiset (Y × Y)) : gnorm (total L) ≤ cost L := gnorm_le (Or.inr ⟨L, rfl, rfl⟩)

theorem gnorm_zero : gnorm (0 : Y →₀ ℤ) = 0 :=
  le_antisymm (by simpa [total, cost] using gnorm_le_cost (0 : Multiset (Y × Y))) (gnorm_nonneg 0)

theorem gnorm_neg_le (g : Y →₀ ℤ) : gnorm (-g) ≤ gnorm g := by
  refine le_csInf (costs_nonempty g) ?_
  rintro r (rfl | ⟨L, rfl, rfl⟩)
  · exact gnorm_le (Or.inl rfl)
  · exact gnorm_le (Or.inr ⟨L.map Prod.swap, total_swap L, cost_swap L⟩)

theorem gnorm_add (f g : Y →₀ ℤ) : gnorm (f + g) ≤ gnorm f + gnorm g := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨r, hr, h1⟩ := exists_lt_of_csInf_lt (costs_nonempty f) (lt_add_of_pos_right (gnorm f) (half_pos hε))
  obtain ⟨s, hs, h2⟩ := exists_lt_of_csInf_lt (costs_nonempty g) (lt_add_of_pos_right (gnorm g) (half_pos hε))
  have h3 : gnorm (f + g) ≤ r + s := by
    have hr0 := costs_nonneg hr
    have hs0 := costs_nonneg hs
    have h4 : gnorm (f + g) ≤ 1 := gnorm_le (Or.inl rfl)
    rcases hr with rfl | ⟨L, rfl, rfl⟩
    · linarith
    · rcases hs with rfl | ⟨M, rfl, rfl⟩
      · linarith
      · exact gnorm_le (Or.inr ⟨L + M, total_add L M, cost_add L M⟩)
  linarith

/-- the homomorphism to the real numbers that extends `φ` -/
noncomputable def ext {Y : Type*} (φ : Y → ℝ) : (Y →₀ ℤ) →+ ℝ := Finsupp.liftAddHom fun x => (zmultiplesHom ℝ) (φ x)

theorem ext_single {Y : Type*} (φ : Y → ℝ) (x : Y) : ext φ (Finsupp.single x 1) = φ x := by simp [ext]

theorem le_gnorm {φ : Y → ℝ} (hφ : ∀ x y, φ x - φ y ≤ dist x y) (g : Y →₀ ℤ) : min 1 (ext φ g) ≤ gnorm g := by
  have h1 : ∀ L : Multiset (Y × Y), ext φ (total L) ≤ cost L := by
    intro L
    induction L using Multiset.induction_on with
    | empty => simp [total, cost]
    | cons p L ih =>
      rw [total_cons, map_add, map_sub, ext_single, ext_single, cost_cons]
      exact add_le_add (hφ _ _) ih
  refine le_csInf (costs_nonempty g) ?_
  rintro r (rfl | ⟨L, rfl, rfl⟩)
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (h1 L)

theorem gnorm_nsmul_le (x y : Y) (n : ℕ) : gnorm (n • (Finsupp.single x 1 - Finsupp.single y 1 : Y →₀ ℤ)) ≤ n * dist x y := by
  refine gnorm_le (Or.inr ⟨Multiset.replicate n (x, y), ?_, ?_⟩)
  · rw [total, Multiset.map_replicate, Multiset.sum_replicate]
  · rw [cost, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]

theorem le_gnorm_nsmul (x y : Y) (n : ℕ) :
    min 1 (n * dist x y) ≤ gnorm (n • (Finsupp.single x 1 - Finsupp.single y 1 : Y →₀ ℤ)) := by
  have h1 := le_gnorm (φ := fun z => dist z y) (fun u v => by linarith [dist_triangle u v y])
    (n • (Finsupp.single x 1 - Finsupp.single y 1))
  rwa [map_nsmul, map_sub, ext_single, ext_single, dist_self, sub_zero, nsmul_eq_mul] at h1

theorem eq_zero_of_gnorm {g : Y →₀ ℤ} (hg : gnorm g = 0) : g = 0 := by
  classical
  by_contra hne
  obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 hne
  rw [Finsupp.zero_apply] at hx
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ z ∈ g.support.erase x, δ ≤ dist z x := by
    rcases (g.support.erase x).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨z, hz, h1⟩ := (g.support.erase x).exists_min_image (fun z => dist z x) h
      exact ⟨dist z x, dist_pos.2 (Finset.ne_of_mem_erase hz), h1⟩
  have h1 : ∀ s : ℝ, |s| ≤ 1 → ∀ u v, s * max 0 (δ - dist u x) - s * max 0 (δ - dist v x) ≤ dist u v := by
    intro s hs u v
    have h2 : |max 0 (δ - dist u x) - max 0 (δ - dist v x)| ≤ dist u v := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero]
      refine max_le dist_nonneg (abs_le.2 ⟨?_, ?_⟩)
      · linarith [dist_triangle u v x]
      · linarith [dist_triangle v u x, dist_comm u v]
    calc s * max 0 (δ - dist u x) - s * max 0 (δ - dist v x) = s * (max 0 (δ - dist u x) - max 0 (δ - dist v x)) := by ring
      _ ≤ |s * (max 0 (δ - dist u x) - max 0 (δ - dist v x))| := le_abs_self _
      _ = |s| * |max 0 (δ - dist u x) - max 0 (δ - dist v x)| := abs_mul _ _
      _ ≤ 1 * dist u v := mul_le_mul hs h2 (abs_nonneg _) zero_le_one
      _ = dist u v := one_mul _
  have h2 : ∀ s : ℝ, ext (fun z => s * max 0 (δ - dist z x)) g = g x * (s * δ) := by
    intro s
    rw [ext, Finsupp.liftAddHom_apply, Finsupp.sum, Finset.sum_eq_single x]
    · simp [max_eq_right hδ0.le]
    · intro z hz hzx
      have : δ - dist z x ≤ 0 := by linarith [hδ z (Finset.mem_erase.2 ⟨hzx, hz⟩)]
      simp [max_eq_left this]
    · intro h3
      simp [Finsupp.notMem_support_iff.1 h3]
  have h3 : 0 < |(g x : ℝ)| * δ := mul_pos (abs_pos.2 (Int.cast_ne_zero.2 hx)) hδ0
  have h4 : ∃ s : ℝ, |s| ≤ 1 ∧ (g x : ℝ) * (s * δ) = |(g x : ℝ)| * δ := by
    rcases abs_cases (g x : ℝ) with ⟨h5, -⟩ | ⟨h5, -⟩
    · exact ⟨1, by simp, by rw [h5]; ring⟩
    · exact ⟨-1, by simp, by rw [h5]; ring⟩
  obtain ⟨s, hs, h5⟩ := h4
  have h6 := le_gnorm (h1 s hs) g
  rw [h2, h5, hg] at h6
  exact absurd h6 (not_le.2 (lt_min one_pos h3))

variable (Y) in
/-- the Graev norm of the free Abelian group, cut off at `1` -/
noncomputable def graevNorm : AddGroupNorm (Y →₀ ℤ) where
  toFun := gnorm
  map_zero' := gnorm_zero
  add_le' := gnorm_add
  neg' g := le_antisymm (gnorm_neg_le g) (by simpa using gnorm_neg_le (-g))
  eq_zero_of_map_eq_zero' _ := eq_zero_of_gnorm

end Norm

end GraevZeroDim

end AbelianPart

/-! ## Multisets of signed letters with matchings (the Abelian case) -/

namespace GraevZeroDim

variable {A : Type*}

/-- `NullM κ w c`: the multiset `w` of signed letters has a complete matching in which every letter is matched with a letter of
the opposite sign, and the sum of the costs `κ a b` of the matched pairs is `c`. -/
inductive NullM (κ : A → A → ℝ) : Multiset (A × Bool) → ℝ → Prop
  | zero : NullM κ 0 0
  | pair {a b : A} {ε : Bool} {m : Multiset (A × Bool)} {c : ℝ} : NullM κ m c → NullM κ ((a, ε) ::ₘ (b, !ε) ::ₘ m) (c + κ a b)

/-- `DelM κ w s c`: the multiset `s` is obtained from `w` by removing a multiset of letters that is matched with cost `c`. -/
def DelM (κ : A → A → ℝ) (w s : Multiset (A × Bool)) (c : ℝ) : Prop := ∃ u, NullM κ u c ∧ w = s + u

/-- every two letters of opposite signs (at different places) have cost at least `a` -/
def SparseM (κ : A → A → ℝ) (a : ℝ) (w : Multiset (A × Bool)) : Prop :=
  ∀ x y ε v, w = (x, ε) ::ₘ (y, !ε) ::ₘ v → a ≤ κ x y

namespace NullM

variable {κ : A → A → ℝ}

theorem cast {w w' : Multiset (A × Bool)} {c c' : ℝ} (h : NullM κ w c) (hw : w = w') (hc : c = c') : NullM κ w' c' := by
  subst hw; subst hc; exact h

/-- a matched multiset is empty or it is a pair and a matched multiset -/
theorem dest {w : Multiset (A × Bool)} {c : ℝ} (h : NullM κ w c) :
    (w = 0 ∧ c = 0) ∨ ∃ a b ε m c', w = (a, ε) ::ₘ (b, !ε) ::ₘ m ∧ NullM κ m c' ∧ c = c' + κ a b := by
  cases h with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | pair h => exact Or.inr ⟨_, _, _, _, _, rfl, h, rfl⟩

theorem eq_zero {c : ℝ} (h : NullM κ 0 c) : c = 0 := by
  rcases h.dest with ⟨-, h⟩ | ⟨a, b, ε, m, c', h, -⟩
  · exact h
  · exact absurd h.symm (Multiset.cons_ne_zero)

theorem nonneg (hκ : ∀ a b, 0 ≤ κ a b) {w : Multiset (A × Bool)} {c : ℝ} (h : NullM κ w c) : 0 ≤ c := by
  induction h with
  | zero => exact le_rfl
  | pair _ ih => exact add_nonneg ih (hκ _ _)

theorem add {u v : Multiset (A × Bool)} {c d : ℝ} (hu : NullM κ u c) (hv : NullM κ v d) : NullM κ (u + v) (c + d) := by
  induction hu with
  | zero => exact hv.cast (by simp) (by simp)
  | @pair a b ε m c1 _ ih => exact (pair (a := a) (b := b) (ε := ε) ih).cast (by simp) (by ring)

theorem card_even {w : Multiset (A × Bool)} {c : ℝ} (h : NullM κ w c) : ∃ n, Multiset.card w = 2 * n := by
  induction h with
  | zero => exact ⟨0, rfl⟩
  | pair _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by simp [hn]; ring⟩

/-- a letter of a matched multiset and its partner -/
theorem pick {W : Multiset (A × Bool)} {c : ℝ} (h : NullM κ W c) : ∀ (l : A × Bool) (w : Multiset (A × Bool)), W = l ::ₘ w →
    ∃ b v c' k, w = (b, !l.2) ::ₘ v ∧ NullM κ v c' ∧ c = c' + k ∧ (k = κ l.1 b ∨ k = κ b l.1) := by
  induction h with
  | zero => exact fun l w h => absurd h.symm Multiset.cons_ne_zero
  | @pair a b ε m c h1 ih =>
    intro l w h
    rcases Multiset.cons_eq_cons.1 h with ⟨h2, h3⟩ | ⟨-, cs, h2, h3⟩
    · exact ⟨b, m, c, κ a b, by rw [← h2, ← h3], h1, rfl, Or.inl (by rw [← h2])⟩
    · rcases Multiset.cons_eq_cons.1 h2 with ⟨h4, h5⟩ | ⟨-, cs', h4, h5⟩
      · refine ⟨a, m, c, κ a b, ?_, h1, rfl, Or.inr (by rw [← h4])⟩
        rw [h3, ← h5, ← h4]
        simp
      · obtain ⟨b', v, c', k, h6, h7, h8, h9⟩ := ih l cs' h4
        refine ⟨b', (a, ε) ::ₘ (b, !ε) ::ₘ v, c' + κ a b, k, ?_, pair h7, by rw [h8]; ring, h9⟩
        rw [h3, h5, h6, Multiset.cons_swap (b, !ε), Multiset.cons_swap (a, ε)]

theorem mono {κ' : A → A → ℝ} {K θ : ℝ} (h : ∀ a b, κ' a b ≤ K * κ a b + θ) (hθ : 0 ≤ θ) {w : Multiset (A × Bool)} {c : ℝ}
    (hw : NullM κ w c) : ∃ c', c' ≤ K * c + θ * Multiset.card w ∧ NullM κ' w c' := by
  induction hw with
  | zero => exact ⟨0, by simp, zero⟩
  | @pair a b ε m c _ ih =>
    obtain ⟨c1, h1, h2⟩ := ih
    refine ⟨c1 + κ' a b, ?_, pair h2⟩
    have hl : (Multiset.card ((a, ε) ::ₘ (b, !ε) ::ₘ m) : ℝ) = Multiset.card m + 2 := by
      simp only [Multiset.card_cons]
      push_cast
      ring
    rw [hl]
    have e : K * (c + κ a b) + θ * ((Multiset.card m : ℝ) + 2) = (K * c + θ * Multiset.card m) + (K * κ a b + θ) + θ := by ring
    rw [e]
    linarith [h a b]

theorem cost_mem {P : ℝ → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y)) (hκ : ∀ a b, P (κ a b))
    {w : Multiset (A × Bool)} {c : ℝ} (h : NullM κ w c) : P c := by
  induction h with
  | zero => exact h0
  | pair _ ih => exact hadd _ _ ih (hκ _ _)

theorem map {B : Type*} (f : B → A) {w : Multiset (B × Bool)} {c : ℝ} (h : NullM (fun i j => κ (f i) (f j)) w c) :
    NullM κ (w.map (Prod.map f id)) c := by
  induction h with
  | zero => exact zero
  | @pair a b ε m c _ ih => exact (pair (a := f a) (b := f b) (ε := ε) ih).cast (by simp) rfl

end NullM

theorem map_eq_cons_M {B C : Type*} (f : B → C) {w : Multiset B} {b : C} {t : Multiset C} (h : w.map f = b ::ₘ t) :
    ∃ a w', w = a ::ₘ w' ∧ f a = b ∧ w'.map f = t := by
  classical
  obtain ⟨a, h1, h2, h3⟩ := (Multiset.map_eq_cons f w t b).2 h
  exact ⟨a, w.erase a, (Multiset.cons_erase h1).symm, h2, h3⟩

theorem map_eq_add_M {B C : Type*} (f : B → C) (t₂ : Multiset C) : ∀ (w : Multiset B) (t₁ : Multiset C), w.map f = t₁ + t₂ →
    ∃ s₁ s₂, w = s₁ + s₂ ∧ s₁.map f = t₁ ∧ s₂.map f = t₂ := by
  induction t₂ using Multiset.induction_on with
  | empty => exact fun w t₁ h => ⟨w, 0, by simp, by simpa using h, rfl⟩
  | cons b t₂ ih =>
    intro w t₁ h
    rw [Multiset.add_cons] at h
    obtain ⟨a, w', h1, h2, h3⟩ := map_eq_cons_M f h
    obtain ⟨s₁, s₂, h4, h5, h6⟩ := ih w' t₁ h3
    exact ⟨s₁, a ::ₘ s₂, by rw [h1, h4, Multiset.add_cons], h5, by rw [Multiset.map_cons, h2, h6]⟩

namespace NullM

variable {κ : A → A → ℝ}

theorem of_map {B : Type*} (f : B → A) {W : Multiset (A × Bool)} {c : ℝ} (h : NullM κ W c) :
    ∀ w : Multiset (B × Bool), w.map (Prod.map f id) = W → NullM (fun i j => κ (f i) (f j)) w c := by
  induction h with
  | zero =>
    intro w hw
    rw [Multiset.map_eq_zero.1 hw]
    exact zero
  | @pair a b ε m c _ ih =>
    intro w hw
    obtain ⟨l1, w1, h1, h2, h3⟩ := map_eq_cons_M _ hw
    obtain ⟨l2, w2, h4, h5, h6⟩ := map_eq_cons_M _ h3
    have h7 : f l1.1 = a ∧ l1.2 = ε := by simpa [Prod.map, Prod.ext_iff] using h2
    have h8 : f l2.1 = b ∧ l2.2 = !ε := by simpa [Prod.map, Prod.ext_iff] using h5
    have h9 : NullM (fun i j => κ (f i) (f j)) ((l1.1, ε) ::ₘ (l2.1, !ε) ::ₘ w2) (c + κ (f l1.1) (f l2.1)) := pair (ih w2 h6)
    refine h9.cast ?_ (by rw [h7.1, h8.1])
    have e1 : (l1.1, ε) = l1 := Prod.ext rfl h7.2.symm
    have e2 : (l2.1, !ε) = l2 := Prod.ext rfl h8.2.symm
    rw [h1, h4, e1, e2]

/-- An exact pair `x`, `-x` can be removed from a matched multiset. -/
theorem cancel (hκ : ∀ a b, 0 ≤ κ a b) (hs : ∀ a b, κ a b = κ b a) (ht : ∀ a b c, κ a c ≤ κ a b + κ b c)
    {w : Multiset (A × Bool)} {a : A} {ε : Bool} {c : ℝ} (h : NullM κ ((a, ε) ::ₘ (a, !ε) ::ₘ w) c) :
    ∃ c', c' ≤ c ∧ NullM κ w c' := by
  obtain ⟨b, v, c1, k, h1, h2, h3, h4⟩ := h.pick (a, ε) _ rfl
  have hk : k = κ a b := by
    rcases h4 with h4 | h4
    · exact h4
    · rw [h4, hs]
  rcases Multiset.cons_eq_cons.1 h1 with ⟨-, h5⟩ | ⟨-, cs, h5, h6⟩
  · exact ⟨c1, by rw [h3, hk]; linarith [hκ a b], h5 ▸ h2⟩
  · obtain ⟨d, v2, c2, k2, h7, h8, h9, h10⟩ := h2.pick (a, !ε) cs h6
    have hk2 : k2 = κ a d := by
      rcases h10 with h10 | h10
      · exact h10
      · rw [h10, hs]
    have h11 : NullM κ ((b, !ε) ::ₘ (d, !(!ε)) ::ₘ v2) (c2 + κ b d) := pair h8
    refine ⟨c2 + κ b d, ?_, h11.cast (by rw [h5, h7]) rfl⟩
    have h12 := ht b a d
    rw [hs b a] at h12
    rw [h3, h9, hk, hk2]
    linarith

/-- An exact pair `x`, `-x` can be inserted. -/
theorem insert (h0 : ∀ a, κ a a = 0) {w : Multiset (A × Bool)} {c : ℝ} (h : NullM κ w c) (a : A) (ε : Bool) :
    NullM κ ((a, ε) ::ₘ (a, !ε) ::ₘ w) c :=
  (pair (a := a) (b := a) (ε := ε) h).cast rfl (by rw [h0]; simp)

end NullM

namespace DelM

variable {κ : A → A → ℝ}

theorem refl (w : Multiset (A × Bool)) : DelM κ w w 0 := ⟨0, NullM.zero, by simp⟩

theorem nonneg (hκ : ∀ a b, 0 ≤ κ a b) {w s : Multiset (A × Bool)} {c : ℝ} (h : DelM κ w s c) : 0 ≤ c := by
  obtain ⟨u, h1, -⟩ := h
  exact h1.nonneg hκ

theorem card_le {w s : Multiset (A × Bool)} {c : ℝ} (h : DelM κ w s c) : Multiset.card s ≤ Multiset.card w := by
  obtain ⟨u, -, rfl⟩ := h
  simp

theorem eq_of_card {w s : Multiset (A × Bool)} {c : ℝ} (h : DelM κ w s c) (hl : Multiset.card w ≤ Multiset.card s) : s = w := by
  obtain ⟨u, -, rfl⟩ := h
  have h1 : Multiset.card u = 0 := by
    rw [Multiset.card_add] at hl
    omega
  rw [Multiset.card_eq_zero.1 h1, add_zero]

theorem cons {w s : Multiset (A × Bool)} {c : ℝ} (h : DelM κ w s c) (l : A × Bool) : DelM κ (l ::ₘ w) (l ::ₘ s) c := by
  obtain ⟨u, h1, rfl⟩ := h
  exact ⟨u, h1, by simp⟩

theorem mono {κ' : A → A → ℝ} {K θ : ℝ} (h : ∀ a b, κ' a b ≤ K * κ a b + θ) (hθ : 0 ≤ θ) {w s : Multiset (A × Bool)} {c : ℝ}
    (hw : DelM κ w s c) : ∃ c', c' ≤ K * c + θ * Multiset.card w ∧ DelM κ' w s c' := by
  obtain ⟨u, h1, rfl⟩ := hw
  obtain ⟨c', h2, h3⟩ := h1.mono h hθ
  refine ⟨c', h2.trans ?_, u, h3, rfl⟩
  have h4 : (Multiset.card u : ℝ) ≤ Multiset.card (s + u) := by
    rw [Multiset.card_add]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (Multiset.card s)]
  linarith [mul_le_mul_of_nonneg_left h4 hθ]

theorem cost_mem {P : ℝ → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y)) (hκ : ∀ a b, P (κ a b))
    {w s : Multiset (A × Bool)} {c : ℝ} (h : DelM κ w s c) : P c := by
  obtain ⟨u, h1, -⟩ := h
  exact h1.cost_mem h0 hadd hκ

theorem map {B : Type*} (f : B → A) {w s : Multiset (B × Bool)} {c : ℝ} (h : DelM (fun i j => κ (f i) (f j)) w s c) :
    DelM κ (w.map (Prod.map f id)) (s.map (Prod.map f id)) c := by
  obtain ⟨u, h1, rfl⟩ := h
  exact ⟨_, h1.map f, Multiset.map_add _ _ _⟩

theorem of_map {B : Type*} (f : B → A) {W S : Multiset (A × Bool)} {c : ℝ} (h : DelM κ W S c) (w : Multiset (B × Bool))
    (hw : w.map (Prod.map f id) = W) : ∃ s, s.map (Prod.map f id) = S ∧ DelM (fun i j => κ (f i) (f j)) w s c := by
  obtain ⟨u, h1, rfl⟩ := h
  obtain ⟨s₁, s₂, h2, h3, h4⟩ := map_eq_add_M _ u w S hw
  exact ⟨s₁, h3, s₂, h1.of_map f s₂ h4, h2⟩

/-- Nothing can be removed with a small cost from a multiset in which letters of opposite signs are far from each other. -/
theorem eq_of_sparse (hκ : ∀ a b, 0 ≤ κ a b) {a : ℝ} {w s : Multiset (A × Bool)} {c : ℝ} (h : DelM κ w s c) (hw : SparseM κ a w)
    (hc : c < a) : s = w := by
  obtain ⟨u, h1, rfl⟩ := h
  rcases h1.dest with ⟨h2, -⟩ | ⟨x, y, ε, m, c', h2, h3, h4⟩
  · rw [h2, add_zero]
  · have h5 := hw x y ε (s + m) (by rw [h2]; simp)
    linarith [h3.nonneg hκ]

end DelM

end GraevZeroDim

/-! ## Matched multisets and the Graev norm of the free Abelian group -/

namespace GraevZeroDim

variable {Y : Type*}

/-- the element `x` or `-x` of the free Abelian group that belongs to a signed letter -/
noncomputable def letM (l : Y × Bool) : Y →₀ ℤ := if l.2 then Finsupp.single l.1 1 else -Finsupp.single l.1 1

/-- the element of the free Abelian group that belongs to a multiset of signed letters -/
noncomputable def eltM (w : Multiset (Y × Bool)) : Y →₀ ℤ := (w.map letM).sum

/-- the multiset with the opposite signs -/
def flipM (w : Multiset (Y × Bool)) : Multiset (Y × Bool) := w.map fun l => (l.1, !l.2)

theorem eltM_zero : eltM (0 : Multiset (Y × Bool)) = 0 := by simp [eltM]

theorem eltM_cons (l : Y × Bool) (w : Multiset (Y × Bool)) : eltM (l ::ₘ w) = letM l + eltM w := by simp [eltM]

theorem eltM_add (u v : Multiset (Y × Bool)) : eltM (u + v) = eltM u + eltM v := by simp [eltM]

theorem letM_not (a : Y) (ε : Bool) : letM (a, !ε) = -letM (a, ε) := by
  cases ε <;> simp [letM]

theorem eltM_pair (a : Y) (ε : Bool) (w : Multiset (Y × Bool)) : eltM ((a, ε) ::ₘ (a, !ε) ::ₘ w) = eltM w := by
  rw [eltM_cons, eltM_cons, letM_not]
  abel

theorem flipM_cons (l : Y × Bool) (w : Multiset (Y × Bool)) : flipM (l ::ₘ w) = (l.1, !l.2) ::ₘ flipM w := by simp [flipM]

theorem eltM_flipM (w : Multiset (Y × Bool)) : eltM (flipM w) = -eltM w := by
  induction w using Multiset.induction_on with
  | empty => simp [flipM, eltM]
  | cons l w ih =>
    rw [flipM_cons, eltM_cons, eltM_cons, ih, letM_not]
    abel

variable [MetricSpace Y]

theorem gnorm_neg (g : Y →₀ ℤ) : gnorm (-g) = gnorm g :=
  le_antisymm (gnorm_neg_le g) (by simpa using gnorm_neg_le (-g))

theorem gnorm_pair (a b : Y) (ε : Bool) : gnorm (letM (a, ε) + letM (b, !ε)) ≤ dist a b := by
  cases ε with
  | true =>
    have h := gnorm_le_cost ({(a, b)} : Multiset (Y × Y))
    simpa [total, cost, letM, sub_eq_add_neg] using h
  | false =>
    have h := gnorm_le_cost ({(b, a)} : Multiset (Y × Y))
    simpa [total, cost, letM, sub_eq_add_neg, add_comm, dist_comm] using h

/-- The Graev norm of a matched multiset is at most the cost of the matching. -/
theorem NullM.gnorm_le {κ : Y → Y → ℝ} (hκ : ∀ x y, dist x y ≤ κ x y) {w : Multiset (Y × Bool)} {c : ℝ} (h : NullM κ w c) :
    gnorm (eltM w) ≤ c := by
  induction h with
  | zero => rw [eltM_zero, gnorm_zero]
  | @pair a b ε m c _ ih =>
    have h1 : eltM ((a, ε) ::ₘ (b, !ε) ::ₘ m) = (letM (a, ε) + letM (b, !ε)) + eltM m := by
      rw [eltM_cons, eltM_cons]
      abel
    rw [h1]
    linarith [gnorm_add (letM (a, ε) + letM (b, !ε)) (eltM m), gnorm_pair a b ε, hκ a b]

/-- A deletion moves the element of the group by at most its cost. -/
theorem DelM.gnorm_le {κ : Y → Y → ℝ} (hκ : ∀ x y, dist x y ≤ κ x y) {w s : Multiset (Y × Bool)} {c : ℝ} (h : DelM κ w s c) :
    gnorm (eltM w - eltM s) ≤ c := by
  obtain ⟨u, h1, rfl⟩ := h
  rw [eltM_add, add_sub_cancel_left]
  exact h1.gnorm_le hκ

omit [MetricSpace Y] in
theorem eltM_apply_nonpos {x : Y} : ∀ z : Multiset (Y × Bool), (x, true) ∉ z → eltM z x ≤ 0 := by
  classical
  intro z
  induction z using Multiset.induction_on with
  | empty => exact fun _ => by simp [eltM_zero]
  | cons l z ih =>
    intro h
    rw [Multiset.mem_cons, not_or] at h
    have h1 := ih h.2
    have h2 : letM l x ≤ 0 := by
      obtain ⟨y, b⟩ := l
      cases b with
      | true =>
        have h3 : y ≠ x := fun e => h.1 (by rw [e])
        simp [letM, h3]
      | false => by_cases e : y = x <;> simp [letM, e]
    rw [eltM_cons, Finsupp.add_apply]
    linarith

omit [MetricSpace Y] in
theorem eltM_apply_nonneg {x : Y} : ∀ z : Multiset (Y × Bool), (x, false) ∉ z → 0 ≤ eltM z x := by
  classical
  intro z
  induction z using Multiset.induction_on with
  | empty => exact fun _ => by simp [eltM_zero]
  | cons l z ih =>
    intro h
    rw [Multiset.mem_cons, not_or] at h
    have h1 := ih h.2
    have h2 : 0 ≤ letM l x := by
      obtain ⟨y, b⟩ := l
      cases b with
      | false =>
        have h3 : y ≠ x := fun e => h.1 (by rw [e])
        simp [letM, h3]
      | true => by_cases e : y = x <;> simp [letM, e]
    rw [eltM_cons, Finsupp.add_apply]
    linarith

omit [MetricSpace Y] in
/-- A nonempty multiset with the element `0` contains an exact pair `x`, `-x`. -/
theorem exists_pair_of_eltM {z : Multiset (Y × Bool)} (h : eltM z = 0) (hz : z ≠ 0) :
    ∃ x ε z', z = (x, ε) ::ₘ (x, !ε) ::ₘ z' := by
  obtain ⟨⟨x, ε⟩, hl⟩ := Multiset.exists_mem_of_ne_zero hz
  obtain ⟨z₁, rfl⟩ := Multiset.exists_cons_of_mem hl
  have h1 : letM (x, ε) x + eltM z₁ x = 0 := by
    rw [← Finsupp.add_apply, ← eltM_cons, h, Finsupp.zero_apply]
  have h2 : (x, !ε) ∈ z₁ := by
    by_contra hcon
    cases ε with
    | true =>
      have h3 := eltM_apply_nonneg z₁ hcon
      simp [letM] at h1
      omega
    | false =>
      have h3 := eltM_apply_nonpos z₁ hcon
      simp [letM] at h1
      omega
  obtain ⟨z₂, rfl⟩ := Multiset.exists_cons_of_mem h2
  exact ⟨x, ε, z₂, rfl⟩

/-- A part with the element `0` can be removed from a matched multiset. -/
theorem NullM.cancel_all : ∀ (n : ℕ) (z u : Multiset (Y × Bool)) (c : ℝ), Multiset.card z ≤ n → eltM z = 0 →
    NullM (fun x y : Y => dist x y) (z + u) c → ∃ c', c' ≤ c ∧ NullM (fun x y : Y => dist x y) u c' := by
  intro n
  induction n with
  | zero =>
    intro z u c hn _ h
    rw [Multiset.card_eq_zero.1 (Nat.le_zero.1 hn), zero_add] at h
    exact ⟨c, le_rfl, h⟩
  | succ n ih =>
    intro z u c hn hz h
    by_cases h0 : z = 0
    · rw [h0, zero_add] at h
      exact ⟨c, le_rfl, h⟩
    · obtain ⟨x, ε, z', rfl⟩ := exists_pair_of_eltM hz h0
      rw [eltM_pair] at hz
      rw [Multiset.cons_add, Multiset.cons_add] at h
      obtain ⟨c1, h1, h2⟩ := NullM.cancel (κ := fun x y : Y => dist x y) (fun a b => dist_nonneg) (fun a b => dist_comm a b)
        (fun a b c => dist_triangle a b c) h
      obtain ⟨c2, h3, h4⟩ := ih z' u c1 (by simp only [Multiset.card_cons] at hn; omega) hz h2
      exact ⟨c2, h3.trans h1, h4⟩

theorem NullM.add_flipM {u : Multiset (Y × Bool)} {c : ℝ} (h : NullM (fun x y : Y => dist x y) u c) (w : Multiset (Y × Bool)) :
    NullM (fun x y : Y => dist x y) ((w + flipM w) + u) c := by
  induction w using Multiset.induction_on with
  | empty => exact h.cast (by simp [flipM]) rfl
  | cons l w ih =>
    refine (NullM.insert (κ := fun x y : Y => dist x y) (fun a => dist_self a) ih l.1 l.2).cast ?_ rfl
    rw [flipM_cons, Multiset.cons_add, Multiset.add_cons, Multiset.cons_add, Multiset.cons_add]

theorem exists_nullM_word (L : Multiset (Y × Y)) :
    ∃ W : Multiset (Y × Bool), eltM W = total L ∧ NullM (fun x y : Y => dist x y) W (cost L) := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨0, by simp [eltM_zero, total], by simpa [cost] using NullM.zero⟩
  | cons p L ih =>
    obtain ⟨W, h1, h2⟩ := ih
    refine ⟨(p.1, true) ::ₘ (p.2, !true) ::ₘ W, ?_, (NullM.pair h2).cast rfl (by rw [cost_cons]; ring)⟩
    rw [eltM_cons, eltM_cons, h1, total_cons]
    simp [letM, sub_eq_add_neg, add_assoc]

/-- **The matching fact.** If the Graev norm of the element of a multiset is less than `t ≤ 1`, then the multiset has a complete
matching of cost less than `t`. -/
theorem exists_nullM {w : Multiset (Y × Bool)} {t : ℝ} (ht : t ≤ 1) (h : gnorm (eltM w) < t) :
    ∃ c, c < t ∧ NullM (fun x y : Y => dist x y) w c := by
  obtain ⟨r, hr, h1⟩ := exists_lt_of_csInf_lt (costs_nonempty (eltM w)) h
  rcases hr with rfl | ⟨L, h2, rfl⟩
  · linarith
  · obtain ⟨W, h3, h4⟩ := exists_nullM_word L
    have h5 := h4.add_flipM w
    have h6 : (w + flipM w) + W = (flipM w + W) + w := by abel
    rw [h6] at h5
    obtain ⟨c', h7, h8⟩ := NullM.cancel_all _ (flipM w + W) w _ le_rfl (by rw [eltM_add, eltM_flipM, h3, h2]; abel) h5
    exact ⟨c', h7.trans_lt h1, h8⟩

/-- **The small-distance lemma**, for matched multisets. -/
theorem small_distM {a : ℝ} (P : Multiset (Y × Bool)) : ∀ (W : Multiset (Y × Bool)) (c : ℝ),
    SparseM (fun x y : Y => dist x y) a P → NullM (fun x y : Y => dist x y) (flipM P + W) c → c < a →
      ∃ S c1 c2, DelM (fun x y : Y => dist x y) W S c1 ∧ Multiset.Rel (fun s p => s.2 = p.2 ∧ dist s.1 p.1 ≤ c2) S P ∧
        0 ≤ c2 ∧ c1 + c2 ≤ c := by
  induction P using Multiset.induction_on with
  | empty =>
    intro W c _ h _
    exact ⟨0, c, 0, ⟨W, h.cast (by simp [flipM]) rfl, by simp⟩, Multiset.Rel.zero, le_rfl, by simp⟩
  | cons p P₀ ih =>
    intro W c hP h hc
    have hd : ∀ x y : Y, 0 ≤ (fun x y : Y => dist x y) x y := fun x y => dist_nonneg
    obtain ⟨b, v, c', k, h2, h3, h4, h5⟩ := h.pick (p.1, !p.2) (flipM P₀ + W) (by rw [flipM_cons, Multiset.cons_add])
    simp only [Bool.not_not] at h2
    have hk : k = dist b p.1 := by
      rcases h5 with h5 | h5
      · rw [h5]
        exact dist_comm _ _
      · exact h5
    have hc' := h3.nonneg hd
    have hk0 : 0 ≤ dist b p.1 := dist_nonneg
    have hP₀ : SparseM (fun x y : Y => dist x y) a P₀ := fun x y ε v h6 =>
      hP x y ε (p ::ₘ v) (by rw [h6, Multiset.cons_swap p, Multiset.cons_swap p])
    have hmem : (b, p.2) ∈ flipM P₀ + W := by
      rw [h2]
      exact Multiset.mem_cons_self _ _
    rcases Multiset.mem_add.1 hmem with hm | hm
    · exfalso
      obtain ⟨l, hl, hl2⟩ := Multiset.mem_map.1 hm
      obtain ⟨v0, hv0⟩ := Multiset.exists_cons_of_mem hl
      have h6 := Prod.ext_iff.1 hl2
      simp only at h6
      have e : l = (b, !p.2) := Prod.ext h6.1 (by rw [← h6.2]; simp)
      have h7 : a ≤ dist p.1 b := hP p.1 b p.2 v0 (by rw [hv0, e])
      rw [dist_comm] at h7
      linarith
    · obtain ⟨W', rfl⟩ := Multiset.exists_cons_of_mem hm
      rw [Multiset.add_cons, Multiset.cons_inj_right] at h2
      obtain ⟨S, d1, d2, h8, h9, h10, h11⟩ := ih W' c' hP₀ (h2 ▸ h3) (by linarith)
      refine ⟨(b, p.2) ::ₘ S, d1, d2 + dist b p.1, h8.cons _, ?_, by positivity, by rw [h4, hk]; linarith⟩
      exact Multiset.Rel.cons ⟨rfl, by simpa using h10⟩ (h9.mono fun s _ q _ hsq => ⟨hsq.1, hsq.2.trans (by linarith)⟩)

/-- **The small-distance lemma.** -/
theorem small_distM' {a t : ℝ} {P W : Multiset (Y × Bool)} (hP : SparseM (fun x y : Y => dist x y) a P) (ht : t ≤ a)
    (ht1 : t ≤ 1) (h : gnorm (eltM W - eltM P) < t) :
    ∃ S c1 c2, DelM (fun x y : Y => dist x y) W S c1 ∧ Multiset.Rel (fun s p => s.2 = p.2 ∧ dist s.1 p.1 ≤ c2) S P ∧
      0 ≤ c2 ∧ c1 + c2 < t := by
  have h0 : eltM (flipM P + W) = eltM W - eltM P := by
    rw [eltM_add, eltM_flipM]
    abel
  rw [← h0] at h
  obtain ⟨c, h1, h2⟩ := exists_nullM ht1 h
  obtain ⟨S, c1, c2, h3, h4, h5, h6⟩ := small_distM P W c hP h2 (h1.trans_le ht)
  exact ⟨S, c1, c2, h3, h4, h5, h6.trans_lt h1⟩

end GraevZeroDim

/-! ## The rounds for multisets, and their stability under small moves of the letters -/

namespace GraevZeroDim

section Process

variable {A B : Type*}

/-- One round with the budget `r`: `S` is obtained from `W` by a deletion of cost less than `r`, and no such deletion gives a
multiset with fewer letters. -/
def OutM (κ : A → A → ℝ) (r : ℝ) (W S : Multiset (A × Bool)) : Prop :=
  (∃ c, c < r ∧ DelM κ W S c) ∧ ∀ S' c', c' < r → DelM κ W S' c' → Multiset.card S ≤ Multiset.card S'

/-- `ReachM κ r j W`: starting with the multiset `W`, the rounds with the budgets `r j`, `r (j - 1)`, ..., `r 0`, in this order,
can end with the empty multiset. -/
def ReachM (κ : A → A → ℝ) (r : ℕ → ℝ) : ℕ → Multiset (A × Bool) → Prop
  | 0, W => OutM κ (r 0) W 0
  | j + 1, W => ∃ S, OutM κ (r (j + 1)) W S ∧ ReachM κ r j S

theorem exists_outM (κ : A → A → ℝ) {r : ℝ} (hr : 0 < r) (W : Multiset (A × Bool)) : ∃ S, OutM κ r W S := by
  classical
  have h : ∃ n, ∃ S c, c < r ∧ DelM κ W S c ∧ Multiset.card S = n := ⟨Multiset.card W, W, 0, hr, DelM.refl W, rfl⟩
  obtain ⟨S, c, h1, h2, h3⟩ := Nat.find_spec h
  refine ⟨S, ⟨c, h1, h2⟩, fun S' c' h4 h5 => ?_⟩
  rw [h3]
  exact Nat.find_min' h ⟨S', c', h4, h5, rfl⟩

theorem outM_of_sparse {κ : A → A → ℝ} (hκ : ∀ a b, 0 ≤ κ a b) {a r : ℝ} {W S : Multiset (A × Bool)} (hW : SparseM κ a W)
    (hr : r ≤ a) (hr0 : 0 < r) : OutM κ r W S ↔ S = W := by
  constructor
  · rintro ⟨⟨c, h1, h2⟩, -⟩
    exact h2.eq_of_sparse hκ hW (h1.trans_le hr)
  · rintro rfl
    refine ⟨⟨0, hr0, DelM.refl S⟩, fun S' c' h1 h2 => ?_⟩
    rw [h2.eq_of_sparse hκ hW (h1.trans_le hr)]

theorem outM_card {κ : A → A → ℝ} {r : ℝ} {W S : Multiset (A × Bool)} (h : OutM κ r W S) :
    Multiset.card S ≤ Multiset.card W := by
  obtain ⟨⟨c, -, h2⟩, -⟩ := h
  exact h2.card_le

theorem outM_map (q : A → A → ℝ) (f : B → A) (r : ℝ) (I : Multiset (B × Bool)) (S' : Multiset (A × Bool)) :
    OutM q r (I.map (Prod.map f id)) S' ↔ ∃ J, S' = J.map (Prod.map f id) ∧ OutM (fun i j => q (f i) (f j)) r I J := by
  constructor
  · rintro ⟨⟨c, h1, h2⟩, h3⟩
    obtain ⟨s, h4, h5⟩ := DelM.of_map f h2 I rfl
    refine ⟨s, h4.symm, ⟨c, h1, h5⟩, fun J' c' h6 h7 => ?_⟩
    have h8 := h3 _ c' h6 (DelM.map (κ := q) f h7)
    rw [← h4] at h8
    simpa using h8
  · rintro ⟨J, rfl, ⟨c, h1, h2⟩, h3⟩
    refine ⟨⟨c, h1, DelM.map (κ := q) f h2⟩, fun S'' c' h6 h7 => ?_⟩
    obtain ⟨s, h4, h5⟩ := DelM.of_map f h7 I rfl
    have h8 := h3 s c' h6 h5
    rw [← h4]
    simpa using h8

theorem reachM_map (q : A → A → ℝ) (f : B → A) (r : ℕ → ℝ) (j : ℕ) : ∀ I : Multiset (B × Bool),
    (ReachM q r j (I.map (Prod.map f id)) ↔ ReachM (fun i j => q (f i) (f j)) r j I) := by
  induction j with
  | zero =>
    intro I
    show OutM q (r 0) (I.map (Prod.map f id)) 0 ↔ OutM (fun i j => q (f i) (f j)) (r 0) I 0
    rw [outM_map]
    constructor
    · rintro ⟨J, h1, h2⟩
      have h3 : J = 0 := Multiset.map_eq_zero.1 h1.symm
      rwa [h3] at h2
    · intro h
      exact ⟨0, rfl, h⟩
  | succ j ih =>
    intro I
    show (∃ S, OutM q (r (j + 1)) (I.map (Prod.map f id)) S ∧ ReachM q r j S) ↔
      ∃ J, OutM (fun i j => q (f i) (f j)) (r (j + 1)) I J ∧ ReachM (fun i j => q (f i) (f j)) r j J
    constructor
    · rintro ⟨S, h1, h2⟩
      obtain ⟨J, rfl, h3⟩ := (outM_map q f _ I S).1 h1
      exact ⟨J, h3, (ih J).1 h2⟩
    · rintro ⟨J, h1, h2⟩
      exact ⟨_, (outM_map q f _ I _).2 ⟨J, rfl, h1⟩, (ih J).2 h2⟩

theorem outM_congr {κ κ' : B → B → ℝ} {r : ℝ} {I : Multiset (B × Bool)}
    (h : ∀ I', (∃ c, c < r ∧ DelM κ I I' c) ↔ (∃ c, c < r ∧ DelM κ' I I' c)) (J : Multiset (B × Bool)) :
    OutM κ r I J ↔ OutM κ' r I J := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(h J).1 h1, fun S' c' h3 h4 => ?_⟩
    obtain ⟨c, h5, h6⟩ := (h S').2 ⟨c', h3, h4⟩
    exact h2 S' c h5 h6
  · rintro ⟨h1, h2⟩
    refine ⟨(h J).2 h1, fun S' c' h3 h4 => ?_⟩
    obtain ⟨c, h5, h6⟩ := (h S').1 ⟨c', h3, h4⟩
    exact h2 S' c h5 h6

theorem reachM_congr {κs κp : B → B → ℝ} {r : ℕ → ℝ} {θ : ℝ} (m j₀ : ℕ) (hθ : 0 ≤ θ) (h1 : ∀ i j, κp i j ≤ κs i j)
    (h2 : ∀ i j, κs i j ≤ κp i j + θ)
    (h3 : ∀ j ≤ j₀, ∀ (I I' : Multiset (B × Bool)) (c : ℝ), DelM κp I I' c → c < r j → c + θ * m < r j) :
    ∀ j ≤ j₀, ∀ I : Multiset (B × Bool), Multiset.card I ≤ m → (ReachM κs r j I ↔ ReachM κp r j I) := by
  have hdel : ∀ j ≤ j₀, ∀ I : Multiset (B × Bool), Multiset.card I ≤ m → ∀ I',
      ((∃ c, c < r j ∧ DelM κs I I' c) ↔ (∃ c, c < r j ∧ DelM κp I I' c)) := by
    intro j hj I hI I'
    constructor
    · rintro ⟨c, h4, h5⟩
      obtain ⟨c', h6, h7⟩ := DelM.mono (κ := κs) (κ' := κp) (K := 1) (θ := 0) (fun i j => by linarith [h1 i j]) le_rfl h5
      exact ⟨c', by linarith, h7⟩
    · rintro ⟨c, h4, h5⟩
      obtain ⟨c', h6, h7⟩ := DelM.mono (κ := κp) (κ' := κs) (K := 1) (θ := θ) (fun i j => by linarith [h2 i j]) hθ h5
      have h8 : (Multiset.card I : ℝ) ≤ m := by exact_mod_cast hI
      have h9 : θ * (Multiset.card I : ℝ) ≤ θ * m := mul_le_mul_of_nonneg_left h8 hθ
      exact ⟨c', by linarith [h3 j hj I I' c h5 h4], h7⟩
  intro j
  induction j with
  | zero =>
    intro hj I hI
    exact outM_congr (hdel 0 hj I hI) 0
  | succ j ih =>
    intro hj I hI
    show (∃ S, OutM κs (r (j + 1)) I S ∧ ReachM κs r j S) ↔ ∃ S, OutM κp (r (j + 1)) I S ∧ ReachM κp r j S
    constructor
    · rintro ⟨S, h4, h5⟩
      have h6 := (outM_congr (hdel (j + 1) hj I hI) S).1 h4
      exact ⟨S, h6, (ih (by omega) S ((outM_card h6).trans hI)).1 h5⟩
    · rintro ⟨S, h4, h5⟩
      have h6 := (outM_congr (hdel (j + 1) hj I hI) S).2 h4
      exact ⟨S, h6, (ih (by omega) S ((outM_card h4).trans hI)).2 h5⟩

end Process

variable {Y : Type*} [MetricSpace Y]

theorem outM_gnorm {C K : ℝ} {q : Y → Y → ℝ} (hq : Rounding C K q) {r : ℝ} {W S : Multiset (Y × Bool)} (h : OutM q r W S) :
    gnorm (eltM W - eltM S) < r := by
  obtain ⟨⟨c, h1, h2⟩, -⟩ := h
  exact (h2.gnorm_le hq.le).trans_lt h1

theorem sparse_near_M {a η : ℝ} (hη : η ≤ a / 4) {S P : Multiset (Y × Bool)}
    (h : Multiset.Rel (fun s p => s.2 = p.2 ∧ dist s.1 p.1 ≤ η) S P) (hP : SparseM (fun x y : Y => dist x y) a P) :
    SparseM (fun x y : Y => dist x y) (a / 2) S := by
  intro x y ε v hS
  rw [hS] at h
  obtain ⟨p1, P1, hr1, hrel1, hP1⟩ := Multiset.rel_cons_left.1 h
  obtain ⟨p2, P2, hr2, -, hP2⟩ := Multiset.rel_cons_left.1 hrel1
  have e1 : (p1.1, ε) = p1 := Prod.ext rfl hr1.1
  have e2 : (p2.1, !ε) = p2 := Prod.ext rfl hr2.1
  have h5 : a ≤ dist p1.1 p2.1 := hP p1.1 p2.1 ε P2 (by rw [hP1, hP2, e1, e2])
  have h6 : dist x p1.1 ≤ η := hr1.2
  have h7 : dist y p2.1 ≤ η := hr2.2
  show a / 2 ≤ dist x y
  linarith [dist_triangle p1.1 x p2.1, dist_triangle x y p2.1, dist_comm p1.1 x]

theorem reachM_stable {C K : ℝ} {q : Y → Y → ℝ} (hq : Rounding C K q) {r : ℕ → ℝ} (hr0 : ∀ j, 0 < r j) {a' : ℝ}
    {W : Multiset (Y × Bool)} (hW : SparseM q a' W) (j : ℕ) (hr : r (j + 1) ≤ a') : ReachM q r (j + 1) W ↔ ReachM q r j W := by
  show (∃ S, OutM q (r (j + 1)) W S ∧ ReachM q r j S) ↔ ReachM q r j W
  constructor
  · rintro ⟨S, h1, h2⟩
    rw [(outM_of_sparse hq.nonneg hW hr (hr0 _)).1 h1] at h2
    exact h2
  · intro h
    exact ⟨W, (outM_of_sparse hq.nonneg hW hr (hr0 _)).2 rfl, h⟩

theorem exists_consts_M {C K : ℝ} {q : Y → Y → ℝ} (hq : Rounding C K q) (P : Multiset (Y × Bool)) :
    ∃ δ, 0 < δ ∧ ∃ N : ℕ, (∀ x y, (∃ ε, (x, ε) ∈ P) → (∃ ε, (y, ε) ∈ P) → x ≠ y →
      ∀ x' y', dist x' x < δ → dist y' y < δ → q x' y' = q x y) ∧
      ∀ x y, (∃ ε, (x, ε) ∈ P) → (∃ ε, (y, ε) ∈ P) → ∃ z : ℤ, q x y = C * z / 2 ^ N := by
  obtain ⟨δ, hδ, N, h1, h2⟩ := exists_consts hq (fun k : Fin P.toList.length => (P.toList[k.1]).1)
  have key : ∀ x, (∃ ε, (x, ε) ∈ P) → ∃ k : Fin P.toList.length, (P.toList[k.1]).1 = x := by
    rintro x ⟨ε, h⟩
    obtain ⟨n, hn, e⟩ := List.getElem_of_mem (Multiset.mem_toList.2 h)
    exact ⟨⟨n, hn⟩, by rw [e]⟩
  refine ⟨δ, hδ, N, fun x y hx hy hxy => ?_, fun x y hx hy => ?_⟩
  · obtain ⟨i, rfl⟩ := key x hx
    obtain ⟨j, rfl⟩ := key y hy
    exact h1 i j hxy
  · obtain ⟨i, rfl⟩ := key x hx
    obtain ⟨j, rfl⟩ := key y hy
    exact h2 i j

/-- the pairs of a point and a point of `P` with distance at most `η`: the type of places for two aligned multisets -/
abbrev IdxM (η : ℝ) (P : Multiset (Y × Bool)) : Type _ := {i : Y × Y // dist i.1 i.2 ≤ η ∧ ∃ ε, (i.2, ε) ∈ P}

theorem index_M {η : ℝ} {P S P₁ : Multiset (Y × Bool)} (h : Multiset.Rel (fun s p => s.2 = p.2 ∧ dist s.1 p.1 ≤ η) S P₁) :
    (∀ l ∈ P₁, l ∈ P) → ∃ I : Multiset (IdxM η P × Bool),
      I.map (Prod.map (fun i : IdxM η P => i.1.1) id) = S ∧ I.map (Prod.map (fun i : IdxM η P => i.1.2) id) = P₁ := by
  induction h with
  | zero => exact fun _ => ⟨0, rfl, rfl⟩
  | @cons s p S' P' hsp _ ih =>
    intro hmem
    obtain ⟨I, h1, h2⟩ := ih fun l hl => hmem l (Multiset.mem_cons_of_mem hl)
    refine ⟨(⟨(s.1, p.1), hsp.2, p.2, hmem p (Multiset.mem_cons_self _ _)⟩, s.2) ::ₘ I, ?_, ?_⟩
    · rw [Multiset.map_cons, h1]
      rfl
    · rw [Multiset.map_cons, h2]
      exact congrArg (· ::ₘ P') (Prod.ext rfl hsp.1)

theorem reachM_early {C K : ℝ} {q : Y → Y → ℝ} (hq : Rounding C K q) (k b j₀ : ℕ) (P : Multiset (Y × Bool)) :
    ∃ η, 0 < η ∧ ∀ S : Multiset (Y × Bool), Multiset.Rel (fun s p => s.2 = p.2 ∧ dist s.1 p.1 ≤ η) S P →
      ∀ j ≤ j₀, (ReachM q (bud C k b) j S ↔ ReachM q (bud C k b) j P) := by
  have hC := hq.C_pos
  have hK : (0 : ℝ) < K := zero_lt_one.trans_le hq.K_ge
  obtain ⟨δ, hδ, N, hloc, hval⟩ := exists_consts_M hq P
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = C / (3 * 2 ^ (max N (k + b * j₀))) := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by
    rw [hγ]
    positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = Multiset.card P := ⟨_, rfl⟩
  have hm0 : (0 : ℝ) < 2 * K * (m + 1) := by positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (δ / 2) (γ / (2 * K * (m + 1))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min (by positivity) (by positivity)
  have hη1 : η < δ := by
    have : η ≤ δ / 2 := by
      rw [hη]
      exact min_le_left _ _
    linarith
  have hη2 : 2 * K * η * m < γ := by
    have h1 : η ≤ γ / (2 * K * (m + 1)) := by
      rw [hη]
      exact min_le_right _ _
    rw [le_div_iff₀ hm0] at h1
    have h2 : 0 < 2 * K * η := by positivity
    have h3 : 2 * K * η * m = η * (2 * K * (m + 1)) - 2 * K * η := by ring
    linarith
  refine ⟨η, hη0, fun S hS j hj => ?_⟩
  obtain ⟨I₀, hSm, hPm⟩ := index_M (P := P) hS (fun l hl => hl)
  have hI₀ : Multiset.card I₀ ≤ m := by
    have h1 := congrArg Multiset.card hPm
    rw [Multiset.card_map] at h1
    rw [hm, h1]
  have hb := kappa_bounds hq (fun i : IdxM η P => i.1.2) (fun i : IdxM η P => i.1.1) hη0.le hη1
    (fun i j hij => hloc _ _ i.2.2 j.2.2 hij) (fun i => i.2.1)
  have e1 := reachM_map q (fun i : IdxM η P => i.1.1) (bud C k b) j I₀
  have e2 := reachM_map q (fun i : IdxM η P => i.1.2) (bud C k b) j I₀
  rw [hSm] at e1
  rw [hPm] at e2
  refine e1.trans (Iff.trans ?_ e2.symm)
  refine reachM_congr (θ := 2 * K * η) m j₀ (by positivity) (fun i j => (hb i j).1) (fun i j => (hb i j).2) ?_ j hj I₀ hI₀
  intro j' hj' I I' c hdel hlt
  obtain ⟨z, hz⟩ : ∃ z : ℤ, c = C * z / 2 ^ N :=
    DelM.cost_mem (P := fun c => ∃ z : ℤ, c = C * z / 2 ^ N) ⟨0, by simp⟩
      (by rintro x y ⟨z1, rfl⟩ ⟨z2, rfl⟩; exact ⟨z1 + z2, by push_cast; ring⟩) (fun i j => hval _ _ i.2.2 j.2.2) hdel
  have hlt' : C * z / 2 ^ N < C / (3 * 2 ^ (k + b * j')) := by
    rw [← hz]
    exact hlt
  have hle : k + b * j' ≤ max N (k + b * j₀) := (Nat.add_le_add_left (Nat.mul_le_mul_left b hj') k).trans (le_max_right _ _)
  have h4 := lattice_gap hC N (k + b * j') z hlt' (le_max_left N (k + b * j₀)) hle
  rw [← hz, ← hγ] at h4
  have h5 : bud C k b j' = C / (3 * 2 ^ (k + b * j')) := rfl
  linarith

/-- A multiset that is aligned with a sparse multiset `P`, with small distances, behaves in all rounds as `P`. -/
theorem reachM_aligned {C K : ℝ} {q : Y → Y → ℝ} (hq : Rounding C K q) (k b : ℕ) (hb : 1 ≤ b) {a : ℝ}
    (ha : 0 < a) (P : Multiset (Y × Bool)) (hP : SparseM (fun x y : Y => dist x y) a P) :
    ∃ η, 0 < η ∧ ∀ S : Multiset (Y × Bool), Multiset.Rel (fun s p => s.2 = p.2 ∧ dist s.1 p.1 ≤ η) S P →
      ∀ j, (ReachM q (bud C k b) j S ↔ ReachM q (bud C k b) j P) := by
  obtain ⟨j₀, hj₀⟩ := exists_bud_le hq.C_pos k b hb ha
  obtain ⟨η₁, hη₁, hearly⟩ := reachM_early hq k b j₀ P
  refine ⟨min η₁ (a / 4), lt_min hη₁ (by positivity), fun S hS j => ?_⟩
  have hS1 : Multiset.Rel (fun s p => s.2 = p.2 ∧ dist s.1 p.1 ≤ η₁) S P :=
    hS.mono fun s _ p _ h => ⟨h.1, h.2.trans (min_le_left _ _)⟩
  have hSs : SparseM q (a / 2) S := fun x y ε v h =>
    (sparse_near_M (min_le_right η₁ (a / 4)) hS hP x y ε v h).trans (hq.le x y)
  have hPs : SparseM q a P := fun x y ε v h => (hP x y ε v h).trans (hq.le x y)
  have hr0 : ∀ j, 0 < bud C k b j := bud_pos hq.C_pos k b
  have hlate : ∀ n, (ReachM q (bud C k b) (j₀ + n) S ↔ ReachM q (bud C k b) (j₀ + n) P) := by
    intro n
    induction n with
    | zero => exact hearly S hS1 j₀ le_rfl
    | succ n ih =>
      have h1 : bud C k b (j₀ + n + 1) ≤ a / 2 := hj₀ _ (by omega)
      have h2 := reachM_stable hq hr0 hSs (j₀ + n) h1
      have h3 := reachM_stable hq hr0 hPs (j₀ + n) (by linarith)
      exact h2.trans (ih.trans h3.symm)
  by_cases hj : j ≤ j₀
  · exact hearly S hS1 j hj
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_le.1 hj).le
    exact hlate n

end GraevZeroDim

/-! ## The clopen neighbourhoods of `0` in the free Abelian group, and the criterion -/

namespace GraevZeroDim

open Topology Filter Set

variable {Y : Type*} [MetricSpace Y]

theorem gnorm_sub_le (f g : Y →₀ ℤ) : gnorm (f - g) ≤ gnorm f + gnorm g := by
  have h := gnorm_add f (-g)
  rwa [gnorm_neg, ← sub_eq_add_neg] at h

section

variable {C K : ℝ} {q : Y → Y → ℝ} {k b : ℕ}

theorem reachM_norm (hq : Rounding C K q) (hb : 4 * K ≤ 2 ^ b) : ∀ (j : ℕ) (W : Multiset (Y × Bool)),
    ReachM q (bud C k b) j W → gnorm (eltM W) < 2 * bud C k b 0 - bud C k b j := by
  intro j
  induction j with
  | zero =>
    intro W h
    have h1 := outM_gnorm hq h
    rw [eltM_zero, sub_zero] at h1
    linarith
  | succ j ih =>
    rintro W ⟨S, h1, h2⟩
    have h3 := outM_gnorm hq h1
    have h4 := ih S h2
    have h5 : eltM W = (eltM W - eltM S) + eltM S := by abel
    have h6 := gnorm_add (eltM W - eltM S) (eltM S)
    rw [← h5] at h6
    linarith [two_mul_bud_succ_le (k := k) hq.C_pos hq.K_ge hb j]

theorem reachM_zero {A : Type*} (κ : A → A → ℝ) {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) : ∀ j, ReachM κ r j 0 := by
  have h : ∀ j, OutM κ (r j) 0 0 := fun j =>
    ⟨⟨0, hr j, DelM.refl 0⟩, fun S' c' _ h2 => by simp⟩
  intro j
  induction j with
  | zero => exact h 0
  | succ j ih => exact ⟨0, h (j + 1), ih⟩

theorem gnorm_tri (P W S : Multiset (Y × Bool)) :
    gnorm (eltM S - eltM P) ≤ gnorm (eltM W - eltM P) + gnorm (eltM W - eltM S) := by
  have h1 : eltM S - eltM P = (eltM W - eltM P) - (eltM W - eltM S) := by abel
  rw [h1]
  exact gnorm_sub_le _ _

/-- the round with the budget `ρ = r (J + 1)` on a multiset `W` near `P` -/
theorem local_stepM (hq : Rounding C K q) {P : Multiset (Y × Bool)} {a η : ℝ} (ha1 : a ≤ 1)
    (hP : SparseM (fun x y : Y => dist x y) a P) {r : ℕ → ℝ} {J : ℕ} (hρ0 : 0 < r (J + 1)) (hρη : 2 * r (J + 1) ≤ η)
    (hρa : 2 * r (J + 1) ≤ a)
    (hal : ∀ S : Multiset (Y × Bool), Multiset.Rel (fun s p => s.2 = p.2 ∧ dist s.1 p.1 ≤ η) S P →
      (ReachM q r J S ↔ ReachM q r J P))
    (W : Multiset (Y × Bool)) (hW : gnorm (eltM W - eltM P) < r (J + 1) / K) : ReachM q r (J + 1) W ↔ ReachM q r J P := by
  have hK := hq.K_ge
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = r (J + 1) := ⟨_, rfl⟩
  rw [← hρ] at hρ0 hρη hρa hW
  have hρK : ρ / K ≤ ρ := div_le_self hρ0.le hK
  have key : ∀ S, OutM q ρ W S → (ReachM q r J S ↔ ReachM q r J P) := by
    intro S hS
    obtain ⟨S₁, c1, c2, h1, h2, h3, h4⟩ := small_distM' hP (by linarith) (by linarith) hW
    obtain ⟨c', h5, h6⟩ := h1.mono (κ' := q) (K := K) (θ := 0) (fun x y => by simpa using hq.le' x y) le_rfl
    have h7 : c' < ρ := by
      have : K * c1 < ρ := by
        have h8 : c1 < ρ / K := by linarith
        rw [lt_div_iff₀ (by linarith)] at h8
        linarith
      linarith
    have h8 : Multiset.card S ≤ Multiset.card P := (hS.2 S₁ c' h7 h6).trans (Multiset.card_eq_card_of_rel h2).le
    have h9 : gnorm (eltM S - eltM P) < 2 * ρ := by
      have := gnorm_tri P W S
      have := outM_gnorm hq hS
      linarith
    obtain ⟨S₂, d1, d2, h10, h11, h12, h13⟩ := small_distM' hP hρa (by linarith) h9
    have h14 : S₂ = S := h10.eq_of_card (by rw [Multiset.card_eq_card_of_rel h11]; exact h8)
    rw [h14] at h11
    have hd1 := h10.nonneg (fun _ _ => dist_nonneg)
    exact hal S (h11.mono fun s _ p _ hsp => ⟨hsp.1, hsp.2.trans (by linarith)⟩)
  show (∃ S, OutM q (r (J + 1)) W S ∧ ReachM q r J S) ↔ ReachM q r J P
  rw [← hρ]
  constructor
  · rintro ⟨S, h1, h2⟩
    exact (key S h1).1 h2
  · intro h
    obtain ⟨S, hS⟩ := exists_outM q hρ0 W
    exact ⟨S, hS, (key S hS).2 h⟩

/-- Near a multiset `P` the result of the rounds is constant. -/
theorem local_constM (hq : Rounding C K q) (hb : 4 * K ≤ 2 ^ b) (P : Multiset (Y × Bool)) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hP : SparseM (fun x y : Y => dist x y) a P) :
    ∃ (J : ℕ) (D : Prop) (δ : ℝ), 0 < δ ∧ ∀ W : Multiset (Y × Bool), gnorm (eltM W - eltM P) < δ →
      ∀ j, J ≤ j → (ReachM q (bud C k b) j W ↔ D) := by
  have hC := hq.C_pos
  have hK := hq.K_ge
  obtain ⟨η, hη, hal⟩ := reachM_aligned hq k b (one_le_of_pow hK hb) ha P hP
  obtain ⟨J, hJ⟩ := exists_bud_succ_le (k := k) hC hK hb (x := min η a / 2) (by positivity)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = bud C k b (J + 1) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ bud_pos hC k b (J + 1)
  have hρη : 2 * ρ ≤ η := by linarith [min_le_left η a]
  have hρa : 2 * ρ ≤ a := by linarith [min_le_right η a]
  have hA : ∀ W : Multiset (Y × Bool), gnorm (eltM W - eltM P) < ρ / K →
      (ReachM q (bud C k b) (J + 1) W ↔ ReachM q (bud C k b) J P) := fun W hW =>
    local_stepM hq ha1 hP (hρ ▸ hρ0) (hρ ▸ hρη) (hρ ▸ hρa) (fun S hS => hal S hS J) W (hρ ▸ hW)
  have hB : ∀ (n : ℕ) (W : Multiset (Y × Bool)),
      gnorm (eltM W - eltM P) < ρ / K - 2 * bud C k b (J + 2) + 2 * bud C k b (J + 2 + n) →
        (ReachM q (bud C k b) (J + 1 + n) W ↔ ReachM q (bud C k b) J P) := by
    intro n
    induction n with
    | zero =>
      intro W hW
      exact hA W (by simpa using hW)
    | succ n ih =>
      intro W hW
      have h0 := bud_pos hC k b (J + 2 + n)
      have key : ∀ S, OutM q (bud C k b (J + 1 + n + 1)) W S →
          (ReachM q (bud C k b) (J + 1 + n) S ↔ ReachM q (bud C k b) J P) := by
        intro S hS
        refine ih S ?_
        have h1 := gnorm_tri P W S
        have h2 := outM_gnorm hq hS
        have h3 := two_mul_bud_succ_le (k := k) hC hK hb (J + 2 + n)
        rw [show J + 1 + n + 1 = J + 2 + n by ring] at h2
        rw [show J + 2 + (n + 1) = J + 2 + n + 1 by ring] at hW
        linarith
      constructor
      · rintro ⟨S, h1, h2⟩
        exact (key S h1).1 h2
      · intro h
        obtain ⟨S, hS⟩ := exists_outM q (bud_pos hC k b (J + 1 + n + 1)) W
        exact ⟨S, hS, (key S hS).2 h⟩
  refine ⟨J + 1, ReachM q (bud C k b) J P, ρ / (2 * K), by positivity, fun W hW j hj => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  refine hB n W (hW.trans_le ?_)
  have h1 := bud_succ_le (k := k) hC hK hb (J + 1)
  have h2 := bud_pos hC k b (J + 2 + n)
  have h3 : ρ / (4 * K) = ρ / (2 * K) / 2 := by rw [div_div]; ring_nf
  have h4 : ρ / K = 2 * (ρ / (2 * K)) := by field_simp
  rw [← hρ, h3] at h1
  linarith

end

/-- no point occurs with both signs -/
def NoPairM (P : Multiset (Y × Bool)) : Prop := ∀ x ε v, P ≠ (x, ε) ::ₘ (x, !ε) ::ₘ v

omit [MetricSpace Y] in
theorem exists_eltM (g : Y →₀ ℤ) : ∃ W : Multiset (Y × Bool), eltM W = g := by
  refine Finsupp.induction_linear g ⟨0, eltM_zero⟩ ?_ ?_
  · rintro f g ⟨U, rfl⟩ ⟨V, rfl⟩
    exact ⟨U + V, eltM_add U V⟩
  · intro x n
    refine Int.induction_on n ⟨0, by simp [eltM_zero]⟩ ?_ ?_
    · rintro i ⟨W, h⟩
      have h1 : letM (x, true) = Finsupp.single x 1 := by simp [letM]
      exact ⟨(x, true) ::ₘ W, by rw [eltM_cons, h, h1, ← Finsupp.single_add, add_comm]⟩
    · rintro i ⟨W, h⟩
      have h1 : letM (x, false) = Finsupp.single x (-1) := by simp [letM]
      refine ⟨(x, false) ::ₘ W, ?_⟩
      rw [eltM_cons, h, h1, ← Finsupp.single_add]
      congr 1
      ring

omit [MetricSpace Y] in
theorem exists_redM (g : Y →₀ ℤ) : ∃ P : Multiset (Y × Bool), eltM P = g ∧ NoPairM P := by
  classical
  have h : ∃ n, ∃ P : Multiset (Y × Bool), eltM P = g ∧ Multiset.card P = n := by
    obtain ⟨W, hW⟩ := exists_eltM g
    exact ⟨_, W, hW, rfl⟩
  obtain ⟨P, h1, h2⟩ := Nat.find_spec h
  refine ⟨P, h1, fun x ε v hv => ?_⟩
  have h3 := Nat.find_min' h ⟨v, by rw [← h1, hv, eltM_pair], rfl⟩
  rw [← h2, hv] at h3
  simp only [Multiset.card_cons] at h3
  omega

/-- the reduced multiset of an element of the free Abelian group -/
noncomputable def redM (g : Y →₀ ℤ) : Multiset (Y × Bool) := Classical.choose (exists_redM g)

omit [MetricSpace Y] in
theorem eltM_redM (g : Y →₀ ℤ) : eltM (redM g) = g := (Classical.choose_spec (exists_redM g)).1

omit [MetricSpace Y] in
theorem noPairM_redM (g : Y →₀ ℤ) : NoPairM (redM g) := (Classical.choose_spec (exists_redM g)).2

omit [MetricSpace Y] in
theorem redM_zero : redM (0 : Y →₀ ℤ) = 0 := by
  by_contra h
  obtain ⟨x, ε, z', h1⟩ := exists_pair_of_eltM (eltM_redM 0) h
  exact noPairM_redM 0 x ε z' h1

theorem exists_sparseM (P : Multiset (Y × Bool)) (hP : NoPairM P) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ SparseM (fun x y : Y => dist x y) a P := by
  classical
  obtain ⟨δ, hδ, h⟩ := exists_pos_le_finset (fun p : Y × Y => if p.1 = p.2 then 1 else dist p.1 p.2) (fun p => by
      by_cases e : p.1 = p.2
      · simp [e]
      · simp [e]) ((P.map Prod.fst).toFinset ×ˢ (P.map Prod.fst).toFinset)
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun x y ε v hv => ?_⟩
  have hxy : x ≠ y := fun e => hP x ε v (by rw [hv, e])
  have h1 : δ ≤ dist x y := by
    have h2 := h (x, y) (by
      rw [Finset.mem_product, Multiset.mem_toFinset, Multiset.mem_toFinset, hv]
      exact ⟨Multiset.mem_map.2 ⟨(x, ε), by simp, rfl⟩, Multiset.mem_map.2 ⟨(y, !ε), by simp, rfl⟩⟩)
    simpa [hxy] using h2
  exact (min_le_left _ _).trans h1

theorem mem_nhds_graev {g : Y →₀ ℤ} {s : Set (Y →₀ ℤ)} :
    (letI := (graevNorm Y).toNormedAddCommGroup; s ∈ 𝓝 g) ↔ ∃ δ, 0 < δ ∧ ∀ h, gnorm (h - g) < δ → h ∈ s := by
  let := (graevNorm Y).toNormedAddCommGroup
  rw [Metric.mem_nhds_iff]
  have e : ∀ h : Y →₀ ℤ, dist h g = gnorm (h - g) := fun h => by
    rw [dist_eq_norm]
    rfl
  constructor
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun h' hh => h (by rw [Metric.mem_ball, e]; exact hh)⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun h' hh => h h' (by rw [Metric.mem_ball, e] at hh; exact hh)⟩

/-- **The main step.** For a rounded metric the element `0` of the free Abelian group has arbitrarily small clopen
neighbourhoods. -/
theorem exists_clopenM {C K : ℝ} {q : Y → Y → ℝ} (hq : Rounding C K q) {ε : ℝ} (hε : 0 < ε) :
    letI := (graevNorm Y).toNormedAddCommGroup
    ∃ O : Set (Y →₀ ℤ), IsClopen O ∧ 0 ∈ O ∧ O ⊆ {g | gnorm g < ε} := by
  let := (graevNorm Y).toNormedAddCommGroup
  have hC := hq.C_pos
  have hK := hq.K_ge
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (4 * K) (one_lt_two (α := ℝ))
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * C / (3 * ε)) (one_lt_two (α := ℝ))
  have hb' : 4 * K ≤ 2 ^ b := hb.le
  have h0 : 2 * bud C k b 0 < ε := by
    unfold bud
    rw [mul_zero, add_zero]
    rw [div_lt_iff₀ (by positivity)] at hk
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have hr : ∀ j, 0 < bud C k b j := bud_pos hC k b
  let O : Set (Y →₀ ℤ) := {g | ∃ J, ∀ j, J ≤ j → ReachM q (bud C k b) j (redM g)}
  have hloc : ∀ f : Y →₀ ℤ, ∃ δ, 0 < δ ∧ ∀ h, gnorm (h - f) < δ → (h ∈ O ↔ f ∈ O) := by
    intro f
    obtain ⟨a, ha, ha1, hP⟩ := exists_sparseM (redM f) (noPairM_redM f)
    obtain ⟨J, D, δ, hδ, hD⟩ := local_constM (k := k) hq hb' (redM f) ha ha1 hP
    have hmem : ∀ h : Y →₀ ℤ, gnorm (h - f) < δ → (h ∈ O ↔ D) := by
      intro h hh
      have h1 := hD (redM h) (by rw [eltM_redM, eltM_redM]; exact hh)
      constructor
      · rintro ⟨J', hJ'⟩
        exact (h1 (max J J') (le_max_left _ _)).1 (hJ' _ (le_max_right _ _))
      · intro hd
        exact ⟨J, fun j hj => (h1 j hj).2 hd⟩
    refine ⟨δ, hδ, fun h hh => (hmem h hh).trans (hmem f ?_).symm⟩
    rw [sub_self, gnorm_zero]
    exact hδ
  refine ⟨O, ⟨IsClosed.mk ?_, ?_⟩, ?_, ?_⟩
  · refine isOpen_iff_mem_nhds.2 fun f hf => ?_
    obtain ⟨δ, hδ, h⟩ := hloc f
    exact mem_nhds_graev.2 ⟨δ, hδ, fun h' hh hO => hf ((h h' hh).1 hO)⟩
  · refine isOpen_iff_mem_nhds.2 fun f hf => ?_
    obtain ⟨δ, hδ, h⟩ := hloc f
    exact mem_nhds_graev.2 ⟨δ, hδ, fun h' hh => (h h' hh).2 hf⟩
  · refine ⟨0, fun j _ => ?_⟩
    rw [redM_zero]
    exact reachM_zero q hr j
  · rintro g ⟨J, hJ⟩
    have h1 := reachM_norm (k := k) hq hb' J (redM g) (hJ J le_rfl)
    rw [eltM_redM] at h1
    have := hr J
    show gnorm g < ε
    linarith

/-- For a rounded metric the free Abelian group with the Graev norm has a base of clopen sets. -/
theorem zeroDimensional_graev_of_rounding {C K : ℝ} {q : Y → Y → ℝ} (hq : Rounding C K q) :
    letI := (graevNorm Y).toNormedAddCommGroup
    ZeroDimensionalSpace (Y →₀ ℤ) := by
  let := (graevNorm Y).toNormedAddCommGroup
  refine ZeroDimensionalSpace.of_isTopologicalBasis (u := {s | IsClopen s}) (fun s hs => hs) ?_
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun s hs => hs.2) fun g U hg hU => ?_
  obtain ⟨δ, hδ, h⟩ := mem_nhds_graev.1 (hU.mem_nhds hg)
  obtain ⟨O, hO, h1, h2⟩ := exists_clopenM hq hδ
  refine ⟨(fun h => h - g) ⁻¹' O, hO.preimage (continuous_id.sub continuous_const), ?_, fun h' hh => h h' (h2 hh)⟩
  show g - g ∈ O
  rw [sub_self]
  exact h1

theorem continuous_single_graev :
    letI := (graevNorm Y).toNormedAddCommGroup
    Continuous fun x : Y => (Finsupp.single x 1 : Y →₀ ℤ) := by
  let := (graevNorm Y).toNormedAddCommGroup
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  rw [dist_eq_norm, NNReal.coe_one, one_mul]
  have h := gnorm_nsmul_le x y 1
  rw [one_smul, Nat.cast_one, one_mul] at h
  exact h

end GraevZeroDim

/-! ## The criterion for the free Abelian group -/

namespace GraevZeroDim

open Topology Filter Set

variable {Y : Type*} [MetricSpace Y]

/-- The condition `Separated` is necessary for the free Abelian group. -/
theorem separated_of_zeroDimensional_graev (hY : ∀ x y : Y, dist x y ≤ 1)
    (h : letI := (graevNorm Y).toNormedAddCommGroup; ZeroDimensionalSpace (Y →₀ ℤ)) : Separated Y := by
  let := (graevNorm Y).toNormedAddCommGroup
  have : ZeroDimensionalSpace (Y →₀ ℤ) := h
  have h1 : {g : Y →₀ ℤ | gnorm g < 1} ∈ 𝓝 (0 : Y →₀ ℤ) :=
    mem_nhds_graev.2 ⟨1, one_pos, fun g hg => by rwa [sub_zero] at hg⟩
  obtain ⟨O, ⟨hOc, hO1⟩, hO⟩ := (nhds_basis_isClopen (0 : Y →₀ ℤ)).mem_iff.1 h1
  obtain ⟨δ₀, hδ₀, h2⟩ := mem_nhds_graev.1 (hOc.2.mem_nhds hO1)
  set δ := min δ₀ 1 with hδdef
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have h3 : ∀ g : Y →₀ ℤ, gnorm g < δ → g ∈ O := fun g hg =>
    h2 g (by rw [sub_zero]; exact lt_of_lt_of_le hg (min_le_left _ _))
  refine ⟨4 / δ, fun s hs => ?_⟩
  by_cases hs1 : 1 < 4 / δ * s
  · exact ⟨univ, isClopen_univ, subset_univ _, fun p _ => (hY p.1 p.2).trans_lt hs1⟩
  · rw [not_lt] at hs1
    have hCs : 0 < 4 / δ * s := by positivity
    set n := ⌈1 / (4 / δ * s)⌉₊ with hn
    have hn1 : 1 / (4 / δ * s) ≤ n := Nat.le_ceil _
    have hn2 : (n : ℝ) < 1 / (4 / δ * s) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hcont : Continuous fun p : Y × Y => n • (Finsupp.single p.1 1 - Finsupp.single p.2 1 : Y →₀ ℤ) :=
      ((continuous_single_graev.comp continuous_fst).sub (continuous_single_graev.comp continuous_snd)).nsmul n
    refine ⟨(fun p : Y × Y => n • (Finsupp.single p.1 1 - Finsupp.single p.2 1 : Y →₀ ℤ)) ⁻¹' O, hOc.preimage hcont,
      fun p hp => ?_, fun p hp => ?_⟩
    · refine h3 _ ((gnorm_nsmul_le p.1 p.2 n).trans_lt ?_)
      have hp' : dist p.1 p.2 ≤ s := hp
      have h4 : (n : ℝ) * dist p.1 p.2 ≤ n * s := mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg n)
      have h5 : 1 / (4 / δ * s) * s = δ / 4 := by field_simp
      have h6 : s ≤ δ / 4 := by
        have : 4 / δ * s = 4 * s / δ := by ring
        rw [this, div_le_iff₀ hδ] at hs1
        linarith
      nlinarith
    · by_contra hcon
      have hp' : 4 / δ * s ≤ dist p.1 p.2 := not_lt.1 hcon
      have h4 := le_gnorm_nsmul p.1 p.2 n
      have h5 : gnorm (n • (Finsupp.single p.1 1 - Finsupp.single p.2 1 : Y →₀ ℤ)) < 1 := hO hp
      have h6 : (1 : ℝ) ≤ n * dist p.1 p.2 := by
        have h7 : (1 : ℝ) ≤ n * (4 / δ * s) := by
          rw [div_le_iff₀ hCs] at hn1
          linarith
        exact h7.trans (mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg n))
      rw [min_eq_left h6] at h4
      linarith

/-- **The criterion for the free Abelian group.** For a metric with distances at most `1`, the free Abelian group with the Graev
norm has a base of clopen sets if and only if the metric satisfies the condition `Separated`. -/
theorem zeroDimensional_graev_iff {Y : Type*} [MetricSpace Y] (hY : ∀ x y : Y, dist x y ≤ 1) :
    (letI := (graevNorm Y).toNormedAddCommGroup; ZeroDimensionalSpace (Y →₀ ℤ)) ↔ Separated Y := by
  refine ⟨separated_of_zeroDimensional_graev hY, fun h => ?_⟩
  obtain ⟨C, K, q, hq⟩ := exists_rounding hY h
  exact zeroDimensional_graev_of_rounding hq

end GraevZeroDim

/-! ## The results for both groups -/

namespace GraevZeroDim

open Uniformity Topology

/-- **Corollary 2.** For a metric with distances at most `1`, the free group with the topology of the Graev norm has a base of
clopen sets if and only if the free Abelian group with the Graev norm has one. -/
theorem zeroDimensional_free_iff_graev {Y : Type*} [MetricSpace Y] (hY : ∀ x y : Y, dist x y ≤ 1) :
    @ZeroDimensionalSpace (FreeGroup Y) (freeTopology Y) ↔
      (letI := (graevNorm Y).toNormedAddCommGroup; ZeroDimensionalSpace (Y →₀ ℤ)) :=
  (zeroDimensional_free_iff hY).trans (zeroDimensional_graev_iff hY).symm

/-- **Corollary 3.** Every Hausdorff uniformity with a countable base of sets that are clopen in `X × X` comes from a metric with
distances at most `1` for which the free group and the free Abelian group with the Graev norm have bases of clopen sets. -/
theorem exists_metric_zeroDimensional_both {X : Type*} [u : UniformSpace X] [T0Space X] [(𝓤 X).IsCountablyGenerated]
    (hW : ∀ s ∈ 𝓤 X, ∃ t ∈ 𝓤 X, IsClopen t ∧ t ⊆ s) :
    ∃ m : MetricSpace X, m.toUniformSpace = u ∧ (∀ x y : X, @dist X m.toDist x y ≤ 1) ∧
      @ZeroDimensionalSpace (FreeGroup X) (@freeTopology X m) ∧
      (letI := m; letI := (graevNorm X).toNormedAddCommGroup; ZeroDimensionalSpace (X →₀ ℤ)) := by
  obtain ⟨m, rfl, h1, h2⟩ := exists_metric_separated hW
  exact ⟨m, rfl, h1, (zeroDimensional_free_iff h1).2 ⟨3, h2⟩, (zeroDimensional_graev_iff h1).2 ⟨3, h2⟩⟩

end GraevZeroDim

#print axioms GraevZeroDim.zeroDimensional_graev_iff
#print axioms GraevZeroDim.zeroDimensional_free_iff
#print axioms GraevZeroDim.zeroDimensional_free_iff_graev
#print axioms GraevZeroDim.exists_metric_zeroDimensional_both
#print axioms GraevZeroDim.exists_complete
