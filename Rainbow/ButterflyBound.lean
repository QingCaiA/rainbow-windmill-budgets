import Rainbow.ButterflyStep
import Rainbow.Harmonic

/-!
# A bound for the number of small-colour edges

The first sum counts full rows at the active vertices. The second counts
only edges induced by the inactive vertices. The logarithmic calculation
follows Rainbow.Harmonic from the cycle project.
-/
open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T R U : Finset V} {B I : Finset C} {b A : ℕ}
  {c : V → V → C} {D E : V → Finset C} {v u : V} {r : C}

private lemma log_step (x y z L : ℝ)
    (hy : 0 < y) (hxy : y+1 = x) (hL : 0 ≤ L) (hz : x*z ≤ L) :
    z ≤ L * (Real.log x - Real.log y) := by
  have hx : 0 < x := by linarith
  have he := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at he
  have ht := mul_le_mul_of_nonneg_right he hx.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne', one_mul] at ht
  have h : 1 ≤ (Real.log x - Real.log y) * x := by linarith only [ht,hxy]
  apply le_of_mul_le_mul_right _ hx
  linarith only [mul_le_mul_of_nonneg_left h hL, hz]

omit [DecidableEq V] in
private lemma log_sub (ht : T ⊆ S) : Real.log T.card ≤ Real.log S.card := by
  by_cases a : T.card = 0
  · rw [a,Nat.cast_zero,Real.log_zero]
    by_cases h : S.card = 0
    · simp [h]
    exact Real.log_nonneg (by exact_mod_cast (Nat.pos_of_ne_zero h))
  exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero a))
    (Nat.cast_le.mpr (card_le_card ht))

theorem active_sum (H : Caps c S B b A) (G : Guard c S D E)
    (ht : T ⊆ S) (yes : ∀ y ∈ T, Active B E y) :
    (∑ y ∈ T, ((nbr c S B y).card : ℝ)) ≤
      100000000*(b:ℝ)^2 + 250000000*A*(1+Real.log T.card) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases sm : T.card ≤ 1000000*b
    · have hlog : 0 ≤ Real.log T.card := by
        simpa using log_sub (empty_subset T)
      apply le_add_of_le_of_nonneg _ (by positivity)
      have total : (∑ y ∈ T, (nbr c S B y).card) ≤ 100000000*b^2 := by
        calc
          _ ≤ ∑ _y ∈ T, 100*b := sum_le_sum fun y hy => small_row H G (ht hy)
          _ = T.card*(100*b) := by simp
          _ ≤ (1000000*b)*(100*b) := Nat.mul_le_mul_right _ sm
          _ = _ := by ring
      exact_mod_cast total
    obtain ⟨v,hv,step⟩ := butterfly_step H G ht Subset.rfl (lt_of_not_ge sm) (Or.inr yes)
    have h := ih (T.erase v) (erase_ssubset hv) ((erase_subset _ _).trans ht)
      (fun y hy => yes y (mem_erase.mp hy).2)
    have e := card_erase_add_one hv
    have p := H.pos
    have inc := log_step T.card (T.erase v).card (nbr c S B v).card (250000000*A)
      (by exact_mod_cast (show 0 < (T.erase v).card by omega))
      (by exact_mod_cast e) (by positivity) (by exact_mod_cast step)
    rw [← add_sum_erase _ _ hv]
    linarith only [h,inc]

/-- Oriented mass is twice the number of undirected edges. -/
theorem butterfly_bound (H : Caps c S B b A) (bad : ¬ Fan c S 2) :
    (mass c S B : ℝ) ≤ 2*(1000000000000*(b:ℝ)^2 + 500000000*A*(1+Real.log S.card)) := by
  classical
  obtain ⟨D,E,G⟩ := guards H.sym bad
  let T := S.filter fun v => ¬ Active B E v
  have ht : T ⊆ S := filter_subset _ _
  have inside := harmonic H.sym T B (1000000*b) (250000000*A)
    (fun U hu big => butterfly_step H G (hu.trans ht) (hu.trans ht) big
      (Or.inl ⟨Subset.rfl,fun _ hw => (mem_filter.mp (hu hw)).2⟩))
  have outside := active_sum H G (T := S \ T) sdiff_subset (by
    intro y hy
    obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
    exact of_not_not fun h => yn (mem_filter.mpr ⟨ys,h⟩))
  have drop : (mass c S B : ℝ) ≤ mass c T B + 2*∑ y ∈ S \ T, ((nbr c S B y).card : ℝ) := by
    exact_mod_cast mass_drop H.sym B ht
  push_cast at inside
  linarith only [drop,inside,outside,sq_nonneg (b:ℝ),
    mul_le_mul_of_nonneg_left (log_sub ht) (Nat.cast_nonneg (α := ℝ) A),
    mul_le_mul_of_nonneg_left (log_sub (show S \ T ⊆ S from sdiff_subset))
      (Nat.cast_nonneg (α := ℝ) A)]

end Rainbow
