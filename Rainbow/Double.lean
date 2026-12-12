import Rainbow.Counts

/-! Account for small edges marked at both ends and orient the remainder
towards an endpoint where the edge colour is unmarked. -/

open Finset
namespace Rainbow

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
variable {c : V → V → C} {S : Finset V} {B : Finset C}
variable {D : V → Finset C} {b A q : ℕ}

noncomputable def doubleMass (c : V → V → C) (S : Finset V) (B : Finset C)
    (D : V → Finset C) :=
  ((pairs c S B).filter fun e => c e.1 e.2 ∈ D e.1 ∧ c e.1 e.2 ∈ D e.2).card

noncomputable def targets (c : V → V → C) (S : Finset V) (B : Finset C)
    (D : V → Finset C) (v : V) :=
  (nbr c S B v).filter fun u => c v u ∉ D u

private lemma double_cost {n m e : ℕ} (hb : 1 ≤ b) (ns : n^2 ≤ b^3)
    (h₁ : e ≤ m^2) (h₂ : e ≤ 2*b) : n*e ≤ 2*b^2*m := by
  rcases le_total (n*m) (b^2) with h | h
  · calc
      _ ≤ n*m^2 := Nat.mul_le_mul_left _ h₁
      _ = n*m*m := by ring
      _ ≤ b^2*m := Nat.mul_le_mul_right _ h
      _ ≤ _ := by rw [mul_assoc]; omega
  · have h' : n ≤ b*m := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < b^2 from pow_pos hb _)
      calc
        _ ≤ n*m*n := Nat.mul_le_mul_right _ h
        _ = n^2*m := by ring
        _ ≤ b^3*m := Nat.mul_le_mul_right _ ns
        _ = _ := by ring
    calc
      _ ≤ b*m*(2*b) := Nat.mul_le_mul h' h₂
      _ = _ := by ring

theorem double_bound (H : Caps c S B b A) (size : ∀ v, (D v).card ≤ q)
    (ns : S.card^2 ≤ b^3) : doubleMass c S B D ≤ 4*q*b^2 := by
  by_cases hz : S.card = 0
  · simp [card_eq_zero.mp hz, doubleMass, pairs]
  let U := fun i : C => S.filter fun v => i ∈ D v
  have hU : (∑ i ∈ B, (U i).card) ≤ S.card*q := by
    calc
      _ = ∑ v ∈ S, (B.filter fun i => i ∈ D v).card := by
        simp only [U, card_eq_sum_ones, sum_filter]
        rw [sum_comm]
      _ ≤ ∑ _v ∈ S, q := by
        apply sum_le_sum
        intro v _
        exact (card_le_card fun _ hi => (mem_filter.mp hi).2).trans (size v)
      _ = _ := by simp
  let E := (pairs c S B).filter fun e => c e.1 e.2 ∈ D e.1 ∧ c e.1 e.2 ∈ D e.2
  have hE : (E : Set (V × V)).MapsTo (fun e => c e.1 e.2) B := by
    rintro ⟨x,y⟩ h
    exact (mem_pairs.mp (mem_filter.mp h).1).2.2.2
  have hmass : E.card ≤ ∑ i ∈ B, mass c (U i) {i} := by
    rw [card_eq_sum_card_fiberwise hE]
    apply sum_le_sum
    intro i _
    apply card_le_card
    rintro ⟨x,y⟩ h
    obtain ⟨hxy, hi⟩ := mem_filter.mp h
    obtain ⟨hp, hx, hy⟩ := mem_filter.mp hxy
    obtain ⟨xs, ys, ne, _⟩ := mem_pairs.mp hp
    subst i
    exact mem_pairs.mpr ⟨mem_filter.mpr ⟨xs,hx⟩, mem_filter.mpr ⟨ys,hy⟩, ne, mem_singleton_self _⟩
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hz)
  calc
    _ ≤ S.card * ∑ i ∈ B, mass c (U i) {i} := Nat.mul_le_mul_left _ hmass
    _ ≤ ∑ i ∈ B, 2*b^2*(U i).card := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      exact double_cost H.pos ns (mass_le c (U i) {i})
        ((mass_mono (filter_subset _ S) Subset.rfl).trans (H.small i hi))
    _ ≤ 2*b^2*(S.card*q) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hU
    _ = S.card * (2*q*b^2) := by ring
    _ ≤ _ := by gcongr; omega

theorem targets_cover (H : Caps c S B b A) (D : V → Finset C) :
    mass c S B ≤ doubleMass c S B D + 2*∑ v ∈ S, (targets c S B D v).card := by
  let E := (pairs c S B).filter fun e => c e.1 e.2 ∈ D e.1 ∧ c e.1 e.2 ∈ D e.2
  let L := (pairs c S B).filter fun e => c e.1 e.2 ∉ D e.1
  let R := (pairs c S B).filter fun e => c e.1 e.2 ∉ D e.2
  have hsub : pairs c S B ⊆ E ∪ (L ∪ R) := by
    rintro ⟨x,y⟩ h
    by_cases hx : c x y ∈ D x
    · by_cases hy : c x y ∈ D y
      · exact mem_union_left _ (mem_filter.mpr ⟨h,hx,hy⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨h,hy⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h,hx⟩))
  have hswap : L.card = R.card := by
    apply card_bijective Prod.swap (Equiv.prodComm V V).bijective
    rintro ⟨x,y⟩
    simp only [L, R, mem_filter, mem_pairs, Prod.swap_prod_mk]
    rw [H.sym x y, ne_comm, and_left_comm (a := x ∈ S) (b := y ∈ S)]
  have hrows : R.card = ∑ v ∈ S, (targets c S B D v).card := by
    simp only [R, targets, pairs, nbr, card_eq_sum_ones, sum_filter, sum_product]
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply (card_union_le _ _).trans
  rw [hswap, hrows, two_mul]

end Rainbow
