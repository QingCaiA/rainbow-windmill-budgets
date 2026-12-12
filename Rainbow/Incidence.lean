import Rainbow.Frequency
import Rainbow.SmallRow

/-! Local list frequencies and global exceptions for larger windmills. -/
open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq C]
  {S T R U : Finset V} {B I : Finset C} {b A q m : ℕ}
  {c : V → V → C} {D : V → Finset C} {v u : V} {r : C}

namespace Petals
lemma mentions_total (G : Lists c S q D) (T : Finset V) (I : Finset C) :
    (∑ i ∈ I, (mentions D T i).card) ≤ T.card*q := by
  calc
    _ = ∑ y ∈ T, (I.filter fun i => i ∈ D y).card := by
      simp only [mentions, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _y ∈ T, q := by
      apply sum_le_sum
      intro y _
      exact (card_le_card (show I.filter (fun i => i ∈ D y) ⊆ D y from
        fun _ hi => (mem_filter.mp hi).2)).trans (G.size y)
    _ = _ := by simp

noncomputable def frequent (D : V → Finset C) (T : Finset V) (m : ℕ) :=
  (T.biUnion D).filter fun i => T.card < m * (mentions D T i).card

lemma rare {i : C} (h : i ∉ frequent D T m) :
    m * (mentions D T i).card ≤ T.card := by
  by_contra! he
  apply h
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (mentions D T i).card by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e, mul_zero] at he
    omega)
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2⟩,he⟩

lemma frequent_card (G : Lists c S q D) (T : Finset V) (ht : 0 < T.card) :
    (frequent D T m).card ≤ (m*q) := by
  let I := frequent D T m
  have a : I.card*T.card ≤ T.card*(m*q) := by
    calc
      _ = ∑ _i ∈ I, T.card := by simp
      _ ≤ ∑ i ∈ I, m*(mentions D T i).card :=
        sum_le_sum (fun _ hi => le_of_lt (mem_filter.mp hi).2)
      _ ≤ m*(T.card*q) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (mentions_total G T I)
      _ = _ := by ring
  rw [mul_comm T.card] at a
  exact Nat.le_of_mul_le_mul_right a ht

lemma rare_union [DecidableEq V] (G : Lists c S q D) (T : Finset V) (u : V) :
    m * ((D u \ frequent D T m).biUnion (mentions D T)).card ≤ q*T.card := by
  let I := D u \ frequent D T m
  calc
    _ ≤ m * (∑ i ∈ I, (mentions D T i).card) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i ∈ I, m * (mentions D T i).card := mul_sum ..
    _ ≤ ∑ _i ∈ I, T.card := sum_le_sum fun i hi => rare (mem_sdiff.mp hi).2
    _ = I.card*T.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans (G.size u))

noncomputable def popular (D : V → Finset C) (S : Finset V) (x b m : ℕ) :=
  (S.biUnion D).filter fun i => m*b^3 < x^2 * (mentions D S i).card

lemma light {i : C} (h : i ∉ popular D S T.card b m) :
    T.card^2 * (mentions D S i).card ≤ m*b^3 := by
  by_contra! he
  apply h
  have p : 0 < (mentions D S i).card := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z, mul_zero] at he
    omega
  obtain ⟨y,hy⟩ := card_pos.mp p
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2⟩,he⟩

variable [DecidableEq V]

lemma heavy_mass (H : Caps c S B b A) (G : Lists c S q D) (ht : T ⊆ S) (pos : 0 < S.card) (cap : A*S.card ≤ b^3) (m : ℕ) :
    m*mass c T (popular D S T.card b m) ≤ 2*q*T.card^2 := by
  let I := popular D S T.card b m
  have f : I.card*(m*b^3) ≤ T.card^2*(S.card*q) := by
    calc
      _ = ∑ _i ∈ I, m*b^3 := by simp
      _ ≤ ∑ i ∈ I, T.card^2*(mentions D S i).card :=
        sum_le_sum (fun _ hi => le_of_lt (mem_filter.mp hi).2)
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (mentions_total G S I)
  have g := mass_bound c T I A (fun i _ => (H.sub ht Subset.rfl).all i)
  change m*mass c T I ≤ _
  apply Nat.le_of_mul_le_mul_right _ pos
  linarith only [f,Nat.mul_le_mul_left (I.card*m) cap,Nat.mul_le_mul_left (m*S.card) g]

/-- Delete possible centres incident to a small edge of a frequent colour
even if its other endpoint is outside T. -/
lemma centres (H : Caps c S B b A) (G : Lists c S q D) (ht : T ⊆ S)
    (hm : 4*q ≤ m) (big : m^2*b < T.card) :
    ∃ U ⊆ T, T.card ≤ 2*U.card ∧
      ∀ x ∈ U, ∀ u ∈ nbr c S B x, c x u ∉ frequent D T m := by
  let I := B ∩ frequent D T m
  let U := T.filter fun x => (nbr c S I x).card = 0
  have sub : U ⊆ T := filter_subset _ _
  have pos := H.pos
  have lim : I.card ≤ (m*q) := (card_le_card inter_subset_right).trans
    (frequent_card G T (by omega))
  have drop : (T \ U).card ≤ (m*q) * (2*b) := by
    calc
      _ = ∑ _x ∈ T \ U, 1 := by simp
      _ ≤ ∑ x ∈ T \ U, (nbr c S I x).card := by
        apply sum_le_sum
        intro x hx
        obtain ⟨a,d⟩ := mem_sdiff.mp hx
        exact Nat.one_le_iff_ne_zero.mpr (fun e => d (mem_filter.mpr ⟨a,e⟩))
      _ ≤ mass c S I := row_sum_le Subset.rfl (sdiff_subset.trans ht) c I
      _ ≤ I.card*(2*b) := mass_bound c S I b fun i hi => H.small i (mem_inter.mp hi).1
      _ ≤ _ := Nat.mul_le_mul_right _ lim
  have h := card_sdiff_add_card_eq_card sub
  have a : 2*(m*q*(2*b)) ≤ m^2*b := by nlinarith only [Nat.mul_le_mul_right (m*b) hm]
  refine ⟨U,sub,by omega,?_⟩
  intro x hx u hu he
  obtain ⟨us,ne,d⟩ := mem_nbr.mp hu
  have w : u ∈ nbr c S I x := mem_nbr.mpr ⟨us,ne,mem_inter.mpr ⟨d,he⟩⟩
  exact (ne_of_gt (card_pos.mpr ⟨u,w⟩)) (mem_filter.mp hx).2

end Petals
end Rainbow
