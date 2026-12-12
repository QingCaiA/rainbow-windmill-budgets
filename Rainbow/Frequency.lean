import Rainbow.Guard
import Rainbow.Counts

/-! Two counts for local lists of colours. Frequencies are recomputed in T. -/
open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq C]
  {S T R U : Finset V} {B I : Finset C} {b A : ℕ}
  {c : V → V → C} {D E : V → Finset C} {v u : V} {r : C}

noncomputable def mentions (D : V → Finset C) (T : Finset V) (i : C) :=
  T.filter fun y => i ∈ D y

lemma mentions_total (G : Guard c S D E) (T : Finset V) (I : Finset C) :
    (∑ i ∈ I, (mentions D T i).card) ≤ T.card*12 := by
  calc
    _ = ∑ y ∈ T, (I.filter fun i => i ∈ D y).card := by
      simp only [mentions, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _y ∈ T, 12 := by
      apply sum_le_sum
      intro y _
      exact (card_le_card (show I.filter (fun i => i ∈ D y) ⊆ D y from
        fun _ hi => (mem_filter.mp hi).2)).trans (G.size y)
    _ = _ := by simp

noncomputable def frequent (D : V → Finset C) (T : Finset V) :=
  (T.biUnion D).filter fun i => T.card < 10000 * (mentions D T i).card

lemma rare {i : C} (h : i ∉ frequent D T) :
    10000 * (mentions D T i).card ≤ T.card := by
  by_contra! he
  apply h
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (mentions D T i).card by omega)
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2⟩,he⟩

lemma frequent_card (G : Guard c S D E) (T : Finset V) (ht : 0 < T.card) :
    (frequent D T).card ≤ 120000 := by
  let I := frequent D T
  have a : I.card*T.card ≤ T.card*120000 := by
    calc
      _ = ∑ _i ∈ I, T.card := by simp
      _ ≤ ∑ i ∈ I, 10000*(mentions D T i).card :=
        sum_le_sum (fun _ hi => le_of_lt (mem_filter.mp hi).2)
      _ ≤ 10000*(T.card*12) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (mentions_total G T I)
      _ = _ := by ring
  rw [mul_comm T.card] at a
  exact Nat.le_of_mul_le_mul_right a ht

noncomputable def heavy (D : V → Finset C) (T : Finset V) (A : ℕ) :=
  (T.biUnion D).filter fun i => 1000000*A < T.card * (mentions D T i).card

lemma light {i : C} (h : i ∉ heavy D T A) :
    T.card * (mentions D T i).card ≤ 1000000*A := by
  by_contra! he
  apply h
  have p : 0 < (mentions D T i).card := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z, mul_zero] at he
    omega
  obtain ⟨y,hy⟩ := card_pos.mp p
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2⟩,he⟩

variable [DecidableEq V]

lemma heavy_mass (H : Caps c S B b A) (G : Guard c S D E) (ht : T ⊆ S) :
    1000000*mass c T (heavy D T A) ≤ 24*T.card^2 := by
  let I := heavy D T A
  have f : I.card*(1000000*A) ≤ T.card*(T.card*12) := by
    calc
      _ = ∑ _i ∈ I, 1000000*A := by simp
      _ ≤ ∑ i ∈ I, T.card*(mentions D T i).card :=
        sum_le_sum (fun _ hi => le_of_lt (mem_filter.mp hi).2)
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (mentions_total G T I)
  have g := mass_bound c T I A (fun i _ => (H.sub ht Subset.rfl).all i)
  change 1000000*mass c T I ≤ _
  linarith only [f,g]

lemma row_sum_le (ht : T ⊆ S) (hu : U ⊆ S) (c : V → V → C) (I : Finset C) :
    (∑ x ∈ U, (nbr c T I x).card) ≤ mass c S I := by
  rw [mass_rows]
  exact le_trans (sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ ht))
    (sum_le_sum_of_subset hu)

/-- Delete possible centres incident to a small edge of a frequent colour
even if its other endpoint is outside T. -/
lemma centres (H : Caps c S B b A) (G : Guard c S D E) (ht : T ⊆ S)
    (big : 1000000*b < T.card) :
    ∃ U ⊆ T, T.card ≤ 2*U.card ∧
      ∀ x ∈ U, ∀ u ∈ nbr c S B x, c x u ∉ frequent D T := by
  let I := B ∩ frequent D T
  let U := T.filter fun x => (nbr c S I x).card = 0
  have sub : U ⊆ T := filter_subset _ _
  have pos := H.pos
  have lim : I.card ≤ 120000 := (card_le_card inter_subset_right).trans
    (frequent_card G T (by omega))
  have drop : (T \ U).card ≤ 120000 * (2*b) := by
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
  refine ⟨U,sub,by omega,?_⟩
  intro x hx u hu he
  obtain ⟨us,ne,d⟩ := mem_nbr.mp hu
  have w : u ∈ nbr c S I x := mem_nbr.mpr ⟨us,ne,mem_inter.mpr ⟨d,he⟩⟩
  exact (ne_of_gt (card_pos.mpr ⟨u,w⟩)) (mem_filter.mp hx).2

end Rainbow
