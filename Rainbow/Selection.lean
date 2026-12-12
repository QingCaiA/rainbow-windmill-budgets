import Rainbow.Frequency
import Rainbow.SmallRow

/-! Find a star whose colour occurs on few lists, and whose centre is
incident to no small edge with a frequently listed colour. -/
open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T R U : Finset V} {B I : Finset C} {b A : ℕ}
  {c : V → V → C} {D E : V → Finset C} {v u : V} {r : C}

lemma listed_star (H : Caps c S B b A) (G : Guard c S D E) (ht : T ⊆ S)
    (big : 1000000*b < T.card) :
    ∃ v ∈ T, ∃ r, T.card < 400*(nbr c T {r} v).card ∧
      T.card * (mentions D T r).card ≤ 1000000*A ∧
      ∀ u ∈ nbr c S B v, c v u ∉ frequent D T := by
  obtain ⟨U,ut,half,clean⟩ := centres H G ht big
  let P := heavy D T A
  let I := (U.biUnion (palette c U)) \ P
  let s := T.card / 400
  have pos := H.pos
  have low : b ≤ s := by unfold s; omega
  by_cases found : ∃ x ∈ U, ∃ i ∈ I, s < (nbr c U {i} x).card
  · obtain ⟨v,hv,r,hr,h⟩ := found
    have k : (nbr c U {r} v).card ≤ (nbr c T {r} v).card :=
      card_le_card (filter_subset_filter _ ut)
    refine ⟨v,ut hv,r,?_,light (mem_sdiff.mp hr).2,clean v hv⟩
    unfold s at h
    omega
  push_neg at found
  have row (x : V) (hx : x ∈ U) : T.card ≤ 5*(nbr c T P x).card := by
    have z := spoke_bound H G (ht (ut hx)) (ut.trans ht) found hx low
    have j : U.erase x ⊆ nbr c U I x ∪ nbr c T P x := by
      intro y hy
      obtain ⟨ne,mem⟩ := mem_erase.mp hy
      by_cases p : c x y ∈ P
      · exact mem_union_right _ (mem_nbr.mpr ⟨ut mem,ne.symm,p⟩)
      exact mem_union_left _ (mem_nbr.mpr ⟨mem,ne.symm,mem_sdiff.mpr
        ⟨mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hy⟩,p⟩⟩)
    have a := (card_le_card j).trans (card_union_le _ _)
    have b1 := card_erase_add_one hx
    unfold s at z
    omega
  have sum : U.card*T.card ≤ 5*mass c T P := by
    calc
      _ = ∑ _x ∈ U, T.card := by simp
      _ ≤ ∑ x ∈ U, 5*(nbr c T P x).card := sum_le_sum row
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (row_sum_le Subset.rfl ut c P)
  have a : 1000000*mass c T P ≤ 24*T.card^2 := heavy_mass H G ht
  exfalso
  nlinarith only [sum,a,Nat.mul_le_mul_right T.card half,
    Nat.mul_pos (show 0 < T.card by omega) (show 0 < T.card by omega)]

/-- All rare colours on a single list together rule out few leaves. -/
lemma rare_union (G : Guard c S D E) (T : Finset V) (u : V) :
    10000 * ((D u \ frequent D T).biUnion (mentions D T)).card ≤ 12*T.card := by
  let I := D u \ frequent D T
  calc
    _ ≤ 10000 * (∑ i ∈ I, (mentions D T i).card) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i ∈ I, 10000 * (mentions D T i).card := mul_sum ..
    _ ≤ ∑ _i ∈ I, T.card := sum_le_sum fun i hi => rare (mem_sdiff.mp hi).2
    _ = I.card*T.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans (G.size u))

end Rainbow
