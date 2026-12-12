import Rainbow.Incidence

/-! The star has few exceptions in the entire host S. -/
open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T R U : Finset V} {B I : Finset C} {b A q m : ℕ}
  {c : V → V → C} {D : V → Finset C} {v u : V} {r : C}

namespace Petals

lemma listed_star (H : Caps c S B b A) (G : Lists c S q D) (ht : T ⊆ S)
    (hq : 12 ≤ q) (hm : 100*q ≤ m) (cap : A*S.card ≤ b^3)
    (big : m^2*b < T.card) :
    ∃ v ∈ T, ∃ r, T.card < 16*q*(nbr c T {r} v).card ∧
      T.card^2 * (mentions D S r).card ≤ m*b^3 ∧
      ∀ u ∈ nbr c S B v, c v u ∉ frequent D T m := by
  obtain ⟨U,ut,half,clean⟩ := centres H G ht (by omega : 4*q ≤ m) big
  let P := popular D S T.card b m
  let I := (U.biUnion (palette c U)) \ P
  let s := T.card / (16*q)
  have pos := H.pos
  have qq : 0 < 16*q := by omega
  have low : b ≤ s := by
    apply (Nat.le_div_iff_mul_le qq).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (show 16*q ≤ m^2 by nlinarith)).trans big.le
  by_cases found : ∃ x ∈ U, ∃ i ∈ I, s < (nbr c U {i} x).card
  · obtain ⟨v,hv,r,hr,h⟩ := found
    have k : (nbr c U {r} v).card ≤ (nbr c T {r} v).card :=
      card_le_card (filter_subset_filter _ ut)
    refine ⟨v,ut hv,r,?_,light (mem_sdiff.mp hr).2,clean v hv⟩
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul qq).mp (h.trans_le k)
  push_neg at found
  have row (x : V) (hx : x ∈ U) : T.card ≤ 5*(nbr c T P x).card := by
    have z := listed_spokes H G hq (ht (ut hx)) (ut.trans ht) found hx low
    have j : U.erase x ⊆ nbr c U I x ∪ nbr c T P x := by
      intro y hy
      obtain ⟨ne,mem⟩ := mem_erase.mp hy
      by_cases p : c x y ∈ P
      · exact mem_union_right _ (mem_nbr.mpr ⟨ut mem,ne.symm,p⟩)
      exact mem_union_left _ (mem_nbr.mpr ⟨mem,ne.symm,mem_sdiff.mpr
        ⟨mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hy⟩,p⟩⟩)
    have a := (card_le_card j).trans (card_union_le _ _)
    have b1 := card_erase_add_one hx
    have h1 : s*(16*q) ≤ T.card := Nat.div_mul_le_self _ _
    have h2 : 10 ≤ T.card := by nlinarith [show 10 ≤ m^2 by nlinarith]
    linarith only [half,a,b1,z,h1,h2]
  have sum : U.card*T.card ≤ 5*mass c T P := by
    calc
      _ = ∑ _x ∈ U, T.card := by simp
      _ ≤ ∑ x ∈ U, 5*(nbr c T P x).card := sum_le_sum row
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (row_sum_le Subset.rfl ut c P)
  have tp : 0 < T.card := by omega
  have sp := tp.trans_le (card_le_card ht)
  have a : m*mass c T P ≤ 2*q*T.card^2 := heavy_mass H G ht sp cap m
  exfalso
  have w : T.card^2 ≤ 10*mass c T P := by
    linarith only [sum,Nat.mul_le_mul_right T.card half]
  have z : 0 < q*T.card^2 := by positivity
  linarith only [a,z,Nat.mul_le_mul_left m w,Nat.mul_le_mul_right (T.card^2) hm]

end Petals
end Rainbow
