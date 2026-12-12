import Rainbow.Guard
import Rainbow.Counts

/-!
# Degree in a collection of locally sparse colours

At a centre v discard spokes in its guard. Among the other spokes,
two of distinct colours require their joining edge to use a spoke
colour or a guard colour. Count both orientations of the joining edges.
-/

namespace Rainbow
open Finset
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S : Finset V} {B : Finset C} {c : V → V → C} {b A : ℕ}
  {D E : V → Finset C}

/-- A bounded list of colours meeting the triangles at every centre. -/
structure Lists (c : V → V → C) (S : Finset V) (q : ℕ) (D : V → Finset C) : Prop where
  size : ∀ v, (D v).card ≤ q
  cover : ∀ v ∈ S, ∀ u ∈ S, ∀ y ∈ S, Blade c S v (u,y) →
    c v u ∈ D v ∨ c v y ∈ D v ∨ c u y ∈ D v

omit [DecidableEq V] [DecidableEq C] in
/-- A listed vertex can be replaced by its spoke colour. -/
theorem fan_lists {t : ℕ} (bad : ¬ Fan c S t) :
    ∃ D, Lists c S (5*t+12) D := by
  classical
  obtain ⟨X,F,hx,hf,hit⟩ := fan_transversals bad
  let D := fun v => (X v).image (c v) ∪ F v
  refine ⟨D,?_,?_⟩
  · intro v
    apply (card_union_le _ _).trans
    have a := card_image_le (s := X v) (f := c v)
    have b := hx v
    have d := hf v
    omega
  intro v hv u _ y _ p
  rcases hit v hv (u,y) p with a|a|a|a|a
  · exact Or.inl (mem_union_left _ (mem_image_of_mem _ a))
  · exact Or.inr (Or.inl (mem_union_left _ (mem_image_of_mem _ a)))
  · exact Or.inl (mem_union_right _ a)
  · exact Or.inr (Or.inl (mem_union_right _ a))
  · exact Or.inr (Or.inr (mem_union_right _ a))

lemma listed_spokes (H : Caps c S B b A) {q : ℕ} (G : Lists c S q D) (hq : 12 ≤ q)
    {v : V} (hv : v ∈ S) {T : Finset V} (ht : T ⊆ S) {I : Finset C} {s : ℕ}
    (lim : ∀ x ∈ T, ∀ i ∈ I, (nbr c T {i} x).card ≤ s) (hvt : v ∈ T) (hs : b ≤ s) :
    (nbr c T I v).card ≤ 2*q*s := by
  let W := nbr c T (I \ D v) v
  let J := I ∩ D v
  have nt : nbr c T I v ⊆ W ∪ J.biUnion (fun i => nbr c T {i} v) := by
    intro x hx
    obtain ⟨a,e,d⟩ := mem_nbr.mp hx
    by_cases hd : c v x ∈ D v
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨_,mem_inter.mpr ⟨d,hd⟩,mem_nbr.mpr ⟨a,e,mem_singleton_self _⟩⟩)
    exact mem_union_left _ (mem_nbr.mpr ⟨a,e,mem_sdiff.mpr ⟨d,hd⟩⟩)
  have n0 : (nbr c T I v).card ≤ W.card + q*s := by
    apply (card_le_card nt).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_left
    apply (card_biUnion_le_card_mul J (fun i => nbr c T {i} v) s
      (fun i hi => lim v hvt _ (mem_inter.mp hi).1)).trans
    exact Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans (G.size v))
  have wt : W ⊆ T := filter_subset _ _
  let Q := fun x => nbr c T {c v x} x
  let Y := fun x => W.filter (fun y => x ∈ Q y)
  have room (x) (hx : x ∈ W) :
      W.card ≤ s + s + (Y x).card + (nbr c W (D v) x).card := by
    obtain ⟨xt,vx,h⟩ := mem_nbr.mp hx
    obtain ⟨xi,xd⟩ := mem_sdiff.mp h
    let P := nbr c T {c v x} v
    have cover : W ⊆ P ∪ Q x ∪ Y x ∪ nbr c W (D v) x := by
      intro y hy
      obtain ⟨yt,vy,d⟩ := mem_nbr.mp hy
      by_cases same : c v x = c v y
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_nbr.mpr ⟨yt,vy,mem_singleton.mpr same.symm⟩)))
      have xy : x ≠ y := fun e => same (congrArg (c v) e)
      by_cases first : c v x = c x y
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_nbr.mpr ⟨yt,xy,mem_singleton.mpr first.symm⟩)))
      by_cases second : c v y = c x y
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨hy,mem_nbr.mpr ⟨xt,xy.symm,mem_singleton.mpr ((H.sym _ _).trans second.symm)⟩⟩))
      have hit := G.cover v hv x (ht xt) y (ht yt)
        ⟨ht xt,ht yt,vx,vy,xy,same,first,second⟩
      exact mem_union_right _ (mem_nbr.mpr
        ⟨hy,xy,(hit.resolve_left xd).resolve_left (mem_sdiff.mp d).2⟩)
    apply (card_le_card cover).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_right
    exact (card_union_le _ _).trans (Nat.add_le_add (lim v hvt _ xi) (lim x xt _ xi))
  have col : (∑ x ∈ W, (Y x).card) ≤ W.card*s := by
    have flip : (∑ x ∈ W, (Y x).card) =
        ∑ y ∈ W, (W.filter (fun x => x ∈ Q y)).card := by
      simp only [Y,card_eq_sum_ones,sum_filter]
      rw [sum_comm]
    rw [flip]
    apply le_trans _ (sum_const_nat (s := W) (f := fun _ => s) (fun _ _ => rfl)).le
    apply sum_le_sum
    intro y hy
    apply le_trans _ (lim y (wt hy) _ (mem_sdiff.mp (mem_nbr.mp hy).2.2).1)
    exact card_le_card (fun x hx => (mem_filter.mp hx).2)
  have guard : mass c W (D v) ≤ 2*q*s^2 := by
    have h := H.sub (wt.trans ht) (show B ⊆ B from Subset.rfl)
    apply (mass_bound c W (D v) A (fun i _ => h.all i)).trans
    have ha : A ≤ s^2 := H.sq.trans (by gcongr)
    nlinarith only [Nat.mul_le_mul (G.size v) ha]
  have bound := sum_le_sum room
  rw [sum_add_distrib, sum_add_distrib, ← mass_rows] at bound
  simp only [sum_const, smul_eq_mul] at bound
  have w : W.card ≤ q*s := by
    by_contra! large
    nlinarith only [bound,col,guard,
      Nat.mul_lt_mul_of_pos_right large (by omega : 0 < W.card),
      Nat.mul_le_mul_right s large.le, Nat.mul_le_mul_right (s*W.card) hq,
      Nat.zero_le (s*W.card)]
  linarith only [n0,w]

lemma listed_row (H : Caps c S B b A) {q : ℕ} (G : Lists c S q D) (hq : 12 ≤ q)
    {v : V} (hv : v ∈ S) : (nbr c S B v).card ≤ 2*q*b :=
  listed_spokes H G hq hv Subset.rfl (fun _ hx _ hi =>
    degree_bound H.sym hx (H.small _ hi)) hv le_rfl

lemma spoke_bound (H : Caps c S B b A) (G : Guard c S D E)
    {v : V} (hv : v ∈ S) {T : Finset V} (ht : T ⊆ S) {I : Finset C} {s : ℕ}
    (lim : ∀ x ∈ T, ∀ i ∈ I, (nbr c T {i} x).card ≤ s) (hvt : v ∈ T) (hs : b ≤ s) :
    (nbr c T I v).card ≤ 100*s := by
  have L : Lists c S 12 D := ⟨G.size,G.cover⟩
  exact (listed_spokes H L le_rfl hv ht lim hvt hs).trans (by omega)

lemma small_row (H : Caps c S B b A) (G : Guard c S D E) {v : V} (hv : v ∈ S) :
    (nbr c S B v).card ≤ 100*b :=
  spoke_bound H G hv Subset.rfl (fun _ hx _ hi =>
    degree_bound H.sym hx (H.small _ hi)) hv le_rfl

end Rainbow
