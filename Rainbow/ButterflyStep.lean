import Rainbow.Selection

/-!
# Charging a star in the presence of changing local lists

On the common-colour side every leaf has a small colour common to its
rainbow triangles. On the other side it is the opposite endpoint of the
small edge that can avoid its spoke colour. Both cases use the same star.
-/
open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T R U : Finset V} {B I : Finset C} {b A : ℕ}
  {c : V → V → C} {D E : V → Finset C} {v u : V} {r : C}

def Active (B : Finset C) (E : V → Finset C) (y : V) : Prop :=
  ∃ d ∈ E y, d ∈ B

private lemma leaf (H : Caps c S B b A) (G : Guard c S D E)
    (ht : T ⊆ S) (hv : v ∈ T) (hu : u ∈ nbr c S B v)
    (hr : r ∉ B) (alt : (c v u ∉ E u ∧ r ∉ D u) ∨ ∀ y ∈ T, Active B E y)
    {y : V} (hy : y ∈ nbr c T {r} v)
    (nr : r ∉ D y) (nd : c v u ∉ D y) (small : c u y ∉ B)
    (nf : c u y ∉ insert r (frequent D T)) :
    y ∈ (D u \ frequent D T).biUnion (mentions D T) := by
  obtain ⟨us,vu,d⟩ := mem_nbr.mp hu
  obtain ⟨yt,vy,re⟩ := mem_nbr.mp hy
  have red := mem_singleton.mp re
  have uy : u ≠ y := fun e => hr (red ▸ (e ▸ d : c v y ∈ B))
  have a : c v u ≠ r := fun e => hr (e ▸ d)
  have f : c u y ≠ r := fun e => nf (mem_insert.mpr (.inl e))
  have g : c u y ≠ c v u := fun e => small (e.symm ▸ d)
  have bv : Blade c S y (v,u) :=
    ⟨ht hv,us,vy.symm,uy.symm,vu,by simpa only [H.sym y v,H.sym y u,red] using f.symm,
      by simpa only [H.sym y v,red] using a.symm,by simpa only [H.sym y u] using g⟩
  have iy : c u y ∈ D y := by
    have w := G.cover y (ht yt) v (ht hv) u us bv
    rw [H.sym y v, H.sym y u, red] at w
    exact (w.resolve_left nr).resolve_right nd
  rcases alt with ⟨e,h⟩|z
  · have bu : Blade c S u (v,y) :=
      ⟨ht hv,ht yt,vu.symm,uy,vy,by simpa only [H.sym u v] using g.symm,
        by simpa only [H.sym u v,red] using a,by simpa only [red] using f⟩
    have iu := G.avoid u us v (ht hv) y (ht yt) bu (by rwa [H.sym u v])
    rw [red] at iu
    exact mem_biUnion.mpr ⟨c u y,mem_sdiff.mpr ⟨iu.resolve_right h,
      fun i => nf (mem_insert_of_mem i)⟩,mem_filter.mpr ⟨yt,iy⟩⟩
  obtain ⟨i,ie,ib⟩ := z y yt
  have w := G.common y (ht yt) v (ht hv) u us bv i ie
  rw [H.sym y v, H.sym y u, red] at w
  rcases w with rfl|rfl|rfl
  · exact (hr ib).elim
  · exact (small ib).elim
  · exact (nd (G.sub y ie)).elim

private lemma many_leaves (H : Caps c S B b A) (G : Guard c S D E)
    (ht : T ⊆ S) (hv : v ∈ T) (hu : u ∈ nbr c S B v)
    (big : 1000000*b < T.card)
    (star : T.card < 400*(nbr c T {r} v).card)
    (cost : T.card * (mentions D T r).card ≤ 1000000*A)
    (clean : c v u ∉ frequent D T)
    (alt : (c v u ∉ E u ∧ r ∉ D u) ∨ ∀ y ∈ T, Active B E y) :
    T.card ≤ 1000*(nbr c S (insert r (frequent D T)) u).card := by
  let R := nbr c T {r} v
  let P := insert r (frequent D T)
  let W := (D u \ frequent D T).biUnion (mentions D T)
  have hr : r ∉ B := by
    intro h
    have k := (card_le_card (show R ⊆ nbr c S {r} v from filter_subset_filter _ ht)).trans
      (degree_bound H.sym (ht hv) (H.small _ h))
    change T.card < 400*R.card at star
    omega
  have sub : R ⊆ (((mentions D T r ∪ mentions D T (c v u)) ∪ nbr c S B u) ∪
      nbr c S P u) ∪ W := by
    intro y hy
    obtain ⟨yt,_,re⟩ := mem_nbr.mp hy
    have uy : u ≠ y := by
      intro e
      subst y
      exact hr ((mem_singleton.mp re) ▸ (mem_nbr.mp hu).2.2)
    by_cases nr : r ∈ D y
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_filter.mpr ⟨yt,nr⟩))))
    by_cases nd : c v u ∈ D y
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_filter.mpr ⟨yt,nd⟩))))
    by_cases sm : c u y ∈ B
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_nbr.mpr ⟨ht yt,uy,sm⟩)))
    by_cases z : c u y ∈ P
    · exact mem_union_left _ (mem_union_right _ (mem_nbr.mpr ⟨ht yt,uy,z⟩))
    exact mem_union_right _ (leaf H G ht hv hu hr alt hy nr nd sm z)
  have a := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _)) _))
  have rr : 10000*(mentions D T r).card ≤ T.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < T.card by omega)
    nlinarith only [cost,H.sq,Nat.mul_le_mul big.le big.le,Nat.zero_le (b^2)]
  have ru : 10000*W.card ≤ 12*T.card := rare_union G T u
  have z := small_row H G (mem_nbr.mp hu).1
  have d := rare clean
  change T.card < 400*R.card at star
  change T.card ≤ 1000*(nbr c S P u).card
  omega

/-- The two inductions differ only in their allowed targets U. -/
theorem butterfly_step (H : Caps c S B b A) (G : Guard c S D E)
    (ht : T ⊆ S) (hu : U ⊆ S) (big : 1000000*b < T.card)
    (alt : (U ⊆ T ∧ ∀ u ∈ U, ¬ Active B E u) ∨ ∀ y ∈ T, Active B E y) :
    ∃ v ∈ T, T.card*(nbr c U B v).card ≤ 250000000*A := by
  obtain ⟨v,hv,r,star,cost,clean⟩ := listed_star H G ht big
  let P := insert r (frequent D T)
  let M := mentions D T r
  let Z := nbr c U B v \ M
  have zs : Z ⊆ S := sdiff_subset.trans ((filter_subset _ _).trans hu)
  have hit (u : V) (hz : u ∈ Z) : T.card ≤ 1000*(nbr c S P u).card := by
    obtain ⟨e,w⟩ := mem_sdiff.mp hz
    obtain ⟨ut,vu,d⟩ := mem_nbr.mp e
    have us : u ∈ nbr c S B v := mem_nbr.mpr ⟨hu ut,vu,d⟩
    apply many_leaves H G ht hv us big star cost (clean _ us)
    rcases alt with ⟨sub,no⟩|z
    · exact Or.inl ⟨fun i => no u ut ⟨_,i,d⟩,fun i => w (mem_filter.mpr ⟨sub ut,i⟩)⟩
    · exact Or.inr z
  have cp : P.card ≤ 120001 :=
    (card_insert_le ..).trans (Nat.add_le_add_right (frequent_card G T (by omega)) 1)
  have z : T.card*Z.card ≤ 1000*(120001*(2*A)) := by
    calc
      _ = ∑ _u ∈ Z, T.card := by simp [mul_comm]
      _ ≤ ∑ u ∈ Z, 1000*(nbr c S P u).card := sum_le_sum hit
      _ ≤ 1000*mass c S P := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (row_sum_le Subset.rfl zs c P)
      _ ≤ _ := Nat.mul_le_mul_left _ ((mass_bound _ _ _ _ (fun i _ => H.all i)).trans
        (Nat.mul_le_mul_right _ cp))
  have num : (nbr c U B v).card ≤ Z.card + M.card := card_le_card_sdiff_add_card
  refine ⟨v,hv,(Nat.mul_le_mul_left _ num).trans ?_⟩
  rw [Nat.mul_add]
  change T.card * M.card ≤ 1000000*A at cost
  omega

end Rainbow
