import Rainbow.FanStar
import Rainbow.Double

/-! Charge a row to the edges between its targets and its star leaves. -/
open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T R U : Finset V} {B I : Finset C} {b A q m : ℕ}
  {c : V → V → C} {D : V → Finset C} {v u : V} {r : C}

namespace Petals

private lemma leaf (H : Caps c S B b A) (G : Lists c S q D)
    (ht : T ⊆ S) (hv : v ∈ T) (hu : u ∈ nbr c S B v)
    (hr : r ∉ B) (alt : c v u ∉ D u ∧ r ∉ D u)
    {y : V} (hy : y ∈ nbr c T {r} v)
    (nr : r ∉ D y) (nd : c v u ∉ D y) (small : c u y ∉ B)
    (nf : c u y ∉ insert r (frequent D T m)) :
    y ∈ (D u \ frequent D T m).biUnion (mentions D T) := by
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
  have bu : Blade c S u (v,y) :=
    ⟨ht hv,ht yt,vu.symm,uy,vy,by simpa only [H.sym u v] using g.symm,
      by simpa only [H.sym u v,red] using a,by simpa only [red] using f⟩
  have iu := G.cover u us v (ht hv) y (ht yt) bu
  rw [H.sym u v,red] at iu
  exact mem_biUnion.mpr ⟨c u y,mem_sdiff.mpr ⟨(iu.resolve_left alt.1).resolve_right alt.2,
    fun i => nf (mem_insert_of_mem i)⟩,mem_filter.mpr ⟨yt,iy⟩⟩

private lemma many_leaves (H : Caps c S B b A) (G : Lists c S q D)
    (ht : T ⊆ S) (hv : v ∈ T) (hu : u ∈ nbr c S B v)
    (hq : 12 ≤ q) (hm : 100*q ≤ m) (wide : 16*q*(q+4) ≤ m)
    (big : m^2*b < T.card)
    (star : T.card < 16*q*(nbr c T {r} v).card)
    (cost : T.card^2 * (mentions D S r).card ≤ m*b^3)
    (clean : c v u ∉ frequent D T m)
    (alt : c v u ∉ D u ∧ r ∉ D u) :
    T.card ≤ m*(nbr c S (insert r (frequent D T m)) u).card := by
  let R := nbr c T {r} v
  let P := insert r (frequent D T m)
  let W := (D u \ frequent D T m).biUnion (mentions D T)
  have hr : r ∉ B := by
    intro h
    have k := (card_le_card (show R ⊆ nbr c S {r} v from filter_subset_filter _ ht)).trans
      (degree_bound H.sym (ht hv) (H.small _ h))
    change T.card < 16*q*R.card at star
    have h : 16*q*b ≤ m^2*b := Nat.mul_le_mul_right _ (by nlinarith)
    exact not_lt_of_ge h ((big.trans star).trans_le (Nat.mul_le_mul_left _ k))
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
  have tp : 0 < T.card := by omega
  have mp : 1 ≤ m := by omega
  have rr : m*(mentions D T r).card ≤ T.card := by
    have sub' : (mentions D T r).card ≤ (mentions D S r).card :=
      card_le_card (filter_subset_filter _ ht)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < T.card^2 by positivity)
    have z : m^2*b^3 ≤ T.card^3 := by
      have g : b ≤ T.card :=
        (Nat.le_mul_of_pos_left _ (show 0 < m^2 by positivity)).trans big.le
      linarith only [Nat.mul_le_mul big.le (Nat.mul_le_mul g g)]
    linarith only [z,Nat.mul_le_mul_left m
      ((Nat.mul_le_mul_left (T.card^2) sub').trans cost)]
  have ru : m*W.card ≤ q*T.card := rare_union G T u
  have z := listed_row H G hq (mem_nbr.mp hu).1
  have d := rare clean
  change T.card < 16*q*R.card at star
  change T.card ≤ m*(nbr c S P u).card
  have sb : m*(nbr c S B u).card ≤ T.card := by
    apply le_trans _ big.le
    linarith only [Nat.mul_le_mul_left m z,Nat.mul_le_mul_right (m*b) (show 2*q ≤ m by omega)]
  by_contra! e
  have loss : m*R.card ≤ (q+4)*T.card := by
    linarith only [Nat.mul_le_mul_left m a,rr,ru,d,sb,e]
  linarith only [Nat.mul_le_mul_left (16*q) loss,Nat.mul_le_mul_right T.card wide,
    Nat.mul_lt_mul_of_pos_left star mp]

noncomputable def rate (q m : ℕ) := m + 2*m*(m*q+1)

/-- At the selected vertex, count all unmarked targets in S, including
those outside the set T from which the vertex was selected. -/
theorem step (H : Caps c S B b A) (G : Lists c S q D) (ht : T ⊆ S)
    (hq : 12 ≤ q) (hm : 100*q ≤ m) (wide : 16*q*(q+4) ≤ m)
    (cap : A*S.card ≤ b^3) (big : m^2*b < T.card) :
    ∃ v ∈ T, T.card^2*(targets c S B D v).card ≤ rate q m*b^3 := by
  obtain ⟨v,hv,r,star,cost,clean⟩ := listed_star H G ht hq hm cap big
  let P := insert r (frequent D T m)
  let M := mentions D S r
  let Z := targets c S B D v \ M
  have zs : Z ⊆ S := sdiff_subset.trans ((filter_subset _ _).trans (filter_subset _ _))
  have hit (u : V) (hz : u ∈ Z) : T.card ≤ m*(nbr c S P u).card := by
    obtain ⟨e,w⟩ := mem_sdiff.mp hz
    obtain ⟨us,d⟩ := mem_filter.mp e
    exact many_leaves H G ht hv us hq hm wide big star cost (clean _ us)
      ⟨d,fun i => w (mem_filter.mpr ⟨zs hz,i⟩)⟩
  have cp : P.card ≤ m*q+1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right (frequent_card G T (by omega)) 1)
  have z : T.card*Z.card ≤ m*((m*q+1)*(2*A)) := by
    calc
      _ = ∑ _u ∈ Z, T.card := by simp [mul_comm]
      _ ≤ ∑ u ∈ Z, m*(nbr c S P u).card := sum_le_sum hit
      _ ≤ m*mass c S P := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (row_sum_le Subset.rfl zs c P)
      _ ≤ _ := Nat.mul_le_mul_left _ ((mass_bound _ _ _ _ (fun i _ => H.all i)).trans
        (Nat.mul_le_mul_right _ cp))
  have num : (targets c S B D v).card ≤ Z.card + M.card := card_le_card_sdiff_add_card
  refine ⟨v,hv,(Nat.mul_le_mul_left _ num).trans ?_⟩
  change T.card^2 * M.card ≤ m*b^3 at cost
  unfold rate
  linarith only [cost, Nat.mul_le_mul (card_le_card ht) z,
    Nat.mul_le_mul_left (2*m*(m*q+1)) cap]

end Petals
end Rainbow
