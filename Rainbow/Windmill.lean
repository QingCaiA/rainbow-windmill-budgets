import Rainbow.Trail
import Rainbow.Blocks
import Mathlib.Data.Fintype.Card

/-!
# Rainbow windmills and local transversals

A blade is a triangle with a prescribed centre. Mark the two other
vertices in the left summand and the three colours in the right one.
Disjointness of these sets imposes both kinds of distinctness globally.
-/

open Finset
namespace Rainbow

variable {V C : Type*} {S T : Finset V} {c : V → V → C}
  {t : ℕ} {v : V} {p : V × V}

/-- The two outer vertices and three colours of a triangle are distinct
within their respective types. Neither outer vertex is the centre. -/
structure Blade (c : V → V → C) (S : Finset V) (v : V) (p : V × V) : Prop where
  left : p.1 ∈ S
  right : p.2 ∈ S
  vl : v ≠ p.1
  vr : v ≠ p.2
  lr : p.1 ≠ p.2
  spokes : c v p.1 ≠ c v p.2
  first : c v p.1 ≠ c p.1 p.2
  second : c v p.2 ≠ c p.1 p.2

noncomputable def marks (c : V → V → C) (v : V) (p : V × V) : Finset (V ⊕ C) := by
  classical
  exact {Sum.inl p.1, Sum.inl p.2, Sum.inr (c v p.1),
    Sum.inr (c v p.2), Sum.inr (c p.1 p.2)}

theorem Blade.five (h : Blade c S v p) : (marks c v p).card = 5 := by
  classical
  simp [marks, h.lr, h.spokes, h.first, h.second]

/-- A packing with specified centre. Its membership in S is imposed by Fan. -/
def FanAt (c : V → V → C) (S : Finset V) (v : V) (t : ℕ) : Prop :=
  ∃ f : Fin t → V × V, (∀ i, Blade c S v (f i)) ∧
    ∀ i j, i ≠ j → Disjoint (marks c v (f i)) (marks c v (f j))

/-- A non-induced copy of t triangles sharing just the centre, with
all 3t edge colours different. No condition is placed on other edges. -/
def Fan (c : V → V → C) (S : Finset V) (t : ℕ) : Prop :=
  ∃ v ∈ S, FanAt c S v t

theorem Fan.mono (h : Fan c S t) (sub : S ⊆ T) : Fan c T t := by
  obtain ⟨v,hv,f,H,d⟩ := h
  exact ⟨v,sub hv,f,fun i =>
    { H i with left := sub (H i).left, right := sub (H i).right },d⟩

/-- At one centre, butterfly avoidance is exactly intersection of
every pair of five-element sets. -/
theorem butterfly_iff :
    ¬ FanAt c S v 2 ↔ ∀ p, Blade c S v p → ∀ r, Blade c S v r →
      ∃ z, z ∈ marks c v p ∧ z ∈ marks c v r := by
  constructor
  · intro bad p hp r hr
    by_contra hb
    have d : Disjoint (marks c v p) (marks c v r) :=
      disjoint_left.mpr (fun z hz hz' => hb ⟨z,hz,hz'⟩)
    apply bad
    refine ⟨fun i => if i = 0 then p else r,?_,?_⟩
    · intro i
      dsimp only
      split <;> assumption
    intro i j ne
    have two : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases two i with rfl|rfl <;> rcases two j with rfl|rfl
    · exact (ne rfl).elim
    · exact d
    · exact d.symm
    · exact (ne rfl).elim
  · rintro h ⟨f,b,d⟩
    obtain ⟨_,a,e⟩ := h _ (b 0) _ (b 1)
    exact disjoint_left.mp (d 0 1 (by decide)) a e

private theorem extend_fan {f : Fin t → V × V} (b : ∀ i, Blade c S v (f i))
    (d : ∀ i j, i ≠ j → Disjoint (marks c v (f i)) (marks c v (f j)))
    (hp : Blade c S v p) (clean : ∀ i, Disjoint (marks c v p) (marks c v (f i))) :
    FanAt c S v (t+1) := by
  let g : Fin (t+1) → V × V := Fin.cases p f
  refine ⟨g,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hp
    | succ j => simpa [g] using b j
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact fun h => (h rfl).elim
  · rename_i j
    intro _
    simpa [g] using clean j
  · rename_i i
    intro _
    simpa [g] using (clean i).symm
  · rename_i i j
    intro h
    simpa [g] using d i j (fun eq => h (congrArg Fin.succ eq))

private theorem cover_centre (bad : ¬ FanAt c S v t) :
    ∃ (X : Finset V) (D : Finset C), X.card ≤ 2*(t-1) ∧ D.card ≤ 3*(t-1) ∧
      ∀ p, Blade c S v p → p.1 ∈ X ∨ p.2 ∈ X ∨ c v p.1 ∈ D ∨
        c v p.2 ∈ D ∨ c p.1 p.2 ∈ D := by
  classical
  induction t with
  | zero =>
    exfalso
    exact bad ⟨Fin.elim0,fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ t ih =>
    by_cases a : FanAt c S v t
    · obtain ⟨f,b,d⟩ := a
      let L := fun i => ({(f i).1,(f i).2} : Finset V)
      let R := fun i => ({c v (f i).1,c v (f i).2,c (f i).1 (f i).2} : Finset C)
      let X := univ.biUnion L
      let D := univ.biUnion R
      refine ⟨X,D,?_,?_,?_⟩
      · apply (card_biUnion_le_card_mul univ L 2 ?_).trans
        · simp [mul_comm]
        intro i _
        simp [L,(b i).lr]
      · apply (card_biUnion_le_card_mul univ R 3 ?_).trans
        · simp [mul_comm]
        intro i _
        simp [R,(b i).spokes,(b i).first,(b i).second]
      intro p hp
      by_contra! no
      apply bad
      apply extend_fan b d hp
      intro i
      have hL : L i ⊆ X := fun z hz => mem_biUnion.mpr ⟨i,mem_univ i,hz⟩
      have hR : R i ⊆ D := fun z hz => mem_biUnion.mpr ⟨i,mem_univ i,hz⟩
      apply disjoint_left.mpr
      intro z hz he
      simp only [marks,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl
      · exact no.1 (hL (by simpa [L,marks] using he))
      · exact no.2.1 (hL (by simpa [L,marks] using he))
      · exact no.2.2.1 (hR (by simpa [R,marks] using he))
      · exact no.2.2.2.1 (hR (by simpa [R,marks] using he))
      · exact no.2.2.2.2 (hR (by simpa [R,marks] using he))
    obtain ⟨X,D,xv,dc,h⟩ := ih a
    exact ⟨X,D,by omega,by omega,h⟩

/-- A maximal packing of fewer than t blades at each centre supplies
a local list of at most 2(t-1) vertices and 3(t-1) colours. -/
theorem fan_transversals (bad : ¬ Fan c S t) :
    ∃ (X : V → Finset V) (D : V → Finset C),
      (∀ v, (X v).card ≤ 2*(t-1)) ∧ (∀ v, (D v).card ≤ 3*(t-1)) ∧
      ∀ v ∈ S, ∀ p, Blade c S v p → p.1 ∈ X v ∨ p.2 ∈ X v ∨ c v p.1 ∈ D v ∨
        c v p.2 ∈ D v ∨ c p.1 p.2 ∈ D v := by
  classical
  have each (v : V) : ∃ (X : Finset V) (D : Finset C),
      X.card ≤ 2*(t-1) ∧ D.card ≤ 3*(t-1) ∧
      ∀ _ : v ∈ S, ∀ p, Blade c S v p → p.1 ∈ X ∨ p.2 ∈ X ∨ c v p.1 ∈ D ∨
        c v p.2 ∈ D ∨ c p.1 p.2 ∈ D := by
    by_cases h : v ∈ S
    · obtain ⟨X,D,a,b,f⟩ := cover_centre (c := c) (v := v) (t := t) (S := S)
        (fun q => bad ⟨v,h,q⟩)
      exact ⟨X,D,a,b,fun _ => f⟩
    exact ⟨∅,∅,by simp,by simp,fun hv => (h hv).elim⟩
  choose X D h using each
  exact ⟨X,D,fun v => (h v).1, fun v => (h v).2.1, fun v => (h v).2.2⟩

theorem fan_blocks (bad : ¬ Fan c S t) (ht : 1 ≤ t) :
    ∃ X D, Blocks c S (3*t) X D := by
  obtain ⟨X,D,xv,dc,hit⟩ := fan_transversals bad
  refine ⟨X,D,fun v => (xv v).trans (by omega),fun v => (dc v).trans (by omega),?_⟩
  intro v hv u hu y hy vu vy uy a b e
  exact hit v hv (u,y) ⟨hu,hy,vu,vy,uy,a,b,e⟩

theorem fan_ring (sym : ∀ x y, c x y = c y x) (ht : 1 ≤ t)
    (h : Fan c S t) : RingIn c S ∅ 3 := by
  classical
  obtain ⟨v,hv,f,b,_⟩ := h
  let p := f ⟨0,ht⟩
  have w : Blade c S v p := b _
  have a := (Trail.start c ∅ hv).step w.left
    (by simp [verts,w.vl.symm]) (by simp) (by simp [links])
  have d := a.step w.right
    (by rw [verts_snoc]; simp [verts,w.vr.symm,w.lr.symm]) (by simp)
    (by simp [links_snoc,links,w.first.symm])
  apply d.close (by simp)
  rw [links_snoc, links_snoc]
  simp [links,sym p.2 v,w.spokes.symm,w.second]

end Rainbow
