import Rainbow.Windmill
import Rainbow.Graph
import Rainbow.Four
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# The windmill as a simple undirected graph

The vertex none is the centre. At index i, the vertices marked false
and true form the two ends of the outer edge.
-/

noncomputable section
namespace Rainbow.Graph
open Finset

def Wind (t : ℕ) (x y : Option (Fin t × Bool)) : Prop :=
  x.elim (y.elim False (fun _ => True))
    (fun a => y.elim True (fun b => a.1 = b.1 ∧ a.2 ≠ b.2))

noncomputable instance windDec (t : ℕ) : DecidableRel (Wind t) := by
  rintro (_|⟨i,a⟩) (_|⟨j,b⟩) <;> simp only [Wind,Option.elim] <;> infer_instance

theorem wind_sym (t : ℕ) : ∀ x y, Wind t x y → Wind t y x := by
  rintro (_|⟨i,a⟩) (_|⟨j,b⟩) <;> simp [Wind,eq_comm,ne_comm]

theorem wind_loop (t : ℕ) : ∀ x, ¬ Wind t x x := by
  rintro (_|⟨i,a⟩) <;> simp [Wind]

variable {t : ℕ} {V C : Type*} {c : V → V → C}

private abbrev Node (t : ℕ) := Option (Fin t × Bool)
private noncomputable abbrev l (i : Fin t) : Node t := some (i,false)
private noncomputable abbrev r (i : Fin t) : Node t := some (i,true)

private def arc (i : Fin t) (x y : Node t) : Prop :=
  (x = none ∧ y = l i) ∨ (x = none ∧ y = r i) ∨ (x = l i ∧ y = r i)

private theorem wind_cases {x y : Node t} (h : Wind t x y) :
    ∃ i, arc i x y ∨ arc i y x := by
  rcases x with _ | ⟨i,a⟩ <;> rcases y with _ | ⟨j,b⟩
  · exact False.elim h
  · refine ⟨j,Or.inl ?_⟩
    cases b <;> simp [arc,l,r]
  · refine ⟨i,Or.inr ?_⟩
    cases a <;> simp [arc,l,r]
  · change i = j ∧ a ≠ b at h
    obtain ⟨rfl,ne⟩ := h
    refine ⟨i,?_⟩
    cases a <;> cases b <;> simp_all [arc,l,r]

private theorem arc_wind {i : Fin t} {x y : Node t} (h : arc i x y) : Wind t x y := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Wind,l,r]

private noncomputable def ends (f : Node t → V) (i : Fin t) := (f (l i), f (r i))

private theorem ink_arc {f : Node t → V} {i : Fin t} {d : C} :
    Sum.inr d ∈ marks c (f none) (ends f i) ↔
      ∃ x y, arc i x y ∧ c (f x) (f y) = d := by
  classical
  simp only [marks,ends,mem_insert,mem_singleton,reduceCtorEq,Sum.inr.injEq,
    false_or]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨_,_,Or.inl ⟨rfl,rfl⟩,rfl⟩
    · exact ⟨_,_,Or.inr (Or.inl ⟨rfl,rfl⟩),rfl⟩
    · exact ⟨_,_,Or.inr (Or.inr ⟨rfl,rfl⟩),rfl⟩
  · rintro ⟨x,y,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩),rfl⟩ <;> simp

private theorem vertex_mark {f : Node t → V} {i : Fin t} {x : V} :
    Sum.inl x ∈ marks c (f none) (ends f i) ↔
      ∃ a, f (some (i,a)) = x := by
  classical
  simp [marks,ends,l,r,eq_comm]

private theorem oriented_wind {f : Node t → V}
    (sym : ∀ x y, c x y = c y x)
    (matchArc : ∀ i j, ∀ x y u w, arc i x y → arc j u w →
      c (f x) (f y) = c (f u) (f w) → x = u ∧ y = w)
    {x y u w : Node t} (h : Wind t x y) (k : Wind t u w)
    (eq : c (f x) (f y) = c (f u) (f w)) :
    (x = u ∧ y = w) ∨ (x = w ∧ y = u) := by
  obtain ⟨i,a|a⟩ := wind_cases h <;> obtain ⟨j,b|b⟩ := wind_cases k
  · exact Or.inl (matchArc i j _ _ _ _ a b eq)
  · exact Or.inr (matchArc i j _ _ _ _ a b (eq.trans (sym _ _)))
  · exact Or.inr (matchArc i j _ _ _ _ a b ((sym _ _).trans eq)).symm
  · exact Or.inl (matchArc i j _ _ _ _ a b ((sym _ _).trans (eq.trans (sym _ _)))).symm

private theorem copy_fan [Fintype V] (h : Copy c univ (Wind t)) : Fan c univ t := by
  classical
  obtain ⟨f,inj,prop⟩ := h
  have one : Function.Injective f := fun _ _ eq => inj (mem_univ _) (mem_univ _) eq
  have edge {x y u w} (xy : Wind t x y) (uw : Wind t u w) :=
    prop x (mem_univ _) y (mem_univ _) xy u (mem_univ _) w (mem_univ _) uw
  refine ⟨f none,mem_univ _,ends f,?_,?_⟩
  · intro i
    have a : Wind t none (l i) := trivial
    have b : Wind t none (r i) := trivial
    have d : Wind t (l i) (r i) := by simp [Wind,l,r]
    refine ⟨mem_univ _,mem_univ _,?_,?_,?_,?_,?_,?_⟩
    · intro eq
      have := one eq
      simp [ends,l] at this
    · intro eq
      have := one eq
      simp [ends,r] at this
    · intro eq
      have := one eq
      simp [ends,l,r] at this
    · intro eq
      have := edge a b eq
      simp [l,r] at this
    · intro eq
      have := edge a d eq
      simp [l,r] at this
    · intro eq
      have := edge b d eq
      simp [l,r] at this
  intro i j ne
  apply disjoint_left.mpr
  rintro (x|d) u w
  · obtain ⟨a,ha⟩ := vertex_mark.mp u
    obtain ⟨b,hb⟩ := vertex_mark.mp w
    exact ne (congrArg Prod.fst (Option.some.inj (one (ha.trans hb.symm))))
  · obtain ⟨x,y,a,ha⟩ := ink_arc.mp u
    obtain ⟨z,s,b,hb⟩ := ink_arc.mp w
    have e := edge (arc_wind a) (arc_wind b) (ha.trans hb.symm)
    rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [l,r,ne] at e

private theorem fan_copy [Fintype V] (sym : ∀ x y, c x y = c y x)
    (h : Fan c univ t) : Copy c univ (Wind t) := by
  classical
  obtain ⟨v,_,p,b,d⟩ := h
  let f : Node t → V := fun x => x.elim v fun a => cond a.2 (p a.1).2 (p a.1).1
  have read (i : Fin t) : ends f i = p i := rfl
  have dis (i j : Fin t) (ne : i ≠ j) :
      Disjoint (marks c (f none) (ends f i)) (marks c (f none) (ends f j)) := by
    rw [read,read]
    exact d i j ne
  refine ⟨f,?_,?_⟩
  · rintro (_|⟨i,a⟩) _ (_|⟨j,g⟩) _ eq
    · rfl
    · cases g
      · exact ((b j).vl eq).elim
      · exact ((b j).vr eq).elim
    · cases a
      · exact ((b i).vl eq.symm).elim
      · exact ((b i).vr eq.symm).elim
    by_cases ij : i = j
    · subst j
      cases a <;> cases g
      · rfl
      · exact ((b i).lr eq).elim
      · exact ((b i).lr eq.symm).elim
      · rfl
    exact (disjoint_left.mp (dis i j ij) (vertex_mark.mpr ⟨a,eq⟩)
      (vertex_mark.mpr ⟨g,rfl⟩)).elim
  intro x _ y _ xy u _ w _ uw eq
  refine oriented_wind sym ?_ xy uw eq
  intro i j x y u w a k equal
  have ij : i = j := by
    by_contra ne
    exact disjoint_left.mp (dis i j ne) (ink_arc.mpr ⟨_,_,a,equal⟩)
      (ink_arc.mpr ⟨_,_,k,rfl⟩)
  subst j
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact ((b i).spokes equal).elim
  · exact ((b i).first equal).elim
  · exact ((b i).spokes equal.symm).elim
  · exact ⟨rfl,rfl⟩
  · exact ((b i).second equal).elim
  · exact ((b i).first equal.symm).elim
  · exact ((b i).second equal.symm).elim
  · exact ⟨rfl,rfl⟩

/-- The tagged formulation and an ordinary undirected rainbow copy agree. -/
theorem wind_iff {V C : Type*} {c : V → V → C} (sym : ∀ x y, c x y = c y x)
    [Fintype V] (t : ℕ) : Graph.Copy c univ (Wind t) ↔ Fan c univ t :=
  ⟨copy_fan,fan_copy sym⟩

theorem butterfly_degeneracy : DegeneracyTwo (Wind 2) univ := by
  constructor
  · intro T _ ne
    by_cases h : ∃ u : Fin 2 × Bool, some u ∈ T
    · obtain ⟨u,hu⟩ := h
      have cap : ∀ z : Fin 2 × Bool, (univ.filter (Wind 2 (some z))).card ≤ 2 := by decide
      exact ⟨_,hu,(card_le_card (filter_subset_filter _ (subset_univ _))).trans (cap u)⟩
    have sub : T ⊆ {none} := by
      rintro (_|z) hz
      · simp
      · exact (h ⟨z,hz⟩).elim
    obtain ⟨x,hx⟩ := ne
    refine ⟨x,hx,(card_filter_le _ _).trans ((card_le_card sub).trans ?_)⟩
    simp
  · exact ⟨univ,Subset.rfl,univ_nonempty,by decide⟩

theorem butterfly_not_sparse : ¬ Sparse (Wind 2) univ := by
  intro h
  have two := degree_two h (by decide) none (mem_univ _)
  exact (by decide : (univ.filter (Wind 2 none)).card ≠ 2) two

end Rainbow.Graph
