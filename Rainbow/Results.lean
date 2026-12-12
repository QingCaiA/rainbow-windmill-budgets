import Rainbow.FanThreshold
import Rainbow.FanBound
import Rainbow.FanBudget
import Rainbow.FanGraph

/-!
# Prescribed colour counts for butterflies and friendship graphs

The final statements use the undirected graph convention of the cycle project.
The two-sided order is determined for two blades. For more blades there
is a gap between the two bounds.
-/

open Filter Finset
namespace Rainbow

theorem fan_witness (t : ℕ) : ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
    let n := ⌊cubeScale k / L⌋₊
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c → Fan c univ t := by
  obtain ⟨L,pos,h⟩ := fan_budget (fanConst t) (by unfold fanConst; exact Nat.succ_pos _)
  refine ⟨L,pos,?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with k hk kp
  obtain ⟨_,b,A,w,B,ws,bp,ba,wa,wb,ca,ns,large⟩ := hk
  refine ⟨w,ws,any_budget kp w ws,?_⟩
  rintro c ⟨sym,hw⟩
  have H : Caps c univ B b A :=
    ⟨sym,bp,ba,fun i => (hw i).le.trans (Nat.mul_le_mul_left _ (wa i)),
      fun i hi => (hw i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩
  have hm : mass c univ B = 2 * ∑ i ∈ B, w i := by
    rw [mass_sum, mul_sum]
    exact sum_congr rfl fun i _ => hw i
  by_contra bad
  have z := fan_bound H bad (by simpa using ca) (by simpa using ns)
  omega

namespace Graph

theorem wind_universal (t k N : ℕ) :
    Universal univ (Wind t) k N ↔ FanUniversal t k N := by
  constructor
  · intro h n hn w hw
    obtain ⟨c,hs,hc,bad⟩ := h n hn w hw
    exact ⟨c,⟨hs,hc⟩,mt (wind_iff hs t).mpr bad⟩
  · intro h n hn w hw
    obtain ⟨c,⟨hs,hc⟩,bad⟩ := h n hn w hw
    exact ⟨c,hs,hc,mt (wind_iff hs t).mp bad⟩

/-- For the butterfly, the lower and upper estimates have the same order. -/
theorem butterfly : ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Universal univ (Wind 2) k n} N ∧
      scale k / 1000000000000 < N ∧ (N:ℝ) ≤ 801*scale k := by
  simp_rw [wind_universal]
  exact butterfly_threshold

/-- Every fixed positive number of blades admits a superlinear lower bound. -/
theorem friendship (t : ℕ) (ht : 1 ≤ t) : ∃ L : ℕ, 0 < L ∧
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, IsLeast {n | Universal univ (Wind t) k n} N ∧
      cubeScale k / L < N ∧ (N:ℝ) ≤ 801*scale k := by
  classical
  simp_rw [wind_universal]
  obtain ⟨L,hL,hit⟩ := fan_witness t
  refine ⟨L,hL,?_⟩
  filter_upwards [fan_upper,hit,scale_large.eventually (eventually_ge_atTop 1)]
    with k hu hl hs
  have up := hu t ht
  have ex : ∃ N : ℕ, FanUniversal t k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_,?_⟩
  · apply (Nat.floor_lt (by unfold cubeScale; positivity)).mp
    by_contra! low
    obtain ⟨w,ws,_,force⟩ := hl
    obtain ⟨c,m,free⟩ := Nat.find_spec ex _ low w ws
    exact free (force c m)
  · have hn : (Nat.find ex : ℝ) ≤ ↑⌈800 * scale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 800 * scale k)
    linarith only [hn,h,hs]

end Graph
end Rainbow
