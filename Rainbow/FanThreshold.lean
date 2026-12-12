import Rainbow.ButterflyBound
import Rainbow.Simultaneous

/-!
# The least eventual threshold

The upper construction avoids every rainbow cycle. The lower obstruction
is a realizable vector at one order. No monotonicity in the order is assumed.
-/
namespace Rainbow
open Filter Finset

def FanUniversal (t k N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 →
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ ¬ Fan c univ t

theorem fan_upper :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → FanUniversal t k ⌈800 * scale k⌉₊ := by
  filter_upwards [upper, eventually_ge_atTop 1] with k hu hk
  intro t ht n hn w hw
  have hn' : 800 * scale k ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  obtain ⟨c,hs,he,hc⟩ := realize hk (hu n hn' w hw)
  exact ⟨c,⟨hs,he⟩,fun f => hc 3 le_rfl (fan_ring hs ht f)⟩

theorem butterfly_budget : ∀ᶠ k : ℕ in atTop,
    Budget 1000000000000 500000000 0 k ⌊scale k / 1000000000000⌋₊ := by
  simpa only [Nat.cast_ofNat] using
    budget_of_divisors 1000000000000 500000000 0 20000000000000 1000000000000
      (by decide) (by decide) (by decide) (by decide)

theorem butterfly_witness : ∀ᶠ k : ℕ in atTop,
    let n := ⌊scale k / 1000000000000⌋₊
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches w c → Fan c univ 2 := by
  filter_upwards [eventually_ge_atTop 1, butterfly_budget] with k hk hb
  obtain ⟨w,ws,ex,p⟩ := witness hk hb
  refine ⟨w,ws,ex,fun c h => ?_⟩
  obtain ⟨B,b,A,H,hm⟩ := p c h
  by_contra bad
  have n := butterfly_bound H bad
  rw [card_univ,Fintype.card_fin] at n
  push_cast at hm
  linarith only [hm,n]

theorem butterfly_threshold : ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | FanUniversal 2 k n} N ∧
      scale k / 1000000000000 < N ∧ (N:ℝ) ≤ 801*scale k := by
  classical
  filter_upwards [fan_upper,butterfly_witness,scale_large.eventually (eventually_ge_atTop 1)]
    with k hu hl hs
  have up := hu 2 (by decide)
  have ex : ∃ N : ℕ, FanUniversal 2 k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_,?_⟩
  · apply (Nat.floor_lt (by positivity)).mp
    by_contra! low
    obtain ⟨w,ws,_,hit⟩ := hl
    obtain ⟨c,m,free⟩ := Nat.find_spec ex _ low w ws
    exact free (hit c m)
  · have hn : (Nat.find ex : ℝ) ≤ ↑⌈800 * scale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 800 * scale k)
    linarith only [hn,h,hs]

end Rainbow
