module

public import Mathlib

@[expose] public section

/-!
# The sign in Campbell–Currie–Rampersad's equation (11) for Thue–Morse

J. M. Campbell, J. Currie, N. Rampersad, *Reduced complexities for sequences over finite
alphabets*, arXiv:2509.16034, Section 3: for the reduced abelian complexity ρ of the
Thue–Morse word, |ρ(4n+2) − ρ(4n)| ∈ {0, 1}, and the paper leaves the sign of
ρ(4n+2) − ρ(4n) as an open problem.

The statements below are the formalization of the result stated earlier in the published
manuscript IS-MM-redab-tm (Ideosphere, Sep 2026): the sign rule, the closed form, the
recursion and the unboundedness of ρ.
-/

namespace ThueMorseSign


/-- The Thue–Morse word, indexed from 0: parity of the binary digit sum. -/
def tm : ℕ → Bool
  | 0 => false
  | (n + 1) => if h : (n + 1) % 2 = 0 then tm ((n + 1) / 2) else !tm ((n + 1) / 2)
decreasing_by all_goals omega

/-- Letter change between positions j and j+1. -/
def d (j : ℕ) : ℕ := if tm j = tm (j + 1) then 0 else 1

/-- Number of letter changes in the Thue–Morse factor of length L+1 starting at s (L edges). -/
def alt (L s : ℕ) : ℕ := ∑ i ∈ Finset.range L, d (s + i)

/-- (lo L, hi L): explicit recursion for the least and greatest number of letter changes. -/
def lh : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (0, 1)
  | (n + 2) =>
    if h : (n + 2) % 2 = 0 then
      ((n + 2) - (lh ((n + 2) / 2)).2, (n + 2) - (lh ((n + 2) / 2)).1)
    else
      ((n + 2) - (lh ((n + 2) / 2 + 1)).2, (n + 2) - (lh ((n + 2) / 2)).1)
decreasing_by all_goals omega

/-- The set of letter-change counts of factors with L edges. -/
def A (L : ℕ) : Set ℕ := {a | ∃ s, alt L s = a}

/-- The factor of length L starting at position s. -/
def factor (L s : ℕ) : List Bool := (List.range L).map (fun i => tm (s + i))

/-- Run reduction: collapse each maximal run of equal letters to one letter. -/
def red (w : List Bool) : List Bool := w.destutter (· ≠ ·)

/-- Reduced abelian complexity (Campbell–Currie–Rampersad): the number of classes of length-L factors,
where v ~ w iff red v is a rearrangement of red w, i.e. they have the same multiset. -/
noncomputable def rho (L : ℕ) : ℕ :=
  Set.ncard (Set.range (fun s => ((red (factor L s) : List Bool) : Multiset Bool)))

/-- Alternating word of length r starting with b. -/
def alw : Bool → ℕ → List Bool
  | _, 0 => []
  | b, r + 1 => b :: alw (!b) r

/-- (number of `true`, number of `false`) in `alw b r`. -/
def key (b : Bool) (r : ℕ) : ℕ × ℕ := if b then ((r + 1) / 2, r / 2) else (r / 2, (r + 1) / 2)

/-- Multisets over Bool are determined by the two counts. -/
def φ (p : ℕ × ℕ) : Multiset Bool := Multiset.replicate p.1 true + Multiset.replicate p.2 false

/-- The finite set of class keys at length L+1. -/
def S (L : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc (lh L).1 (lh L).2).biUnion (fun a => {key true (a + 1), key false (a + 1)})

/-- Weight of run count r: 1 class if r is even, 2 classes if r is odd. -/
def w (r : ℕ) : ℕ := if r % 2 = 0 then 1 else 2

/-- b 0 = 1, b (j+1) = 4 b j + 1. -/
def b : ℕ → ℕ
  | 0 => 1
  | j + 1 => 4 * b j + 1

/-- **Alternation counts fill an explicit interval.** -/
theorem alternations_eq_Icc (L : ℕ) : A L = Set.Icc (lh L).1 (lh L).2 := by
  sorry

/-- **ρ as a weighted interval sum.** -/
theorem rho_succ (L : ℕ) : rho (L + 1) = ∑ a ∈ Finset.Icc (lh L).1 (lh L).2, w (a + 1) := by
  sorry

/-- **The sign of ρ(4n+2) − ρ(4n)** (open problem of Campbell–Currie–Rampersad, arXiv:2509.16034):
for n ≥ 1 it equals (hi n mod 2) − (lo n mod 2), with (lo n, hi n) = `lh n`. -/
theorem rho_sign (n : ℕ) (hn : 1 ≤ n) :
    (rho (4 * n + 2) : ℤ) - rho (4 * n) = ((lh n).2 % 2 : ℕ) - ((lh n).1 % 2 : ℕ) := by
  sorry

/-- **Closed form**: ρ(L+1) = (H − L + 1) + ⌊(H+2)/2⌋ − ⌊(L+1)/2⌋ with (L, H) = `lh L`. -/
theorem rho_closed (L : ℕ) :
    rho (L + 1) = ((lh L).2 + 1 - (lh L).1) + ((lh L).2 + 2) / 2 - ((lh L).1 + 1) / 2 := by
  sorry

/-- **ρ(4n) in terms of lo n, hi n** (cf. the paper's request for a recursion for ρ(4n)). -/
theorem rho_four_mul (n : ℕ) (hn : 1 ≤ n) :
    rho (4 * n) = ((lh n).2 + 2 - (lh n).1) + ((lh n).2 + 2) / 2 - (lh n).1 / 2 := by
  sorry

/-- **A recursion for ρ(4n) and ρ(4n+2)** in terms of ρ(n+1) and the endpoint parities. -/
theorem rho_four_mul_rec (n : ℕ) (hn : 1 ≤ n) :
    rho (4 * n) = rho (n + 1) + 1 + (lh n).1 % 2 ∧
    rho (4 * n + 2) = rho (n + 1) + 1 + (lh n).2 % 2 := by
  sorry

/-- **ρ is unbounded** (hence not k-automatic for any k). -/
theorem rho_unbounded (M : ℕ) : ∃ L, M < rho L := by
  sorry

end ThueMorseSign
