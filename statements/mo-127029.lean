import Mathlib

/-!
# Memory of uniformly random Dyck paths

Source: https://mathoverflow.net/questions/127029
Credit: @max-x-x

The source asks for a bound on the change in the probability of one step
when the first k steps are fixed. The prefix must have a Dyck completion.
The step index i is zero-based, so i - k steps lie between the prefix and
this step, and 2*n - i steps remain just before it.

The two terms in the minimum apply respectively near the final endpoint
and when both ends of the suffix are distant. They imply the requested
asymptotic statement when k/n and k/(i+1) tend to zero.
-/

namespace OMA.S_mo_127029

abbrev Paths (n : ℕ) := { w : DyckWord // w.semilength = n }

def step {n : ℕ} (w : Paths n) (i : Fin (2 * n)) : DyckStep :=
  w.val.toList.get (i.cast (by rw [← w.val.two_mul_semilength_eq_length, w.property]))

def withPrefix {n k : ℕ} (hk : k ≤ 2 * n) (initial : Fin k → DyckStep) :
    Finset (Paths n) :=
  Finset.univ.filter fun w => ∀ j : Fin k, step w (j.castLE hk) = initial j

noncomputable def stepProbability {n : ℕ} (paths : Finset (Paths n))
    (i : Fin (2 * n)) (x : DyckStep) : ℝ :=
  ((paths.filter fun w => step w i = x).card : ℝ) / paths.card

theorem main : ∀ (n k : ℕ) (hk : k ≤ 2 * n) (initial : Fin k → DyckStep)
    (i : Fin (2 * n)) (x : DyckStep), k ≤ i.val → (withPrefix hk initial).Nonempty →
    let R := 2 * n - k
    let L := 2 * n - i.val
    let s := i.val - k
    |stepProbability (withPrefix hk initial) i x - stepProbability Finset.univ i x| ≤
      min ((k : ℝ) * L / (2 * R))
        ((k : ℝ) / (2 * R) + 8 / Real.sqrt (↑(min s L + 1) : ℝ)) := by
  sorry

end OMA.S_mo_127029
