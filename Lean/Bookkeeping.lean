import Init.Omega

/-!
# Bookkeeping for the sharp bound in Erdős problem 887

These lemmas verify the integer inequalities and local order argument in the
six-fiber equality case. The hypotheses encode the geometric calculations in
the written proof; this file does not formalize curves, Riemann–Hurwitz, Siegel,
Bombieri–Lang, the lower-bound construction, or the theorem about divisors.
Nonzero meromorphic functions have integer orders. The nonconstant
`s`-projection case used here rules out an identically zero root (a constant
component), and hence rules out an identically zero product.
-/

namespace Erdos887

/-- Doubled six-fiber Riemann–Hurwitz inequality and the fiber/zero budgets
force equality. Here `M` is the degree, `V,U` count odd/even-order zeros,
`b` counts boundary branch values, `A` counts poles of the projection,
and `S` counts the other boundary points in the six marked fibers. -/
theorem sixFiberSaturation
    (M V U Z b A S : Int)
    (hU : 0 ≤ U) (hS : 0 ≤ S)
    (hRH : 4 * M ≤ 2 * V + 2 * U + 2 * A + S + 2 * b - 8)
    (hBoundary : A + S + b ≤ 4)
    (hZeros : V + 2 * U ≤ Z) (hDegree : Z ≤ 2 * M) :
    U = 0 ∧ V = 2 * M ∧ Z = 2 * M ∧ S = 0 ∧ A + b = 4 := by
  omega

/-- Maximum total pole order forces equality separately at both ends.
`oy0` and `oyInf` are the orders of the discriminant term. -/
theorem boundarySaturation
    (p0 pInf oy0 oyInf : Int)
    (h0 : -2 * p0 ≤ oy0) (hInf : -2 * pInf ≤ oyInf)
    (hTotal : -oy0 - oyInf = 2 * (p0 + pInf)) :
    oy0 = -2 * p0 ∧ oyInf = -2 * pInf := by
  omega

/-- Exact order of the discriminant forces exact order of `x` in the
positive-pole case. The lower bound `min (2 * ox) oN ≤ -2 * p` is the
valuation inequality applied to `x² - N`. -/
theorem exactOrderOfX
    (p ox oN : Int) (hp : 0 < p) (hx : -p ≤ ox) (hN : -p ≤ oN)
    (hDiff : min (2 * ox) oN ≤ -2 * p) :
    ox = -p := by
  by_cases h : 2 * ox ≤ oN
  · rw [Int.min_eq_left h] at hDiff
    omega
  · have h' : oN ≤ 2 * ox := by omega
    rw [Int.min_eq_right h'] at hDiff
    omega

/-- At most one root can have a pole at a fixed boundary. The lower
bound on the sum's order comes from `s1+s2 = -2*x`; the product law
uses `s1*s2=N`. At a positive-pole boundary, the previous lemma gives
`ox=-p`. At a boundary with `p=0`, the product law alone suffices. -/
theorem atMostOnePole
    (p ox oN o1 o2 : Int)
    (hp : 0 ≤ p) (hx : -p ≤ ox) (hN : -p ≤ oN)
    (hDiff : min (2 * ox) oN ≤ -2 * p)
    (hSum : min o1 o2 ≤ ox) (hProd : o1 + o2 = oN) :
    0 ≤ o1 ∨ 0 ≤ o2 := by
  by_cases hp0 : p = 0
  · omega
  · have hxEq : ox = -p := exactOrderOfX p ox oN (by omega) hx hN hDiff
    by_cases h : o1 ≤ o2
    · rw [Int.min_eq_left h] at hSum
      omega
    · have h' : o2 ≤ o1 := by omega
      rw [Int.min_eq_right h'] at hSum
      omega

/-- Once even orders make the two ends unbranched, the six-fiber count
forces four poles, contradicting at most one over each end. The even-order
ramification criterion is a geometric input, expressed by `hEven`. -/
theorem sixFiberImpossible
    (M V U Z b A S A0 AInf p0 pInf oy0 oyInf : Int)
    (hU : 0 ≤ U) (hS : 0 ≤ S)
    (hRH : 4 * M ≤ 2 * V + 2 * U + 2 * A + S + 2 * b - 8)
    (hBoundary : A + S + b ≤ 4)
    (hZeros : V + 2 * U ≤ Z) (hDegree : Z ≤ 2 * M)
    (hM : M = p0 + pInf) (hZ : Z = -oy0 - oyInf)
    (h0 : -2 * p0 ≤ oy0) (hInf : -2 * pInf ≤ oyInf)
    (hEven : (∃ k : Int, oy0 = 2 * k) → (∃ k : Int, oyInf = 2 * k) → b = 0)
    (hA : A = A0 + AInf) (hA0 : A0 ≤ 1) (hAInf : AInf ≤ 1) :
    False := by
  obtain ⟨_, _, hZEq, _, hAEq⟩ :=
    sixFiberSaturation M V U Z b A S hU hS hRH hBoundary hZeros hDegree
  obtain ⟨hO0, hOInf⟩ := boundarySaturation p0 pInf oy0 oyInf h0 hInf (by omega)
  have hB : b = 0 :=
    hEven ⟨-p0, by omega⟩ ⟨-pInf, by omega⟩
  omega

#print axioms sixFiberSaturation
#print axioms boundarySaturation
#print axioms exactOrderOfX
#print axioms atMostOnePole
#print axioms sixFiberImpossible

end Erdos887
