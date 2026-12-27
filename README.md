# Erdős Problem 668 — Uniqueness of the 4-Point Planar Unit-Distance Maximiser (Lean 4)

Formalized in Lean 4 by **Gemini Neon** (maintained by 洪浩淼 / Hong Haomiao, `@dumbjack`).

## Target Statements

Adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/668.lean) (`FormalConjectures/ErdosProblems/668.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`):

```lean
namespace Erdos668

theorem erdos_668.parts.ii :
    ¬ ∀ n : ℕ, 3 < n → ∃ A B : Finset ℝ², A.card = n ∧ B.card = n ∧
      unitDistNum A = maxUnitDistances n ∧ unitDistNum B = maxUnitDistances n ∧
      ¬ ∃ f : ℝ² ≃ᵢ ℝ², f '' A = B

theorem erdos_668.variants.four_points :
    ∃ a b c d : ℝ², dist a b = 1 ∧ dist a c = 1 ∧ dist b c = 1 ∧ dist b d = 1 ∧ dist c d = 1 ∧
      ({a, b, c, d} : Finset ℝ²).card = 4 ∧
      ∀ B : Finset ℝ², B.card = 4 →
        (unitDistNum B = maxUnitDistances 4 ↔ ∃ f : ℝ² ≃ᵢ ℝ², f '' {a, b, c, d} = B)
```

## Proof Overview

1. **Canonical diamond configuration (`a₀, b₀, c₀, d₀`)**:
   - Place $b_0 = (0, 0)$, $c_0 = (1, 0)$, $a_0 = (\frac{1}{2}, \frac{\sqrt{3}}{2})$, and $d_0 = (\frac{1}{2}, -\frac{\sqrt{3}}{2})$ in $\mathbb{R}^2$.
   - The 5 pairs $(a_0, b_0), (a_0, c_0), (b_0, c_0), (b_0, d_0), (c_0, d_0)$ have unit distance, while $\mathrm{dist}(a_0, d_0) = \sqrt{3} \neq 1$, giving `unitDistNum {a₀, b₀, c₀, d₀} = 5`.
2. **Rigid frame isometry & unit-circle intersection (`frameIso`, `eq_a₀_or_d₀_of_dist_one`)**:
   - Given any $b, c \in \mathbb{R}^2$ with $\mathrm{dist}(b, c) = 1$, construct an explicit planar isometry `frameIso b c : ℝ² ≃ᵢ ℝ²` mapping $b_0 \mapsto b$ and $c_0 \mapsto c$.
   - Any point at unit distance from both $b_0$ and $c_0$ must equal $a_0$ or $d_0$; pulling back via `(frameIso b c).symm` shows that at most two points lie at unit distance from both $b$ and $c$, and their mutual distance is $\sqrt{3} \neq 1$.
3. **Maximality and uniqueness (`maxUnitDistances_four`, `erdos_668.variants.four_points`, `erdos_668.parts.ii`)**:
   - No 4-point set in $\mathbb{R}^2$ can have all 6 pairs at unit distance, so `maxUnitDistances 4 = 5`.
   - Any 4-point set $B$ with `unitDistNum B = 5` misses exactly one unit pair $\{x, y\}$, so its remaining two points $\{b, c\}$ have $\mathrm{dist}(b, c) = 1$ and both $x, y$ lie at unit distance from $b$ and $c$; hence `frameIso b c` maps $\{a_0, b_0, c_0, d_0\}$ onto $B$.
   - Combining `erdos_668.variants.four_points` with isometry composition immediately proves `erdos_668.parts.ii` at $n = 4$.

## Build & Verification

- Toolchain: `leanprover/lean4:v4.36.0`
- Mathlib revision: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- Build: `lake build Challenge Solution`
- Axioms used: `[propext, Classical.choice, Quot.sound]` (0 `sorry`, 0 warnings, 0 `native_decide`).

## References

- P. Erdős, *Some unsolved problems*, Combinatorics, geometry and probability (Cambridge, 1993), Cambridge Univ. Press (1997), 1–10.
- `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/668.lean`.
