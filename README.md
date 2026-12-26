# PC-5215: Sustained Activity of Infinite-Volume Activated Random Walk at Criticality (Lean 4)

Complete Lean 4.35.0 machine-verified resolution of OpenPhysics Commons problem **PC-5215** (*Sustained activity of infinite-volume activated random walk on hypercubic lattices exactly at the critical density*).

## Main Theorem (`critical_nonfixation`)

For every dimension $d \ge 1$, every sleep rate $0 < \lambda < \infty$, every critical density $\rho_c \in (0, 1)$ satisfying the two-sided universal phase-transition specification `PC005215.IsCriticalDensity`, and every translation-invariant ergodic all-active initial law $\nu$ with finite mean $\rho(\nu) = \rho_c$:
```lean
theorem critical_nonfixation {d : ℕ} (hd : 0 < d) (sleepRate : NNReal)
    (hSleep : 0 < sleepRate) (ρc : ℝ) (hCritical : IsCriticalDensity hd sleepRate ρc)
    (ν : ProbabilityMeasure (InitialConfig d)) (hLaw : IsErgodicInitialLaw ν)
    (hDensity : density ν = ρc) :
    activityProbability hd sleepRate ν = 1
```

## Verification Results

- **Standalone Lean 4.35.0 file**: `submission/Solution.lean` (7,563 lines, 302,879 bytes), zero `sorry`, zero custom axioms.
- **Axioms**: `#print axioms critical_nonfixation` reports exclusively `[propext, Classical.choice, Quot.sound]`.
- **Comparator**: Passed `lake comparator` against the problem's `Challenge.lean` specification (`Lean default kernel accepts the solution / Your solution is okay!`).

## Repository Contents

- `submission/Solution.lean`: Standalone Lean 4.35.0 proof file for the automated checker.
- `paper.pdf` and `paper/main.pdf` (`paper/main.tex`): Mathematical exposition of the proof and formalization architecture.
- `AI_TRAJECTORY.md` and `trace/session_trace.jsonl`: Sanitized AI-assisted formalization and verification record.
- `CITATION.cff` and `SHA256SUMS`: Citation metadata and SHA-256 checksums.

## Checksums

```bash
shasum -a 256 -c SHA256SUMS
```
