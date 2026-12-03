# Non-Monotonicity and a Sharp Quarter-Pinching Dichotomy for Volume-Normalized Orbital Counting on Cartan-Hadamard Manifolds (MathOverflow 291593)

This repository provides a complete, self-contained Lean 4 negative resolution and geometric classification of [MathOverflow question 291593](https://mathoverflow.net/questions/291593) (posed by `user50806` on January 28, 2018), together with the companion 9-page AMS paper in [`paper/mathoverflow_291593.pdf`](paper/mathoverflow_291593.pdf) ([LaTeX source](paper/mathoverflow_291593.tex)).

## Mathematical summary

For a smooth Cartan-Hadamard $n$-manifold $(M, g)$ with Riemannian distance $d$ and open-ball volume $V(x, \rho) = \mu(B(x, \rho))$, and a discrete subgroup $\Gamma \le \mathrm{Isom}(M)$ with orbital counting function $N_\Gamma(x, \rho) = \#\{\gamma \in \Gamma : d(x, \gamma x) \le \rho\}$, MathOverflow question 291593 asked whether the volume-normalized orbital ratio $F_{\Gamma, x}(\rho) = N_\Gamma(x, \rho) / V(x, \rho)$ is always asymptotically decreasing as $\rho \to \infty$, or at least eventually quasi-decreasing ($F_{\Gamma, x}(\rho_2) \le C\, F_{\Gamma, x}(\rho_1)$ for all $\rho_2 \ge \rho_1 \ge \rho_0$ with $\rho_1 > 0$), especially when $\Gamma$ is finitely generated.

Formalizing Cartan-Hadamard manifolds, Levi-Civita curvature pinching, multi-warped products, and real hyperbolic space $\mathbb{H}^n$ from first principles against Mathlib, we resolve this question negatively in every dimension $n \ge 2$ and establish the sharp positive and negative regimes:

1. **Ball-homogeneous, cocompact, and Euclidean positive theorems** (`Mathoverflow291593.cocompact_orbitalVolume_quasiDecreasing`, `Mathoverflow291593.euclidean_isCartanHadamardManifold`, `Mathoverflow291593.euclidean_orbitalVolume_quasiDecreasing`): Every cocompact discrete isometry group on a proper ball-homogeneous space with local additive doubling has eventually quasi-decreasing ratio, and every discrete subgroup $\Gamma \le \mathrm{Isom}(\mathbb{R}^n)$ ($n \ge 1$) satisfies $F_{\Gamma, x}(\rho_2) \le 5^n\, F_{\Gamma, x}(\rho_1)$ for all $0 < \rho_1 \le \rho_2$ (with $\rho_0 = 0$ and group-independent constant $5^n$).
2. **Sharp $1/4$-pinching dichotomy and finitely generated cyclic counterexamples** (`Mathoverflow291593.orbitalVolume_quasiDecreasing_of_quarterPinched`, `Mathoverflow291593.superQuarterPinched_fg_counterexample`, `Mathoverflow291593.cyclic_pinchedHadamard_counterexample`, `Mathoverflow291593.mathoverflow_291593`): On smooth multi-warped Cartan-Hadamard manifolds $\mathbb{R} \times \mathbb{R}^{n - 1}$ with metric $du^2 + \sum_{i = 1}^{n - 1} e^{-2 w_i(u)}\, dv_i^2$ ($n \ge 2$), the discrete horospherical lattice $\Gamma \cong \mathbb{Z}^{n - 1}$ has eventually quasi-decreasing ratio whenever $w_i = \psi$ satisfies $0 < b \le \psi' \le a \le 2 b$, whereas for every $n \ge 2$ and every $\kappa > 4$ there exists a $[-\kappa, -1]$-pinched Cartan-Hadamard $n$-manifold with discrete $\Gamma \cong \mathbb{Z}^{n - 1}$ satisfying $\liminf_{\rho \to \infty} F_{\Gamma, x}(\rho) = 0 < \limsup_{\rho \to \infty} F_{\Gamma, x}(\rho) < \infty$ at every $x \in M$. Decoupling $w_1$ from hyperbolic factors $w_2, \dots, w_{n - 1}$ yields strictly pinched negatively curved counterexamples with infinite cyclic $\Gamma \cong \mathbb{Z}$ in every dimension $n \ge 2$, refuting MathOverflow question 291593.
3. **Constant sectional curvature $K \equiv -1$ (real hyperbolic space $\mathbb{H}^n$, $n \ge 2$)** (`Mathoverflow291593.hyperbolic_isCartanHadamardManifold`, `Mathoverflow291593.hyperbolic_dist_eq`, `Mathoverflow291593.hyperbolic_ballVolume_bounds`, `Mathoverflow291593.hyperbolic_pureExponential_quasiDecreasing`, `Mathoverflow291593.hyperbolic_parabolic_quasiDecreasing`, `Mathoverflow291593.hyperbolic_schottky_counterexample`): While pure-exponential and rank-$r$ parabolic subgroups $\Gamma_r \cong \mathbb{Z}^r$ are eventually quasi-decreasing, for every $n \ge 2$ and every $\delta \in (0, (n - 1)/2]$ there exists a countably infinitely generated discrete free Schottky group $\Gamma \le \mathrm{Isom}(\mathbb{H}^n)$ of exact critical exponent $\delta(\Gamma) = \delta$ whose normalized ratio exhibits arbitrarily large multiplicative jumps across a bounded step $\Delta(x) > 0$ at every $x \in \mathbb{H}^n$.

## Repository layout

- `Mathoverflow291593.lean` (8,480 lines): Complete, self-contained formalization (namespace `Mathoverflow291593`, 261 named declarations plus 15 typeclass instances) with zero `sorry`, zero `decide` or `native_decide`, zero heartbeat overrides, and strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean` (954 lines), `Solution.lean` (3 lines), `comparator.json`: Challenge/solution interface verifying all thirteen exported theorems via [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/mathoverflow_291593.tex`, `paper/mathoverflow_291593.pdf`: Self-contained 9-page AMS mathematical paper aligned declaration-by-declaration with `Mathoverflow291593.lean`.
- `formalization.yaml`: Palomar `v0.4` formalization manifest.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Lean `v4.35.0-rc2` and Mathlib build configuration.

## Building and verifying

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and license

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License 2.0](LICENSE).
