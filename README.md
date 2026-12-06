# Erdős Problem #1198 (`JSP-001003`) — 2-Coloring Disproof for Infinite Monochromatic Sums of Products

Standalone, clean-room Lean 4 (`v4.31.0`) formalization resolving **Erdős Problem #1198** (cataloged as `JSP-001003` in `TheJustinSunPrize/awards`):

> **Theorem (`SumsOfProducts.erdos_1198`).**
> There exists an explicit, computable 2-coloring $c : \mathbb{N} \to \mathrm{Fin}\;2$ such that **no** strictly increasing sequence of positive integers $0 < a_0 < a_1 < a_2 < \dots$ has all non-trivial sums of products
> $$\sum_{j=1}^{k} \prod_{i \in S_j} a_i \qquad (k \ge 1,\; S_j \neq \emptyset \text{ pairwise disjoint},\; \neg(k = 1 \land |S_1| = 1))$$
> monochromatic.

In fact, we prove the strictly stronger result `SumsOfProducts.no_monochromatic_FS_FP`: under the same explicit computable 2-coloring `SumsOfProducts.coloring`, no strictly increasing sequence of positive integers even has all its finite sums of $\ge 2$ terms and all its finite products of $\ge 2$ terms monochromatic.

## Construction & Proof Architecture

The explicit coloring `SumsOfProducts.coloring : ℕ → Fin 2` partitions $\mathbb{N}$ into two regimes relative to the nearest power of $2$, $2^{E(n)}$, with unsigned distance $d(n) = |n - 2^{E(n)}|$:

1. **Middle zone** ($32\,d(n) \ge 2^{E(n)}$, i.e., $n$ bounded away from powers of $2$): colored by $\lfloor \log_2 n \rfloor \bmod 2$.
2. **Near-power-of-2 zone** ($32\,d(n) < 2^{E(n)}$): colored $0$ if $d(n) = 0$ or $n$ is odd ($v_2(n) = 0$); otherwise colored $1$ if $v_2(n) < E(n) - \lfloor \log_2 d(n) \rfloor$ and $0$ otherwise.

Given any strictly increasing $a : \mathbb{N} \to \mathbb{N}$ with $a_0 > 0$:
- By Bolzano–Weierstrass on the binary mantissas $a_r / 2^{\lfloor \log_2 a_r \rfloor} \in [1, 2]$, extract a subsequence with limit $\alpha \in [1, 2]$ and constant exponent parity $p \in \{0, 1\}$.
- **Case 1 ($\alpha \in (1, 2)$):** Elementary linear bounds (`exists_mul_in_even_and_odd_zone`) yield integers $m_0, m_1 \ge 2$ whose $m_0$-fold and $m_1$-fold products land in the even and odd middle zones, producing both colors.
- **Case 2 ($\alpha \in \{1, 2\}$):** Every term satisfies $b_r / 2^{E(b_r)} \to 1$. Comparing finite products (which freeze the proximity gap $E - \lfloor \log_2 d \rfloor$ while driving $v_2$ up) against finite sums (which keep $v_2$ bounded while driving the proximity gap to $\infty$) forces both colors across all subcases (exact powers of $2$, $v_2 \to \infty$, constant $v_2 = 0$, and constant $v_2 \ge 1$).

| File | Contents |
| :--- | :--- |
| `SumsOfProducts/Coloring.lean` | Computable definitions `nearestExp`, `distPow2`, `coloring`, and exact zone characterization lemmas (`coloring_pow_two`, `coloring_near_odd`, `coloring_near_zero_of_le`, `coloring_near_one_of_lt`, `coloring_middle_of_rpow`). |
| `SumsOfProducts/Main.lean` | `exists_mul_in_even_and_odd_zone`, `prod_one_add_bound`, 2-adic valuation helpers, `sum_color_one`, `prod_gap_bound`, `no_monochromatic_FS_FP`, and `erdos_1198`. |
| `SumsOfProducts.lean` | Root library module importing all submodules. |
| `AxiomAudit.lean` | Independent `#print axioms` audit script for all main theorems. |

## Verification

Build and audit with Lean `v4.31.0` and official `mathlib` `v4.31.0`:

```bash
lake build
lake env lean AxiomAudit.lean
```

Expected `#print axioms` output:

```text
'SumsOfProducts.no_monochromatic_FS_FP' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumsOfProducts.erdos_1198' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## References

- **[Er80]** P. Erdős, *A survey of problems in combinatorial number theory*, Ann. Discrete Math. (1980), 89–115.
- **[Hi74]** N. Hindman, *Finite sums from sequences within cells of a partition of $\mathbb{N}$*, J. Combin. Theory Ser. A **17** (1974), 1–11.
- **[Hi80]** N. Hindman, *Partitions and sums and products — two counterexamples*, J. Combin. Theory Ser. A **29** (1980), 113–120.
- **[Sm95]** G. L. Smith, *Partitions and ($m$ and $n$) sums of products*, J. Combin. Theory Ser. A **72** (1995), 77–94.
- **Erdős Problem #1198**: https://www.erdosproblems.com/1198
- **Justin Sun Prize Catalog**: `JSP-001003` (`TheJustinSunPrize/awards`, `problems/catalog-1001-1022.md`).

## Author & AI Assistance Disclosure

- **Author:** Lluis Eriksson (`@lluiseriksson`), Independent Researcher, Östersund, Sweden (`editor@airr.science`).
- **AI Assistance Disclosure:** This Lean 4 formalization was authored with assistance from **Google Antigravity** (AI coding and theorem-proving assistant). All proof steps were independently machine-checked by the Lean `v4.31.0` kernel against official `mathlib` `v4.31.0` with zero `sorry`, zero warnings, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
- **License:** MIT (code); CC-BY-4.0 (documentation).
