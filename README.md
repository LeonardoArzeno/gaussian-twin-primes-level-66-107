# Level of Distribution 66/107 for Gaussian Primes, Twin Prime Upper Bounds Below 3.23, and Quantitative Chen's Theorem in $\mathbb{Z}[i]$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25559616.svg)](https://doi.org/10.5281/zenodo.25559616)

**Author:** Leonardo Arzeno ([ORCID: 0009-0006-0536-4673](https://orcid.org/0009-0006-0536-4673))  
**Zenodo Preprint (v1.1.0):** [https://doi.org/10.5281/zenodo.25559616](https://doi.org/10.5281/zenodo.25559616) (Concept DOI: [10.5281/zenodo.25557268](https://doi.org/10.5281/zenodo.25557268))

## Main Results

- **Theorem 1.1 (First level of distribution beyond $1/2$ for primes over a number field $K \neq \mathbb{Q}$):**
  For Gaussian primes $\varpi \in \mathbb{Z}[i]$ of norm $\mathrm{N}(\varpi) \le X$ and any nonzero residue $a \in \mathbb{Z}[i]$ with $\mathrm{N}(a) < X^\varepsilon$, equidistribution holds up to moduli of norm $X^{66/107 - \varepsilon} \approx X^{0.61682}$ for **triply well-factorable** weights (using Watt's published Theorem 10 at trivial character $q_0 = 1$, $S = 1$ combined with Blomer–Brumley's $\theta = 7/64$, $\vartheta_{\mathrm{RP}} = 7/32$), and up to $X^{4/7 - \varepsilon}$ for **well-factorable** weights (Corollary 1.2).

- **Theorem 1.3 (First upper bounds below $4$ for Gaussian twin primes $\varpi, \varpi + h$):**
  For every even Gaussian shift $h \in (1+i)\mathbb{Z}[i] \setminus \{0\}$ (in particular the closest twin shifts $h = 1+i$ at Euclidean distance $\sqrt{2}$ and $h = 2$ at distance $2$), with Hardy–Littlewood density $\Pi_{\mathbb{Z}[i]}(X; h) = \frac{16}{\pi}\mathfrak{C}_{\mathbb{Z}[i]}(h)\frac{X}{(\log X)^2}$:
  - Direct well-factorable linear sieve ($\vartheta = \frac47$): $\pi_{2,\mathbb{Z}[i]}(X; h) \le (3.5 + o(1))\,\Pi_{\mathbb{Z}[i]}(X; h)$.
  - Self-contained one-step Buchstab iteration ($z_0 = 0.06$): $\pi_{2,\mathbb{Z}[i]}(X; h) \le (3.4202 + o(1))\,\Pi_{\mathbb{Z}[i]}(X; h)$.
  - Lichtman iterated linear sieve ($\mu_0 = \frac{25}{107}$): $\pi_{2,\mathbb{Z}[i]}(X; h) \le (3.2290 + o(1))\,\Pi_{\mathbb{Z}[i]}(X; h)$.

- **Theorem 1.4 (Quantitative Chen's theorem for Gaussian twin almost-primes $\varpi + h = P_2$):**
  For every even $h \in (1+i)\mathbb{Z}[i] \setminus \{0\}$ (including $h = 1+i$ and $h = 2$),
  $$\pi_{1,2,\mathbb{Z}[i]}(X; h) \ge (1.0510 - o(1))\,\Pi_{\mathbb{Z}[i]}(X; h)$$
  via a self-contained three-term Chen weighted sieve ($\alpha = 0.109$, $\beta = \frac13$), more than tripling the classical Bombieri–Vinogradov benchmark ($0.3448$ at $\alpha = \frac{1}{10}$).

> **Revision note (`v1.1.0`):** Restored the third branch $1 - \frac{3}{2}t$ for $t > \frac{2}{7}$ in Corollary 1.2 ($\bm{\vartheta}_0(t) = \min(\frac{1+t}{2}, \frac{32-34t}{39}, 1 - \frac{3}{2}t)$) and corrected the typographical argument order $w(t_1, t_3, t_2) \to w(t_2, t_1, t_3)$ in (4.11). This updates the Chen lower bound in Theorem 1.4 from `1.1006` to `1.0510` ($T_2$: `3.2756 -> 3.3252`), while all Gaussian twin prime upper bounds in Theorem 1.3 (`3.5`, `3.4202`, `3.2290`) remain completely unchanged (since they evaluate $\bm{\vartheta}_0$ only for $t \le 0.275 < \frac{2}{7}$).

### Spectral-Gap Sensitivity Table

| Spectral gap input | $\vartheta_{\mathrm{RP}} = 2\theta$ | Triply well-factorable level $\bm{\vartheta}$ | Balance point $\mu_0$ | $s = 2$ linear sieve level |
|---|---|---|---|---|
| Kim–Shahidi (2002) | `2/9` | `37/60` (`0.61667`) | `7/30` | `4/7` (`0.57143`) |
| **Blomer–Brumley (2011, unconditional)** | **`7/32`** | **`66/107` (`0.61682`)** | **`25/107`** | **`4/7` (`0.57143`)** |
| Generalized Selberg Conjecture | `0` | `5/8` (`0.62500`) | `1/4` | `4/7` (`0.57143`) |

## Repository Contents

- `paper/gaussian_twin_primes_level_66_107.tex` & `.pdf` — Complete self-contained 16-page manuscript (including full Gaussian dispersion proof, 2D Poisson summation and Huxley large-sieve cancellation, and explicit Wu–Lichtman sieve transfer principle).
- `scripts/verify_gaussian_twin_primes.py` & `_output.txt` — Independent Python/SymPy + empirical verification (exact symbolic ratio `= 1` for Watt Theorem 10 $\leftrightarrow$ Lichtman Theorem 1.5; Watt range hypotheses `(1.4.6)`–`(1.4.7)`; distribution levels and balance points; simplex bounds; ODE sieve integrals including all 23 Wu–Lichtman integrals giving `3.22898 <= 3.2290`; Chen bounds at $\alpha = \frac{1}{10}, 0.109, 0.112$; Gaussian B\'ezout reciprocity; and empirical Gaussian twin prime counts up to $\mathrm{N}(\varpi) \le 500{,}000$ for $h = 1+i$ and $h = 2$).
- `lean/GaussianTwinPrimes.lean` & `_compile.log` — Lean 4 + Mathlib formal certification (zero `sorry`, zero warnings, standard axioms only) of `watt_lichtman_spectral_equivalence`, `factorization_criterion`, `level_of_distribution_thresholds`, `simplex_level_bounds`, and `chen_weight_inequality`.

## Reproduction

```bash
python scripts/verify_gaussian_twin_primes.py
pdflatex -interaction=nonstopmode paper/gaussian_twin_primes_level_66_107.tex
lake env lean lean/GaussianTwinPrimes.lean
```
