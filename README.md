# The One-Dimensional Noncommutative Equivariant Iwasawa Main Conjecture

Sharp Determinant Tests and the Obstruction at Order 27

Peiwei Wu and Qian Peng  
Version 1.0.0 · December 28, 2026

[Read the monograph](main.pdf) · [LaTeX source](main.tex) · [Python verification](verify.py) · [Repository](https://github.com/zxcipo753/one-dimensional-noncommutative-equivariant-iwasawa-main-conjecture)

Qian Peng is the corresponding author. Email [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au).

## Reading guide

The paper studies totally real towers with group $P\times\Gamma$, where $P$ is a finite $p$-group for odd $p$ and $\Gamma$ is an independent cyclotomic factor. Theorems A–D in Section 1 give the precise hypotheses and conclusions.

| Sections | Results |
| --- | --- |
| 2–4 | Rational splitting, the integral determinant kernel and sharp counts for subgroup tests. For $H_2$ the two tests are abelianization and restriction to $\langle h\rangle$. |
| 5–8 | The determinant image, arithmetic ratios on finite covers, full stabilizer divisibility and the cyclic refinement for $H_r$. |
| 9 | The arbitrary-rank trace recursion for abelian quotients and the arithmetic application to $A\rtimes(C_p)^r$ with $I_W^{p-1}A=0$. The direct products $H_2^r$ allow full complement inertia with $v_p(Nv-1)=1<r$ for $r\ge2$. |
| 10–11 | Exact central divisors, the intrinsic unit $D_{F/K}$ and the order-27 test $(L(\alpha),Q_2(\alpha))$. All central lifts with the same $(F,\alpha,\gamma)$ have the same verdict. The second obstruction varies affinely on translates of $B_0$. |
| 12 | Independent cyclic base change and field constructions, including a cubic base change split at 13. |
| 13 | Finite checks, their scope and representative counts. |

Rational uniqueness and uniqueness of an integral correction are separate assertions. Section 3.5 gives the exact integral criterion for split actions. It proves injectivity for rank at most two and for the displayed direct products in every rank. A rank-three example with $I_W^2A=0$ has a kernel of order $p$. The arithmetic existence theorem applies in arbitrary rank under the place conditions of Theorem B(iv), without a vanishing hypothesis on $\mu$.

For a general starting field with the full tame decomposition group of order 27 at 13, the paper gives an equivalence. Vanishing of the two arithmetic obstructions in that generality remains open.

## Verify the release

Run these commands from the directory containing this file. The checksum manifest covers the other six files, including the hidden Zenodo metadata.

~~~sh
shasum -a 256 -c SHA256SUMS.txt
OMP_NUM_THREADS=1 python3 -I -B verify.py
~~~

The verifier requires Python 3.9 or later and uses only the standard library. It needs no input files or network access. Keep assertions enabled. A successful run exits with status 0 and ends with `PASS  All finite checks completed.`

The tests use exact finite arithmetic. They check determinant lifts, subgroup ranks, transfers, stabilizers, mixed arrays, cyclic norms, fixed-label reduction and the two moments. They do not compute global $L$-values or certify the general proofs.

## Rebuild the paper

Use pdfLaTeX with the AMS packages, Latin Modern, geometry, microtype, booktabs, enumitem, fancyhdr and hyperref. The bibliography is embedded. To keep all build products separate from the release, run

~~~sh
build_dir=$(mktemp -d)
pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$build_dir" main.tex
pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$build_dir" main.tex
printf '%s\n' "$build_dir/main.pdf"
~~~

The manifest identifies the distributed PDF. A new build can have a different digest because of timestamps and toolchain versions.

## Citation and reuse

Citation metadata are in [CITATION.cff](CITATION.cff) and the preprint record is in [.zenodo.json](.zenodo.json). The article is available under the [Creative Commons Attribution 4.0 International license](https://creativecommons.org/licenses/by/4.0/).
