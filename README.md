# Finite-range additive charges for the hard-square transfer matrix

**Numaro.tech** · 17 December 2026 · [Physics Commons PC-90214](https://openrsi.foundation/openrsi-physics/#commons/p/PC-90214)

[Read the paper](hard-squares.pdf) · [LaTeX source](proof.tex) · [Verification](verification/) · [Local output](check_output.txt) · [Research log](log.md) · [Redacted trajectory](trace/README.md)

## Result

**Minus one is the only nonzero complex activity admitting a nonscalar finite-range additive charge.** We submit a full proof for expert review.

Take any fixed operator on $r$ consecutive sites. Sum its translates and restrict both indices to the independent sets of the cycle, giving $Q_N$. Let $T_N(z)[x,y]=\mathbf{1}_{x\cap y=\varnothing}z^{|y|}$. If $z\ne0,-1$, commutation of $Q_N$ and $T_N(z)$ at even one $N>2(r+2)$ forces

$$
Q_N=cN I\qquad\text{for every }N\ge3\text{ with }N>r.
$$

Here $c$ is independent of $N$. The hypothesis in the question, commutation at every sufficiently large circumference, therefore suffices. The density can be complex, asymmetric and number changing. The conclusion concerns the summed operator. It leaves open questions about nonlocal symmetries.

## How the proof works

1. **On a path** we construct a subspace $W_k$ contained in every nonzero common invariant subspace of three path matrices. A family of maps from $W_{k+1}$ onto $W_k$ prevents its dimension from dropping below two.
2. **At a path endpoint** the three allowed endings $00,10,01$ of Chen's equation force one nonzero vector to be an eigenvector of those three matrices. Its span has dimension one, a contradiction.
3. **On the cycle** the maximal-width terms of a nonscalar charge would give exactly that equation. We derive it using the two ends of the word simultaneously, keeping both orientations and handling short widths in the proof. Only the step that forces the coefficients to vanish needs a large cycle.

The paper is self-contained for the exclusion. No cutoff on the range, list of exceptional polynomials or numerical rank decision enters that proof. Section 7 also gives a direct argument over arbitrary fields with projection interpreted as coordinate restriction.

## What has been verified

The formal proofs check the path part for arbitrary lengths. The cycle-to-path reduction in Sections 4–7 is a written proof. Independent integer checks test its key identities on finite cases. Physics Commons evaluates this problem by review. [Local output](check_output.txt) records the supplementary checks only.

| File | Scope |
| --- | --- |
| [PathLemma.lean](verification/PathLemma.lean) | Invariant-space induction, lower bound and obstruction to the three suffix equations |
| [Pencil.lean](verification/Pencil.lean) | Open transfer, stripping an initial zero, suffix identities and exclusion of (5), including the empty path |
| [Images.lean](verification/Images.lean) | Direct obstruction to equal images for nonempty paths over any field |
| [check_boundary.py](verification/check_boundary.py) | Endpoint table, two retained lowering sites and the two-bit insertions |
| [check_paths.py](verification/check_paths.py) | Path recursion, three suffixes and the incidence-to-transfer identity after cancelling the input weight |
| [check_exception.py](verification/check_exception.py) | Both known charges on the original cycle matrix for $N=6,\ldots,11,15$, with a control at $+1$ |
| [check_telescope.py](verification/check_telescope.py) | [Local verification](verification/exception.md) for all $N\ge11$ at $-1$ |

In the Lean files, `Row z n` stores an array on $n+1$ bits by recursively separating the final bit. The submodule `D` requires zero at illegal words. The maps are defined recursively, using (1) for the path operators. The theorem `empty_path` treats size zero separately. The files are checked with warnings treated as errors and print the axiom dependencies of the principal theorems.

## Reproduce

From the repository root, verify the files before generating any new output.

```sh
shasum -a 256 -c SHA256SUMS
```

For the mathematical checks use Lean 4.33.1 and Mathlib at the revision pinned in [lakefile.toml](verification/lakefile.toml). With `elan` and `lake` installed, a new checkout can obtain the libraries as follows.

```sh
cd verification
lake update
lake exe cache get
lake env bash verify_lean.sh
```

If a compatible Mathlib checkout already exists, run `lake env bash /absolute/path/to/verification/verify_lean.sh` from its root. The script builds all three proofs in a fresh temporary directory. The local run used the pinned libraries already on the Lean search path.

The following commands start at the repository root in a fresh Python 3.12 environment. The two exceptional-activity checks read Zhang and Cui's original data from a pinned revision and verify its SHA-256 digest before use.

```sh
cd verification
python3 -m pip install numpy==2.2.6
python3 -B check_boundary.py
python3 -B check_paths.py
sample="$(mktemp)"
curl -fsSL https://raw.githubusercontent.com/DelicateNorman/pc-open-questions-20261216/a273f64d40f29fd4430cf1324846f724d16511a8/square/minus.json -o "$sample"
python3 -B check_exception.py "$sample"
python3 -IS check_telescope.py "$sample"
rm -f "$sample"
```

To typeset the paper, run `tectonic proof.tex` from the repository root, or run `pdflatex proof.tex` twice. The included PDF was built with Tectonic and renamed `hard-squares.pdf`.

## Prior work and attribution

* Xinglang Zhang and Zhiqing Cui, [proposal #2211](https://github.com/OpenRSI-Foundation/physics-commons/issues/2211) and [pinned materials](https://github.com/DelicateNorman/pc-open-questions-20261216/tree/a273f64d40f29fd4430cf1324846f724d16511a8/square). They introduced the canonical word and incidence reductions, proved the exclusion through range eight and supplied the range-five examples at $-1$.
* Yuteng Chen, [accepted partial solution #2312](https://github.com/OpenRSI-Foundation/physics-commons/issues/2312) and [pinned materials](https://github.com/Yuteng-Chen/openrsi-physics-solutions/tree/5de614367163271bd99b555b11958981e3ada466/PC-90214). Chen gave the path equation, the three path operators and their slicing formulas, eliminated all ranges through 42 and restricted the remaining candidates to algebraic units without positive real conjugates. We use and adapt those arguments with explicit references in the paper. This proof excludes the remaining candidates at every range.

The work used OpenAI Codex (GPT-6). The [trajectory](trace/README.md) includes exploratory computations superseded by the proof. See [licensing and attribution](LICENSE.md).
