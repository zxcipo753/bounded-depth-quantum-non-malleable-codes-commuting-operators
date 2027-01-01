# Bounded-Depth Quantum Non-Malleable Codes against Commuting Operators

Qian Peng and Peiwei Wu · Version 1.2.0  
Corresponding author [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)  
First released December 31, 2026 · Revised January 1, 2027 · [Concept DOI](https://doi.org/10.5281/zenodo.25836149)

[Manuscript source](main.tex) · [Verification program](verify.py) · [Citation](CITATION.cff) · [License](LICENSE)

Earlier editions of this paper are archived as [v1.0.0](https://doi.org/10.5281/zenodo.25836150) and [v1.1.0](https://doi.org/10.5281/zenodo.25840111). The [split-state companion, v3.0.0](https://doi.org/10.5281/zenodo.25834184), has a separate record.

## Isometric encoding

**Theorem O** gives a public, keyless encoder that uses zero random coins. For every fixed arity $b\ge 2$ and $0\le c<1$, a deterministic uniform construction gives a single isometry $U_n$ and a detecting decoder $D_n$. Both run in polynomial time. The encoder makes no measurements, discards no environment and returns its temporary registers to zero. All coherent labels and padding count toward the $n$ stored qubits.

For some $\zeta=\zeta(c)>0$, the rate is $1-O(n^{-\zeta})$, recovery is exact and the full diamond error is at most $2^{-\Omega(n^\zeta)}$. Tampering may use arbitrary wiring through depth $\lfloor c\log_b n\rfloor$ and input-independent commuting-operator resources at every gate. For each channel, one mixture of delivery and fixed replacement works for every message and entangled reference. The replacement state may include rejection.

Sections 26–27 give the new construction and proof. Marker locations distinguish layouts. Translated check symbols distinguish short blocks of the header. The proof bounds interference one block at a time, then counts how many additional inputs and outputs the checks can connect. The dephasing used in this comparison is a proof step. The encoder transmits the coherent state.

## Which theorem applies?

| Setting | Guarantee |
| --- | --- |
| Private coins, full commuting model | Theorem N gives rate tending to one and stretched-exponential error throughout $0\le c<1$. Section 25 also gives a single family independent of the arity, coefficient and rate gap with a weaker simultaneous bound. |
| Fast decoding | Theorem A gives an $O(\log n)$-depth detecting decoder, rate loss $O(n^{-1/512})$ and error $2^{-\Omega(n^{97/128})}$ at the smaller depth coefficient in Section 1. Section 11 includes rejection of malformed words. |
| Prescribed polynomial budget of ordinary gates | Theorem F selects a public circuit and uses $h$ private random bits per encoding. It gives $k=n-5h$ and error $O(2^{-h/128})$, hence pure exponential error at fixed gap. Section 18 also bounds the cost of a limited number of unrestricted commuting gates. |
| Exact channel decoder of depth $d$ | Theorem D forces error at least $(1-2^{-k})/\lceil n/k\rceil$ at tampering depth $d+1$ for $k>0$. |
| Fixed arity and depth | Theorem C gives pure exponential error at each fixed positive rate gap. Its separate simultaneous family has vanishing gap. |
| Geometric locality | Theorem B gives pure exponential error on a bounded-traffic $D$-dimensional mesh at fixed gap through depth $c_{D,\xi}n^{1/D}$. Theorems E and H treat parallel work tracks. |

The deterministic isometry does **not** subsume the private-coin ordinary-gate budget theorem or supply Theorem A’s fast decoder. Sections 18–22 also cover overlapping cones, list constructions and the separate computational results under the stated decisional learning-with-errors assumption. Appendices A–J contain the header, projection and two-share arguments. The bibliography is embedded in [main.tex](main.tex).

## Proof dependencies and theorem locations

The section numbers below locate the statements in [main.tex](main.tex). For external results cited by number, use the versioned preprint listed alongside the publication in the bibliography.

| Theorem | Statement | Main inputs |
| --- | --- | --- |
| A, C | §1.2 | Packet comparisons and stopping argument in §§2–8, decoding in §11. |
| B | §1.2 | Q, the mesh header, row comparison and traffic bounds in §§9–11. |
| D | §14.2 | Decoder conventions in §13 and conditional replacement in §14.1. |
| E | §15 | The upper bound uses §14.1. The placement in §16 uses the two-share proof in Appendices B–J, including long projections in C–D. |
| F | §18.1 | Haar moments and approximate designs in §§18.2–18.4. |
| G | §19.2 | P and the conditional generator argument in §19.1. |
| H | §20.3 | Isolated two-sided key in Appendix B.4 and the single-block comparison in §§20.1–20.2. |
| I, J, K, L | §21, §§21.6, 21.7, 21.8, respectively | P and §20.2, with a private list, one slot, several slots and a fixed public list in turn. For L the sampler receives the budget or computes it from the length. |
| M | §22 | The list comparison of §§21.1–21.4 and the computational assumption in §19.1. |
| N | §23 | Isolated key, signed deletion and seed replacement in §23, construction and simulation in §§24–25. |
| O | §26 | The comparisons used for N, with coherent encoding and sequential dephasing in §§26–27. |
| P | Appendix A | Tracial estimates in A.1, Q and directional conditioning in A.3–A.5. |
| Q | Appendix A.2 | The six-query guessing argument, including the ordered estimates (R1)–(R10). |

For O, the isolated key in Appendices B.2–B.4 uses A.1 and Q. The proof works without P’s long communication allowance or the long projections and two-share construction in Appendices C–J.

## Architectural bounds and open questions

Section 28 proves three limits of the argument.

- At $n=b^j$, depth $j$ permits full graph reachability. Exact encoders can mix as many as $2^{n-k}$ orthogonal-range isometries. The general converse at $c=1$ with unrestricted decoder complexity remains open.
- The product of $v$ single-qubit plus projections has operator-norm distance exactly $2^{-v}$ from the span of operators omitting a coordinate. For $g$ disjoint blocks the corresponding distance is $2^{-g}$. The marker budget forces $T_0\le\sqrt n$.
- The full $1$-norm discrepancy of the projected field product from uniform is exactly $2^{1-d}(1-2^{-e})$ for $1\le e\le d$. With a growing number of disjoint word pairs, this construction has $d=o(n)$.

The last two bounds concern intermediate approximations. Pure exponential error $2^{-\Omega(n)}$ at fixed positive rate gap and positive fractional logarithmic depth remains open in the full commuting model.

## Verification

Use Python 3.8 or later from this directory. The program needs only the standard library and the adjacent manuscript source.

~~~sh
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py
~~~

A completed successful run ends with **PASS 46/46 groups**. The verifier checks the manuscript edition and both dates. Group 17 compares all 24 one-qubit Clifford rotations with a half-turn that attains the unrestricted defect. Group 35 checks terminal catalogues selected by a changed header key. Group 36 checks the failure flag on an entangled input, including the reference’s off-diagonal entries.

These finite checks do not certify the asymptotic, diamond-norm or operator-algebra proofs. The program does not compile the manuscript.

## Citation and reuse

[CITATION.cff](CITATION.cff) records the software and preferred paper citation. The manuscript and its source are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification program is under the [MIT license](LICENSE).
