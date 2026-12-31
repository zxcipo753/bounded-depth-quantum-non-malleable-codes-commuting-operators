# Bounded-Depth Quantum Non-Malleable Codes against Commuting Operators

Qian Peng and Peiwei Wu · Version 1.1.0 · December 31, 2026  
Corresponding author [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript source](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff) · [License](LICENSE)

For every fixed gate arity $b\ge 2$ and $0\le c<1$, Theorem N gives uniform polynomial-time public keyless codes for arbitrary wiring through depth $c\log_b n$. Every gate can use arbitrary commuting-operator resources independent of the input and private coins. Recovery is exact, $k=n-o(n)$, and the full diamond error is $2^{-\Omega(n^\zeta)}$ for some $\zeta=\zeta(c)>0$.

For each attack a single simulator either delivers the message or supplies a fixed state that may include rejection. The comparison permits a reference entangled with the message. The length counts every stored qubit, including classical headers and padding. A general converse at $c=1$ with unrestricted decoder complexity remains open.

## Which error bound applies?

| Setting | Guarantee |
| --- | --- |
| All commuting gates, $0\le c<1$ | Theorem N gives stretched-exponential error at rate tending to one. The family for any fixed design coefficient works for all smaller cone bounds without a prescribed rate gap. |
| All commuting gates, $0<c<1/5$ | The one-slot construction of Theorem J gives exponent power $(1-5c)/2-\delta$ at rate loss at most $\xi n^{-\delta}$ when that power is positive. Theorem K gives another tradeoff. Pure exponential error at fixed gap for general positive fractional logarithmic depth remains open in this model. |
| Fixed arity and fixed depth | Theorem C gives pure exponential error $2^{-\Omega(n)}$ at each fixed positive rate gap. Its single family for all fixed arities and depths uses a vanishing gap and a sublinear exponent. |
| Bounded-traffic mesh of dimension $D$ | For each fixed gap $\xi>0$, Theorem B gives pure exponential error through depth $c_{D,\xi} n^{1/D}$. This covers every fixed polynomial depth $n^\nu$ with $\nu<1/D$. |
| Ordinary gates with a prescribed polynomial gate budget | Theorem F gives a public sampler with pure exponential error at fixed gap, including depths $c\log_b n$ for $c<1/5$. Its extension bounds the number of unrestricted commuting gates. |

A linear error exponent with vanishing rate loss is ruled out already for product Paulis. Section 25 gives a separate single family independent of the arity, depth coefficient and rate gap. It works eventually for each fixed $c<1$ with the weaker simultaneous bound stated there.

## Proof guide

- Sections 1–12 give the packet and mesh constructions, decoder schedules and redundancy bounds. Theorem A has a logarithmic-depth decoder at the smaller coefficient specified in Section 1.
- Sections 13–17 give the depth-$d+1$ converse for exact channel decoders and the geometric thresholds. Theorem D forces error at least $(1-2^{-k})/\lceil n/k\rceil$. Section 16.1 schedules the two-share code, including rejection of malformed words.
- Sections 18–22 cover the gate-budget sampler, overlapping cones, list constructions and the separate computational results under a stated decisional learning-with-errors assumption.
- Sections 23–25 prove Theorem N. Signed interpolation isolates one edge in each term. The first header chooses the scattered groups. The proof treats equality of the first sums by restricting a larger accepted channel and handles a changed sum by reading an adaptive transcript before testing consistency.
- Appendix A proves the directional estimate (H), including the tracial reduction, the six-query calculation and the actual successful marginal. Appendix B proves the two-sided key comparison. Appendices C–D develop the projection list. Appendices E–J specify the two-share circuit and prove its security, including the gauge, four rows, spectral cuts and positive simulator.

The [companion split-state paper, version 3.0.0](https://doi.org/10.5281/zenodo.25834184), gives the communication setting. All split-state arguments used here and the bibliography are in [main.tex](main.tex). No other TeX source or bibliography file is needed.

## Verification

Run the following command from this directory with Python 3.8 or later. The program uses only the standard library and reads the adjacent manuscript.

~~~sh
python3 -I -B -W error verify.py
~~~

The expected final line begins with `PASS 33/33 groups`. The 24 original groups include manuscript consistency checks. Nine additional groups cover signed interpolation, field maps, graph selection, seed filters, Bell tests and erasure, adaptive reads, tag syndromes, record-dependent Pauli averages and parameter inequalities. These finite examples do not establish the asymptotic or operator-algebra results. The script does not compile the manuscript.

## Citation and reuse

[CITATION.cff](CITATION.cff) gives the software record and preferred paper citation. The manuscript and source are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification program is under the [MIT license](LICENSE).
