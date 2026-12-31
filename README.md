# Bounded-Depth Quantum Non-Malleable Codes against Commuting Operators

Qian Peng and Peiwei Wu · December 31, 2026

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Verification program](verify.py) · [Repository](https://github.com/zxcipo753/bounded-depth-quantum-non-malleable-codes-commuting-operators)

A circuit can exchange two separately protected packets in a single layer. The paper asks how much quantum information can be protected when the circuit acts on the entire stored word but has limited time to move information.

## Results

The encoder stores a prescribed quantum message, using private coins and no shared key. Recovery is exact. For each allowed channel, a single mixture of the identity and a fixed replacement approximates the decoded channel in full diamond norm. The observer sees the decoded register, including the failure flag, and an arbitrary reference. All storage, including padding, counts toward $n$.

| Theorem | Circuit model | Guarantee |
| --- | --- | --- |
| A | Arbitrary wiring, fixed qubit arity $g$, depth at most $\log_2 n/(2^{28}\log_2(100g))$ | Rate $1-O(n^{-1/512})$ and error $2^{-\Omega(n^{97/128})}$ |
| B | Bounded traffic on a fixed $D$-dimensional mesh | For each gap $\xi>0$, rate at least $1-\xi$ and exponential error through depth $c_{D,\xi}n^{1/D}$. Every subdiameter depth bound has capacity one. |
| C | Arbitrary wiring, constant arity and depth | One family has redundancy $\Theta(n/(\log n)^{1/32})$ and error $2^{-\Omega(n/(\log n)^{31/8})}$. At each fixed positive gap a separate family gives exponential error. |

The constant in B is chosen after the gap. In C the same growing-parameter family works eventually for each fixed arity and depth. The bounds are asymptotic. The construction constants are large.

Gate locations can share arbitrary input-independent commuting advice. Quantum wires, classical controls and active memory use counted ports. The model excludes free global fan-out, uncharged classical feedforward and postselection.

The matching depth-order zero-capacity results apply to families with detecting decoders of the corresponding depth, or with a sufficiently fast one-bit readout. A separate bound applies to every encoder and depends on its spectrum. Capacity at the full logarithmic and diameter orders for unrestricted decoders with growing encoder randomness remains open.

## Dependencies of the proofs

Sections 2–8 give the packet construction, the affine label checks, the comparison on measured records and the redundancy bound. Sections 9–10 adapt the many-share argument to a mesh. Sections 11–12 give the decoder circuits and structural converses.

The six-query estimate, whole-channel tracial reduction and linear communication margin are from Peng and Wu, [Exact Capacities and Pure-Exponential Error for Quantum Split-State Non-Malleable Codes against Commuting Operators](https://doi.org/10.5281/zenodo.25824397). The paper uses the [source of release 3.0.0](https://github.com/zxcipo753/commuting-operator-full-quantum-split-state-nmc-and-capacity/blob/50899229c920455e695f2285fa8e2c541748a838/main.tex), especially Proposition 7, Lemma 8, Theorem 15, Lemma 19 and Section 25. The ordered rank inequality is from [the classical companion](https://doi.org/10.5281/zenodo.25824770), Part II, equation (B1).

## Reproduction

Check the distributed files before recompiling. A fresh PDF build can change the file checksum.

~~~sh
shasum -a 256 -c SHA256SUMS.txt
python3 -I -B -W error verify.py
tectonic -X compile main.tex
~~~

The seven mathematical test groups use only the Python standard library (Python 3.8 or later). They check exponent arithmetic, small examples of copied labels and linear sharing, field and Pauli identities, a finite color action, mesh arithmetic and rank inequalities. When the TeX file is present, an eighth group checks cross-references, citations and selected parameters. No network access is needed for the tests.

The proofs of asymptotic security, the operator inequalities for arbitrary advice, the general affine expansion estimate and the depth of the complete circuits are analytic. The program does not construct large codes or certify diamond norms.

## Licenses

The manuscript and its LaTeX source are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification program is distributed under the [MIT License](LICENSE).
