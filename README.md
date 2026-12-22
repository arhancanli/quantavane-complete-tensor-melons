# Mirror melons lead in the complete tensor interaction for every odd rank and every edge colouring

**Arhan Canli** (Quantavane). Preprint, December 2026: [`paper/main.pdf`](paper/main.pdf). Proved in Lean 4. Not peer reviewed.

Tensor models describe random geometries, and some of them behave like the Sachdev-Ye-Kitaev model without disorder. In the *complete* interaction R+1 copies of a tensor with R indices meet, and every two of them share exactly one
index: the complete graph K_{R+1} with its edges coloured by the R indices. Which Feynman graphs dominate when each index has a large range N?

**Theorem.** Take any odd R ≥ 3 and any proper edge colouring of K_{R+1} by R colours. A connected vacuum graph with v interaction bubbles has at most

  R + v R (R−1) / 4

closed index loops (faces), with equality exactly for the mirror melons. So with the scaling (4.4) of Ferrari, Rivasseau and Valette the large N expansion, all N equal, is bounded term by term, the scaling is optimal, and the mirror melons
are the leading graphs.

**The idea.** Each pair of fields in a bubble lies on exactly one face. Put the bubbles in an order from a source to a sink. Each face then has a highest and a lowest corner, and there are not enough such corners for more faces. Section 3 of the paper is
this argument on one page.

**What was known.** Ferrari, Rivasseau and Valette ([arXiv 1709.07366](https://arxiv.org/abs/1709.07366)) proved it for R prime and the standard colouring, and left R not prime open. Klebanov, Pallegar and Popov
([arXiv 1905.06264](https://arxiv.org/abs/1905.06264), section 6) sketched a proof for all maximally single-trace colourings. The general statement was expected: it is stated without proof by Klebanov and Tarnopolsky
([arXiv 1611.08915](https://arxiv.org/abs/1611.08915)), and Gubser, Jepsen, Ji and Trundy ([arXiv 1806.04800](https://arxiv.org/abs/1806.04800)) note that a rigorous proof was missing. **New here** is the proof for the colourings that are not maximally
single-trace, among them the standard one for R not prime (first case R = 9). We found no earlier proof. If you know one, please open an issue and it will be credited.

**What it does not say.** It is a statement about each term of perturbation theory, not about the sum of the series. It does not treat separate large N and large D limits, or interactions that are not complete.

## The proof is checked by Lean
The whole theorem, the bound and the case of equality, is proved in Lean 4 with Mathlib, with nothing assumed and only the three standard axioms: `QGMel.main` in `lean/QGMelMain.lean`. The colourings are arbitrary and may differ from bubble to bubble.
The Lean proof is shorter than the one in the paper and does not follow it: it adds up connected sets of bubbles and uses only that a face crosses a cut an even number of times (Section 6 of the paper).
[The workflow "Lean proof"](https://github.com/arhancanli/quantavane-complete-tensor-melons/actions/workflows/lean.yml) builds everything from the sources on a GitHub machine, searches for gaps, prints the axioms and replays the files through Lean's kernel. To do it yourself (needs
[elan](https://github.com/leanprover/elan)): `cd lean && lake exe cache get && lake build && lake env lean Statements.lean`. What Lean cannot check is whether the definitions say what they should: see `VGraph`, `Face`, `Connected` in `lean/QGMelDef.lean` and `Elementary`, `Insertion`,
`MirrorMelon` in `lean/QGMelIns.lean`. Three small graphs are counted directly from the definitions in `lean/QGMelTest.lean`.

## Programs
Two independent sets of programs in C and Python (standard library only) are in `programs/`; `programs/README.txt` has the commands and the expected output. Exhaustive counts agree with the theorem, the number of maximal graphs included, for K_4 with up to
four bubbles, K_6 with up to three, and all six colourings of K_8 with up to two. Random searches for K_8 and K_10 never exceed the bound. The proof does not depend on the programs.

## Use of AI
AI tools were used for assistance in all parts of this work: finding and writing the proof, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.
Nobody outside the project has checked it yet.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
