Programs for "Mirror melons lead in the complete tensor interaction for every odd rank and every edge colouring" (Arhan Canli, Quantavane)
https://github.com/arhancanli/quantavane-complete-tensor-melons

Python 3 standard library only, and a C compiler. Run everything in this folder, in this order. Each step takes a few seconds;
"faces ... K6 x 3" (34 million pairings) and the longer random searches may take up to a minute.
"Bound" is R + v R (R-1)/4. Exhaustive runs are exact. Random searches are numerical evidence only.

FIRST SET
1. python3 make_fact.py
   Writes facts.txt: the colourings of K_4 and K_6, all six colourings of K_8, and five of K_10 (standard, perfect, three random).
   Last line: K10_rand2      n=10 colour-preserving automorphisms=1  two-colour cycles=46 (single for every pair: 36)

2. cc -O2 -o faces faces.c -lm
   ./faces facts.txt K4 x 4            all pairings of 4 bubbles. Also run for K4 (1..4 bubbles), K6 (1..3) and the six K_8 colourings (1, 2)
   exhaustive K4           v=4 matchings=2027025 bound=9.0 maxF=9 (count 1536, mirror melons predicted by the two-point equation 1536) next F=8 OK
   ./faces facts.txt K6 x 3
   exhaustive K6           v=3 matchings=34459425 bound=20.0 maxF=18 (count 1100, mirror melons predicted by the two-point equation 0) next F=17 OK
   ./faces facts.txt K8_0 x 2
   exhaustive K8_0         v=2 matchings=2027025 bound=28.0 maxF=28 (count 8, mirror melons predicted by the two-point equation 8) next F=25 OK
   ./faces facts.txt K10_standard a 4 250000     random search; the best graph is added to best.txt
   annealed   K10_standard v=4 bound=81.0 best F found=81 OK

3. python3 check_proof.py 1            the argument is the seed
   Tests every step of the proof on about 5,900 connected graphs and recounts the graphs in best.txt with another method.
   Last line: ALL CHECKS PASSED

SECOND SET, written independently from the definitions
4. cc -O2 -o second_enum second_enum.c -lm
   ./second_enum x 4 2 ; ./second_enum x 6 2 ; ./second_enum x 4 4       writes the maximal graphs to max_K*.txt
   exhaustive K4 v=4 matchings=2027025 bound=9.00 maxF=9 count=1536; hist top: 9:1536 8:97920 7:516096 6:502656
   ./second_enum s 60000               random search for three colourings of K_10, also mixed; it stops with VIOLATION if the bound is exceeded
   search mixed std/switched     v=2 start=melon evals=60000 runs=151 bound=45.00 max=43 hits of bound=0 (all elementary: yes) best other=43

5. python3 second_check.py
   Generates all mirror melons by insertion and compares them with the maximal graphs of step 4; tests the lemma on two extrema face by
   face for arbitrary orders (5,385 graphs, 79,124 faces) and the general bound block by block.
   Last line: ALL CHECKS PASSED

The programs check finitely many graphs. The statement for all ranks, colourings and graphs is proved in the paper.
