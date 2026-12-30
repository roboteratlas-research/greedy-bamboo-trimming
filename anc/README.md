# Recurring peaks and sharp small-garden bounds for greedy bamboo trimming

From this directory, run the three checks with standard Python 3. No external packages, network access or optimization software are required.

```sh
python3 -IB verify.py
python3 -IB reconstruct.py
python3 -IB verify_bounds.py
```

1. Theorem 1 and Lemma 1. The last-cut calculation in `verify.py` uses a different representation from the direct height updates on page 1. Check the unique crossing at 961 and matching post-cut states at 316 and 1055. We count the first growth step as 1. With a zero-based first step, the crossing times are 960 + 739k.
2. Appendix. `reconstruct.py` starts with a recorded candidate from a heuristic search. It reconstructs the smaller rates from the winner word. It also checks the full cycles after overriding exactly one cut at 956 or 960. It does not require trusting the search or rerunning it.
3. Theorem 2. `verify_bounds.py` checks both witnesses and expands the complete trees in `Pruefung/baum7.txt` and `Pruefung/baum8.txt` by exact integer arithmetic. Expect 27,104 and 191,250 nodes. A branch handles the zero start and all possible extensions. A leaf handles arbitrary nonnegative entry heights. The tree depths 33 and 41 are not time limits on the claim.

The included trees suffice. Optional regeneration in a fresh directory with a C++17 compiler supporting 128-bit integers can be done by copying `zertifikat.cpp` there and running the following commands.

```sh
clang++ -std=c++17 -O3 zertifikat.cpp -o generate
./generate 7 > tree7.txt
./generate 8 > tree8.txt
```

The optimizer uses floating point for search. A different environment may select different bases. The proofs use the distributed certificates and exact checkers. For the original instances of the files, check `SHA256SUMS` from this directory.

## Optional Lean check

With Lean 4.29.0 and its standard library, run `bash check.sh` in this directory, or set `LEAN` to the absolute executable path. The script creates temporary compiled files. It prints the axiom dependencies. The proof of recurrence uses kernel computation. Both large tree scans use `native_decide` and therefore trust the native evaluator. `Eingriff.lean` covers the override at 956. Lemma 1, the reduction from the large candidate and the 960 override can be checked with the Python programs and the text. They are not claimed as Lean results here.

The manuscript is in `../main.tex`. Compile twice with pdfLaTeX. The AI contribution is stated on page 5. These checks are offered for independent review. They do not establish priority or show an effect in real equipment.
