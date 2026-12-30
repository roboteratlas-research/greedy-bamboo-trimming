# Recurring peaks and sharp small-garden bounds for greedy bamboo trimming

RoboterAtlas Research · 30 December 2026 · Preprint, not peer reviewed

[Paper](main.pdf) · [LaTeX source](main.tex) · [Interactive demo in German](demo/index.html)

Start at zero. At each step all bamboos grow, then Greedy cuts a tallest bamboo to zero. Measure the peak **before** cutting. With the nine fixed rates below, the peak exceeds twice the total growth exactly at steps **961 + 739k** for integers k ≥ 0. Each peak is 6308 against a threshold of 6306. Every cut is unique.

For even one strict exceedance, eight bamboos are necessary and sufficient. With eight, the sharp peak divided by total growth is 1710/839. The certificates cover all choices at ties.

## Check the recurrence in five lines of Python 3

```python
r = (1577,526,421,345,117,56,50,39,22); x = [0]*9; states = {}; hits = []
for t in range(1,1056):
    x = [a+b for a,b in zip(x,r)]; m = max(x); assert x.count(m) == 1
    hits += [(t,m)] if m > 2*sum(r) else []; x[x.index(m)] = 0; states[t] = tuple(x)
assert states[316] == states[1055] and hits == [(961,6308)]
```

Run with assertions enabled. Success is silent. The identical post-cut states and unique choices force the 739-step block to repeat forever.

## Verify the paper

From the repository root, run the following commands. The Python checks use only the standard library. On Linux you can substitute `sha256sum -c SHA256SUMS` for the first check.

```sh
cd anc
shasum -a 256 -c SHA256SUMS
python3 -IB verify.py
python3 -IB reconstruct.py
python3 -IB verify_bounds.py
bash check.sh
```

The final command requires Lean 4.29.0. The recurrence uses kernel computation. Both tree scans use `native_decide` and trust Lean's native evaluation pipeline. See [verification notes](anc/README.md) for proof coverage and optional C++17 regeneration. To rebuild the PDF, run `pdflatex main.tex` twice from the repository root. Open the demo locally in a browser.

## AI disclosure

The RoboterAtlas Research team initiated the project, set the research direction and requested critical testing. OpenAI Codex selected the problem and developed the examples, proofs, search and verification code, formalizations and manuscript. No independent human review is claimed.

Text and figures: CC BY 4.0. Code and certificate data: MIT. See [LICENSE](LICENSE).
