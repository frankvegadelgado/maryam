# UGC + MIM Hardness ⇒ P = NP

Lean 4 formalization and manuscript (`doc/paper.tex`) on the maximum induced matching problem (MIM) for `d`-regular graphs. In a graph where every edge is written once as `(u, v)`, the triangle graph replaces every edge by a triangle on `u`, `v` and a new vertex `w_e`, with weights `1/deg(v)` on `u - w_e`, `1/deg(u)` on `w_e - v` and `M` on `u - v`. For a `D`-regular graph the minimum weight of an edge dominating set is `(n - ρ)/D`, with `ρ` the largest size of a 2-packing. The line graph of a `d`-regular graph `G` is `D`-regular with `D = 2d - 2` and its 2-packings are the induced matchings of `G`, so the minimum weight for the line graph is `(|E| - mim(G))/D` and a maximal induced matching gives an edge dominating set of weight at most `D(D+1)/(D²+1)` times the minimum. For every `c > 0` and all large `d` this ratio is at most `2` and at most `c·D/log²D` (Main theorem `thm:main`, formalized as `Maryam.main_theorem`). A maximal induced matching `J` and an edge dominating set of weight at most `(|E| - |J|)/D` are computed in polynomial time, so every guarantee `ρ` is attained by a polynomial-time `ρ`-approximation (`guarantee_approx`). Part 3 of the main theorem states that `P = NP` follows from the Unique Games Conjecture together with the hardness of MIM (`MIMHardness`: if UGC holds, there are `c₀ > 0` and `d₁` such that for every `d ≥ d₁` a polynomial-time approximation within a factor `r` with `1 ≤ r ≤ c₀·d/log²d` of the minimum edge dominating set of the triangle graph of the line graph of `d`-regular graphs implies `P = NP`).

## Repository layout

| Path | Content |
| --- | --- |
| `doc/paper.tex`, `doc/biblio.bib` | The manuscript and its bibliography. |
| `doc/formalization.md` | What Lean proves. |
| `formalization.yaml` | Machine-readable inventory. |
| `Maryam/Semantics.lean` | Edges, degree, the triangle graph, edge dominating sets. |
| `Maryam/Reduction.lean` | Characterization of the edge dominating sets. |
| `Maryam/Cost.lean` | Weights of edge dominating sets: `lower_spec`, `upper_spec`, `pay_eq`. |
| `Maryam/Packing.lean` | Neighborhoods, 2-packings, maximal 2-packings. |
| `Maryam/Regular.lean` | `D`-regular graphs: `regular_main_theorem`, `maximal_ratio_small`. |
| `Maryam/LineGraph.lean` | Touching edges, induced matchings, `mim`, the line graph, `induced_matching_main_theorem`. |
| `Maryam/Main.lean` | The guarantee `EDSGuarantee`, the approximation `Approx` and `guarantee_approx`, the hypothesis `MIMHardness`, and the main theorem `main_theorem`. |
| `Challenge.lean`, `Solution.lean` | Standalone challenge and its solution for the public theorem `Maryam.Public.main_theorem`. |
| `scripts/` | Axiom check and the declaration-graph extraction. |
| `prove2me/` | Generation and upload of the Prove2.me platform tree (`platform_main`). |

## Prove2.me

The theorem `Maryam.main_theorem` is prepared for Prove2.me. The tree `prove2me/platform_main` is generated from the Lean sources by `prove2me/generate.py` (workflow `.github/workflows/thm-main.yml`) and uploaded by `prove2me/upload.py`.

## Compiling the paper

From the `doc` folder: `pdflatex paper`, `bibtex paper`, `pdflatex paper`, `pdflatex paper`.

## License

Apache-2.0 (`LICENSE`).
