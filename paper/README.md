# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Check the three-colour table and the ten-cycle by incidence. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Absence systems characterise Type 1 and their nonexistence characterises Type 2 for sufficiently large near-complete bipartite graphs. | Lean proof assuming NP-hardness of three-dimensional matching The combined theorem assumes NP-hardness of three-dimensional matching under polynomial many-one reductions. This external premise enters the hardness assertions. The theorem supplies a common size threshold and states the graph hypotheses separately in each part. | none named |
| Balanced prescribed absences are realisable under the degree, palette and exceptional-column bounds in (1). | Lean proof assuming NP-hardness of three-dimensional matching The combined theorem assumes NP-hardness of three-dimensional matching under polynomial many-one reductions. This external premise enters the hardness assertions. The theorem supplies a common size threshold and states the graph hypotheses separately in each part. | none named |
| Unequal sides force Type 1 outside the one-step exception in (3), with a directed degree criterion and both outcomes under smaller-side saturation. | Lean proof assuming NP-hardness of three-dimensional matching The combined theorem assumes NP-hardness of three-dimensional matching under polynomial many-one reductions. This external premise enters the hardness assertions. The theorem supplies a common size threshold and states the graph hypotheses separately in each part. | none named |
| At gaps at least two, shortfall at least gap minus one suffices and is necessary for square-free complements. At zero gap the matching test is exact. Shortfall at least the side size suffices throughout. | Lean proof assuming NP-hardness of three-dimensional matching The combined theorem assumes NP-hardness of three-dimensional matching under polynomial many-one reductions. This external premise enters the hardness assertions. The theorem supplies a common size threshold and states the graph hypotheses separately in each part. | none named |
| At gap one the half-shortfall bound on each deficiency suffices and no larger constant works uniformly. | Lean proof assuming NP-hardness of three-dimensional matching The combined theorem assumes NP-hardness of three-dimensional matching under polynomial many-one reductions. This external premise enters the hardness assertions. The theorem supplies a common size threshold and states the graph hypotheses separately in each part. | none named |
| At gap one Type 1 recognition is NP-complete even with either stated sparse restriction on the complement. | Lean proof assuming NP-hardness of three-dimensional matching The combined theorem assumes NP-hardness of three-dimensional matching under polynomial many-one reductions. This external premise enters the hardness assertions. The theorem supplies a common size threshold and states the graph hypotheses separately in each part. | none named |
| Fixed gaps other than one give polynomial time. Regular complements of degree at most one hundredth of the side size admit a partition test. Variable regular degree bounded by any fixed positive subunit power still permits NP-completeness. | Lean proof assuming NP-hardness of three-dimensional matching The combined theorem assumes NP-hardness of three-dimensional matching under polynomial many-one reductions. This external premise enters the hardness assertions. The theorem supplies a common size threshold and states the graph hypotheses separately in each part. | none named |
| The counting bound for distinguishing every vertex by incident edge colours is attained, with the stated formula in the separated range. | Lean proof assuming NP-hardness of three-dimensional matching The combined theorem assumes NP-hardness of three-dimensional matching under polynomial many-one reductions. This external premise enters the hardness assertions. The theorem supplies a common size threshold and states the graph hypotheses separately in each part. | none named |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-31-v4 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2026-12-31-v6 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `96856d2c9e03dd749a2fb9b73e8f083b20396063fdb3ec0cf1306f977b781a12`; of this copy: `43a1f475e4e61dd4e578f893ec632ef037275af1f273f4568bba94f2b6e368e5`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
