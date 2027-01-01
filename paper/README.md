# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic pure-Python exact integer computation and verification script for the companion preprint. | Sections 1, 3, 4, 7 | 14 s |
| `paper/figures/figstyle.py` | Shared style and receipt writer for the figures of this paper. | not named in the text | 1 s |
| `paper/figures/make_discovery_architecture.py` | Figure discovery_architecture: what was found, how, and on what basis. | not named in the text | 1 s |
| `paper/figures/make_hero_graphic.py` | Page-1 banner: four panels, one per family of results. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib.

These files belong to the edition 2026-12-31-v14 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2026-12-31-v13 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `3079ecb6890d39dd8a260fcf7caa337838e28e0df778998aeb1dc1c619fd3574`; of this copy: `003a5520875b4b76d2baac1f2612297d46f821d9dc772866b918067abde53eb9`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
