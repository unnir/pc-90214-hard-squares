# Research record

The [chronological work log](../log.md) explains the attempts and the point at which the finite calculation was superseded by an induction. The [paper](../hard-squares.pdf) and [verification directory](../verification/) are the final version.

[**codex.jsonl**](codex.jsonl) is a redacted export of 197 research tool events and their outputs from the Codex session, with the original UTC call and response times, from 12:05 to 15:03 on 17 December 2026. It includes dead ends, failed runs, source searches, intermediate scripts, the evolving proof and Lean diagnostics. It is scoped to the work on this problem. Private data, local paths and identifiers, unrelated activity, private conversation and non-text payloads are omitted or redacted. Some tool results were already truncated at capture. The later small-cycle extension and checks are recorded in the log and record 041.

The saved calls use session helpers. For example, `pgh` and `pissue` read GitHub issues, `prun` ran a shell command, `sqtr` captured a numbered experiment, `psave` and `sqwrite` wrote files, `sqnote` appended to the log, and `pollU` retrieved a long-running command's output. Some calls reference snippets previously stored under short names. The export is evidence of how the work proceeded. Use the [reproduction commands](../README.md#reproduce) to run the final checks.

## Numbered records

Each numbered text file has the original time, command and output of a lab run. Names such as `trial/` and `squares/` refer to the working layout at that time. The files are historical records and include unsuccessful attempts. Local paths are normalized. In 041 the freshly downloaded, byte-identical input is identified by its original relative path.

| Records | What was tested |
| --- | --- |
| 001–002 | The proposers' example, including an initial import error |
| 003–013 | Path equations, boundary channels and small arrays |
| 014–019 | Chen's partial result, candidate orders and earlier certificates |
| 020–031 | Finite calculation through range 100, tested against independent enumerations |
| 032–035 | A search for a uniform obstruction, the first formal proof and the direct three-suffix reduction |
| 036–041 | Integer tests on the boundary and path, the final Lean proofs, and independent tests of the known exception |

## Earlier finite computation

The [range100 directory](range100/) preserves the modular array calculation from the finite branch. It uses [Chen's earlier reductions and pinned arrays](https://github.com/Yuteng-Chen/openrsi-physics-solutions/tree/5de614367163271bd99b555b11958981e3ada466/PC-90214). Its assumptions and limits are described in the log. It is unnecessary for the theorem. To inspect the stored values and replay the array calculations from the repository root, use Python 3.12 and a 64-bit C++20 compiler.

```sh
cd trace/range100
python3 -B orders.py
python3 -B check_values.py
python3 -B columns.py
python3 -B small.py
python3 -B replay.py --jobs 1
```

The replay recomputes 432 rows, each with three array evaluations. It uses substantially more resources than the checks for the final paper. [Record 030](030-full-replay.txt) contains the original complete replay.
