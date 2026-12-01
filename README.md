<p align="center"> <img src="doc/RavenX.png" alt="RavenX logo: a black raven carrying a white envelope" width="280"> </p> <h1 align="center">RavenX</h1> <p align="center"> <b>A high-performance utility for fast, secure transfer of large folders between systems over SSH, with built-in integrity verification and automatic resume.</b> </p> <p align="center"><i>Send a raven, get it back intact.</i></p>


# RavenX

**A high-performance utility for fast, secure transfer of large folders between systems over SSH, with built-in integrity verification and automatic resume.**

*Send a raven, get it back intact.*

---

## Introduction

RavenX copies large folders between two machines, for example from a compute server to your workstation (`--pull`) or back again (`--push`). Everything travels over SSH, the same secure connection you already use to log in. It is a single Python file with no required dependencies beyond Python 3.8+, `ssh` and `rsync`, so it runs on almost any Linux system.

## The problem

Moving a large dataset between machines is slower and riskier than it should be:

- **Slow:** a single `rsync` or `scp` works through files one at a time, so a folder with hundreds of thousands of files can take hours.
- **Fragile:** if the connection drops, it is unclear what was copied and what was not.
- **Unverified:** a copy that "finished" is not proof that every file arrived intact. Silent corruption goes unnoticed until the data is needed.
- **Hard to follow:** long transfers give little feedback about progress, errors, or which part failed.

## What it solves

RavenX turns a large, risky copy into a fast, checked, repeatable one:

- **Speed:** many parts of the folder are transferred at the same time.
- **Confidence:** every folder is checksum-verified against the original as soon as it is copied, and any difference is reported by file name.
- **Resilience:** an interrupted run continues where it stopped; finished files are not sent again.
- **Clarity:** a live progress display, a results table, and a log for every folder.
- **Safety:** nothing is ever deleted, and you see the full plan before anything starts.

## How it solves it

1. **Splits the work.** Each immediate subfolder of the source becomes its own transfer job, plus one job for files directly in the top folder.
2. **Runs jobs in parallel.** Up to 16 `rsync` processes work at once (you choose with `-j`), started in a staggered way so the server is not overwhelmed.
3. **Verifies each folder right after its copy.** With `-V`, RavenX compares checksums of the source and the copy (a read-only check) while other folders are still copying.
4. **Resumes cleanly.** Re-running the same command skips files that are already complete and finishes partially copied ones.
5. **Connects securely.** It uses your SSH key if you have one. Otherwise it asks for your password **once** and shares that single login across all transfers.
6. **Checks before it starts.** It confirms the connection, the required tools on both machines, and that the destination is writable, then shows a transfer plan for you to approve.

## Examples

**Install RavenX as a command** (on your machine, then on a server):

```bash
python3 ravenx.py --install
ravenx --install -s user@server
```

**Pull** a folder from a server to your machine, verifying every subfolder:

```bash
ravenx --pull -s user@server:/data/project -d ~/backup/project -V
```

**Push** a local folder to a server:

```bash
ravenx --push -s ~/results -d user@server:/data/results -V
```

**Limit** the number of simultaneous transfers (e.g. on a busy server):

```bash
ravenx --pull -s user@server:/data/project -d ~/backup/project -j 8 -V
```

**Resume** after an interruption: simply run the same command again.

See all options with:

```bash
ravenx --help
```

## License

RavenX is **source-available** and **free for personal, academic, research and other noncommercial use** under the [PolyForm Noncommercial License 1.0.0](LICENSE).

**Commercial use** (by or for a company, in a paid product or service, or any other commercial application) requires a separate commercial license. Please contact **Siddhakam Palmal** at [sidpalmal@gmail.com](mailto:sidpalmal@gmail.com).

Copyright © 2026 Siddhakam Palmal.
