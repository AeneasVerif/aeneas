# Aeneas — Lean Backend

Aeneas translates Rust programs to pure Lean code for formal verification.

## Skill Files

All detailed instructions for AI agents live in `documentation/skills/`. These are
the **source of truth** — they are symlinked to `.agents/skills/` (OpenAI Codex,
Gemini CLI / Antigravity, Agent Skills standard), `.claude/skills/` (Anthropic
Claude Code), `.github/skills/`, and `.github/instructions/` (GitHub Copilot).
**Always edit files in `documentation/skills/`** and run `bash scripts/sync-skills.sh`
when adding, renaming, or removing skills.

| Skill file | Covers |
|---|---|
| `aeneas-lean-proofs` | **Start here for Lean 4 proofs:** concise reference for `@[step]`, go-to idioms, tactics, `#decompose`, banned tactics, and `lean-beam` MCP workflow |
| `aeneas-compiler-dev` | Dev workflow, formatting, tests, error macros, **skill file structure**, **build rules** |
| `skill-file-authoring` | Rules for writing, editing, and maintaining skill files (`scripts/sync-skills.sh`) |

## Key Documentation

- `documentation/getting-started.md` — **Start here:** Rust → LLBC → Lean → first proof
- `documentation/aeneas-overview.md` — How Aeneas works, translation model, workflow
- `documentation/proof-strategies.md` — Proof strategies (step, loops, decomposition, specs)
- `documentation/tactics-reference.md` — All tactics with docstrings and examples
- `documentation/crypto-verification.md` — Crypto verification guide (ML-KEM/Kyber patterns)
- `documentation/std-models.md` — Adding a model of the Rust standard library (tests, specs)
- `documentation/tips-and-tricks.md` — Pitfalls, tips, and tricks
- `documentation/glossary.md` — Glossary of Aeneas-specific terms
