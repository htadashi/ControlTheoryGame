#!/usr/bin/env bash
# Builds the game once the devcontainer is created. If the game depends on mathlib, the
# prebuilt mathlib is downloaded first, building it from scratch would take hours.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."

# Without a `lake-manifest.json`, lake resolves the dependencies first, which runs mathlib's
# post-update hook. That hook would download all of mathlib instead of the part the game needs.
export MATHLIB_NO_CACHE_ON_UPDATE=1

# Fetches the dependencies, so that the script below can read their imports.
lake env true

# Downloads only the mathlib files that the game needs, building them from scratch would take hours.
if ! lake exe cache get $(python3 scripts/mathlib_imports.py); then
  echo "Downloading the prebuilt mathlib failed, not building it from scratch." >&2
  echo "Run \`lake exe cache get \$(python3 scripts/mathlib_imports.py)\` and then \`lake build\` to try again." >&2
  exit 1
fi

lake build
