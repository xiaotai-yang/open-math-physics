#!/usr/bin/env bash
set -euo pipefail
src=$(realpath "$1")
ctx=$(mktemp -d)
trap 'rm -rf "$ctx"' EXIT

# Network access is limited to preparing the toolchain and pinned dependencies.
# Only the default branch supplies configuration, commands and the audit.
cp equivalences/lean/{Audit.lean,lean-toolchain,lakefile.toml,lake-manifest.json} "$ctx/"
# Limit mathlib downloads to the modules used here. Pass only literal module names.
grep -rhE '^import Mathlib\.[A-Za-z0-9_.]+$' "$src/Gibbs" "$src/Gibbs.lean" |
  cut -d' ' -f2 | LC_ALL=C sort -u > "$ctx/imports"
docker build --progress=plain -f .github/scripts/Lean.Dockerfile -t gibbs-verifier "$ctx"

# No GitHub token, network, runner command files or shared cache in the container.
# Start a fresh audit process after Lake exits, with the build output read-only.
volume=$(docker volume create)
trap 'docker volume rm -f "$volume" >/dev/null; rm -rf "$ctx"' EXIT
run=(docker run --rm --network=none --cap-drop=ALL --security-opt=no-new-privileges
     --mount "type=bind,src=$src/Gibbs,dst=/proof/Gibbs,readonly"
     --mount "type=bind,src=$src/Gibbs.lean,dst=/proof/Gibbs.lean,readonly")
# Treat compiler output as text, including lines resembling runner commands.
stop=$(cat /proc/sys/kernel/random/uuid)
echo "::stop-commands::$stop"
"${run[@]}" -v "$volume:/proof/.lake/build" gibbs-verifier lake build Gibbs
"${run[@]}" -v "$volume:/proof/.lake/build:ro" gibbs-verifier lake env lean Audit.lean | tee "$ctx/audit.log"
echo "::$stop::"
count=$(find "$src/Gibbs" -name '*.lean' -type f | wc -l)
grep -q "^Checked $((count + 1)) modules and " "$ctx/audit.log" || {
  echo "The audit must cover every module. Import new modules from Gibbs.lean."
  exit 1
}
grep -q '^Verified theorem in the audited set: Gibbs.Verified.planar_full$' "$ctx/audit.log"
