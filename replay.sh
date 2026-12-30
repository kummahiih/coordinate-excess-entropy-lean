#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake env lean --version
lake build
modules=(CoordinateEntropy)
for src in CoordinateEntropy/*.lean; do
  path="${src%.lean}"
  modules+=("${path//\//.}")
done
lake env leanchecker -v "${modules[@]}"
lake env lean -DwarningAsError=true checks/Audit.lean
