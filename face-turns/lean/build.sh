# Builds the runs one after the other, because each needs much memory, then the final theorem.
set -e
for i in $(seq -w 0 26); do
  lake build Tuttminx.Runs.R$i
done
lake build Tuttminx.Main
