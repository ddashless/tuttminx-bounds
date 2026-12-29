#!/bin/bash
# drive.sh chainfile dir "budgets" : link stages from the solved end upwards; resumable.
# Each link tries the budgets in turn (seconds of expected work) and moves to the next, easier one when the time limit is hit.
export MF=15,12,0,0 KF=${KF:-11}
C=($(cat $1)); D=$2; n=${#C[@]}
for ((i=n-3;i>=0;i--)); do S=${C[i]};M=${C[i+1]};E=${C[i+2]}
 [ -e $D/$S ] && continue
 if [ $((i+2)) = $((n-1)) ]; then V=-; else V=$D/$M; fi
 for b in $3; do
  if [ $b -ge 300 ]; then L=$((b*3+600)); else L=$((b*10+400)); fi
  echo "TRY $S $M budget $b limit $L" >> $D/log
  timeout $L ./vjoin $S $M $E $V $D/$S $b ${TR:-60} >> $D/log 2>&1; r=$?
  [ $r = 0 ] && break
  [ $r = 124 ] || { echo "FAILED $S code $r" >> $D/log; exit 1; }
 done
 [ -e $D/$S ] || { echo "FAILED $S all budgets" >> $D/log; exit 1; }
done
echo ALLDONE >> $D/log
