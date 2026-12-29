#!/bin/bash
# ck/run.sh chain Vdir (run from the folder above) : checks every link from the solved end upwards; resumable
C=($(cat $1)); n=${#C[@]}
for ((i=n-2;i>=0;i--)); do S=${C[i]}; [ -e ck/OK_$S ] && continue
 if [ $i != $((n-2)) ]; then ./ck/conv $S ${C[i+1]} $2/$S ck/V_$S || { echo FAILED conv $S; exit 1; }; fi
 ./ck/chk $1 $i 1500 || { echo FAILED $S code $?; exit 1; }
 rm -f ck/V_$S
done
echo ALLDONE
