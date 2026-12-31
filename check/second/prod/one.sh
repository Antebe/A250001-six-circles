#!/bin/sh
# one.sh NUMBER: one certificate of the class prod (called by ../run.sh, which sets SIX = the repository and O = the folder of the logs)
i=$1; P=$SIX/proofs/prod; T=$SIX/check/work/prod_tmp/$i; mkdir -p "$T"
if [ -e "$P/$i.json.gz" ]; then ln -sf "$P/$i.json.gz" "$T/$i.json.gz"; else cat "$P/$i.json.gz.part"[0-9][0-9] > "$T/$i.json.gz"; fi
MC_CERTDIR=$T MC_TMP=$T "$SIX/check/work/python" -B "$SIX/check/second/prod/mycheck.py" "$i" > "$O/prod_$i.jsonl" 2>&1
rm -rf "$T"
