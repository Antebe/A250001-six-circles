#!/bin/sh
# The complete check with the first set of programs.  usage: sh check/setup.sh [PYTHON] ; sh check/first/run.sh [JOBS (8)] [MEMORY in GB (12)]
D=$(cd "$(dirname "$0")" && pwd); exec "$D/../work/python" -B "$D/audit.py" "$@"
