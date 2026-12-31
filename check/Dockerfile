# Everything the programs need, on Debian Linux:
#   docker build -t six-circles -f check/Dockerfile check          (the folder check/ is enough as context)
#   docker run --rm -it -v "$PWD":/repo six-circles sh check/second/run.sh 6
# The programs are compiled when the container starts.  Use a clone of its own for Docker: check/work contains compiled programs of one system.
FROM python:3.13-slim-trixie
RUN apt-get update && apt-get install -y --no-install-recommends g++ libgmp-dev zlib1g-dev xz-utils curl && rm -rf /var/lib/apt/lists/* \
 && pip install --no-cache-dir numpy==2.5.5 scipy==1.18.1 python-flint==0.9.0 sympy==1.14.0 mpmath==1.3.0
WORKDIR /repo
ENTRYPOINT ["sh", "-c", "sh check/setup.sh python3 && exec \"$@\"", "--"]
CMD ["sh", "check/second/run.sh", "6"]
