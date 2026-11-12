#!/bin/bash
set -e
cd /home/jeremy/nvidia_bug_finding/linux/open-gpu-kernel-modules
make clean >/dev/null 2>&1 || true
make -j32 SYSSRC=/home/jeremy/nvidia_bug_finding/linux
