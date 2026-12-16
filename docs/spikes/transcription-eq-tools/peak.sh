#!/bin/bash
# peak.sh cmd...: run cmd, print "[secs s peakMB MB exit n]" to stderr: the
# largest VmHWM of any process in the container while it runs
s=$(date +%s); "$@" & p=$!; peak=0
while kill -0 $p 2>/dev/null; do
  for f in /proc/[0-9]*/status; do
    h=$(awk '/VmHWM/{print $2}' $f 2>/dev/null); [ -n "$h" ] && [ "$h" -gt "$peak" ] && peak=$h
  done; sleep 0.5
done
wait $p; e=$?
echo "[$(( $(date +%s)-s )) s $((peak/1024)) MB exit $e]" >&2
exit $e
