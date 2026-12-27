#!/usr/bin/env bash
# Every 5 s: the time, the memory in use in MB, and the largest processes with theirs (slow.yml, to see what a suite was doing that
# ran out of memory). Runs until it is stopped. The log is public: only leanto's own arguments are shown, of the others the name.
while sleep 5; do
  used="$(free -m | awk '/^Mem/ {print $2 - $7}')"
  most="$(ps -eo rss,comm,args --sort=-rss | sed -n '2,11p' |
    awk '{mb = int($1 / 1024); if ($2 == "leanto") print mb, $2, $4, $5, $6, $7, $8; else if ($2 == "lean") print mb, $2, $4; else print mb, $2}' | tr '\n' ';')"
  echo "$(date +%T) $used MB: $most"
done
