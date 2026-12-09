#!/bin/bash
# Watcher: wait for the hi3e10 rsync (pid $1) to finish, verify, then swap
# scripts/rh data dirs/txt files to symlinks into /media/jsmille/Omnicron.
# Logs everything to out_move_completion.log. Deletes NOTHING outside the
# repo's own (already-copied) data dirs.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
LOG="$HERE/out_move_completion.log"
OMNI=/media/jsmille/Omnicron/rh-missing-tail
MB="/media/jsmille/My Book/rh-missing-tail"
exec >>"$LOG" 2>&1
echo "=== watcher start $(date -Is), waiting for rsync (pgrep rsync -rlt.*hi3e10)"
while pgrep -f "rsync -rlt.*hi3e10" > /dev/null; do sleep 120; done
sleep 10
echo "=== rsync exited $(date -Is)"

fail=0
# 1. rsync log must end with stats and no error line
if ! tr '\r' '\n' < "$HERE/out_move_hi3e10_to_omnicron.log" | tail -20 | grep -q "Total transferred file size\|total size is"; then
  echo "FAIL: no rsync final stats in log"; fail=1
fi
if tr '\r' '\n' < "$HERE/out_move_hi3e10_to_omnicron.log" | grep -q "rsync error\|rsync: "; then
  echo "FAIL: rsync error line present"; fail=1
fi

# 2. size check on the band file
SRC="$MB/hi3e10/zeros_2999e6_to_30000e6.f64"
DST="$OMNI/hi3e10/zeros_2999e6_to_30000e6.f64"
SS=$(stat -c%s "$SRC" 2>/dev/null || echo missing)
DS=$(stat -c%s "$DST" 2>/dev/null || echo missing)
echo "band sizes: src=$SS dst=$DS"
[ "$SS" = "$DS" ] || { echo "FAIL: size mismatch"; fail=1; }

# 3. head/mid/tail 1GiB md5 spot check src vs dst
if [ "$fail" = 0 ]; then
  for off in 0 $((SS/2)) $((SS-1073741824)); do
    a=$(dd if="$SRC" bs=1M count=1024 skip=$((off/1048576)) 2>/dev/null | md5sum | cut -d' ' -f1)
    b=$(dd if="$DST" bs=1M count=1024 skip=$((off/1048576)) 2>/dev/null | md5sum | cut -d' ' -f1)
    echo "spot off=$off src=$a dst=$b"
    [ "$a" = "$b" ] || { echo "FAIL: spot md5 mismatch at $off"; fail=1; }
  done
fi

# 4. full directory listing equality (file names + sizes, excluding tmp files)
if [ "$fail" = 0 ]; then
  ( cd "$MB/hi3e10" && find . -type f ! -name ".*" -printf "%P %s\n" | sort ) > /tmp/mv_src_list.txt
  ( cd "$OMNI/hi3e10" && find . -type f ! -name ".*" -printf "%P %s\n" | sort ) > /tmp/mv_dst_list.txt
  if diff /tmp/mv_src_list.txt /tmp/mv_dst_list.txt; then
    echo "OK: hi3e10 file inventory identical"
  else
    echo "FAIL: hi3e10 inventory differs"; fail=1
  fi
fi

if [ "$fail" != 0 ]; then
  echo "=== VERIFICATION FAILED — no symlinks swapped. Inspect this log."
  exit 1
fi

# 5. swap: local data dirs -> symlinks into Omnicron
cd "$HERE"
rmdir hi3e10 2>/dev/null
if [ ! -L hi3e10 ]; then ln -sfn "$OMNI/hi3e10" hi3e10; fi
ln -sfn "$OMNI/hi3e10" hi3e10.hdd-symlink
for d in hi1e9 hi3e9 lshards ext1e7; do
  # only replace if the Omnicron copy exists
  if [ -d "$OMNI/$d" ]; then
    rm -rf "$d.tmp-old" && mv "$d" "$d.tmp-old" 2>/dev/null
    ln -sfn "$OMNI/$d" "$d"
    echo "swapped $d -> $OMNI/$d (old kept as $d.tmp-old)"
  else
    echo "SKIP $d: no Omnicron copy"
  fi
done
for f in zeros_hi1e7_band.txt zeros_T10000000_ext_full.txt \
         zeros_T10000000_lmfdb_HEAD2.1M.txt zeros_T10000000_lmfdb.txt; do
  if [ -f "$OMNI/$f" ]; then
    mv "$f" "$f.tmp-old" 2>/dev/null
    ln -sfn "$OMNI/$f" "$f"
    echo "swapped $f (old kept as $f.tmp-old)"
  fi
done

echo "=== swap complete $(date -Is)"
ls -la "$HERE" | grep -E "hi1e9|hi3e9|hi3e10|lshards|ext1e7|zeros_" | head -20