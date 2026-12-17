#!/usr/bin/env node
// Thin npm launcher for leanto: `npx leanto init` in a host project.
// It does only the bootstrap a standalone binary cannot do for itself
// -- find or (with consent) install the pinned, checksummed elan and
// Lean toolchain, seed <dir>/lean-toolchain and a lakefile.toml
// requiring this package's leanto release, then run that release's
// `leanto init` with your arguments, in your working directory.
// Everything after that (scripts, bootstrap.sh, specs, generated code)
// is the leanto binary's, exactly as with ./init.sh.
//
// Consent: interactive terminals are asked; LEANTO_BOOTSTRAP_YES=1 or
// CI=true counts as yes; anything else exits 2 before downloading and
// prints the retry command. ELAN_HOME selects the elan home (default
// ~/.elan); no shell profile is edited and no pin is rewritten (an
// incompatible lean-toolchain is an error, unless --force).
// Test/mirror overrides: LEANTO_ELAN_TARBALL, LEANTO_ELAN_SUM,
// LEANTO_GIT_URL, LEANTO_LEANTO_REV.
'use strict';
const fs = require('fs');
const os = require('os');
const path = require('path');
const crypto = require('crypto');
const { spawnSync } = require('child_process');

const TOOLCHAIN = 'leanprover/lean4:v4.36.0'; // must match ../../lean-toolchain at this version
const LEAN_VER = TOOLCHAIN.split(':v')[1];
const ELAN_VERSION = 'v4.4.0';
const ELAN_SUMS = { // sha256 of elan-<target>.tar.gz at ELAN_VERSION (see docker/install-elan.sh)
  'linux-x64':   { target: 'x86_64-unknown-linux-gnu',  sum: '0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2' },
  'linux-arm64': { target: 'aarch64-unknown-linux-gnu', sum: '45cde3006f82f98804c94cf2ca4949d117060a5f3cc8afa62f523759947ee21f' },
  'darwin-arm64': { target: 'aarch64-apple-darwin',      sum: '27af24edeace839730e8c9119783f12d5f694327d4771605021ca09db1ab0a87' },
};
const version = require('../package.json').version;
const args = process.argv.slice(2);
const cmd = 'npx leanto ' + args.join(' ');
const die = (msg, code = 1) => { console.error(`leanto(npm): ${msg}`); process.exit(code); };

if (!args.length || args[0] === '--help' || args[0] === '-h' || args[0] === 'help') {
  console.log(`usage: npx leanto init [leanto init options]\n\nProvisions the pinned Lean toolchain (${TOOLCHAIN}) into $ELAN_HOME\n(default ~/.elan) with your consent, then runs leanto ${version}'s init\nin logic/ (see 'leanto init --help' once installed). Downloads happen\non first use only; rerun with LEANTO_BOOTSTRAP_YES=1 to consent\nnoninteractively.`);
  process.exit(args.length ? 0 : 2);
}
if (args[0] !== 'init') die(`only 'init' goes through the npm launcher; run the leanto binary (./init.sh installs it) for '${args[0]}' (exit code)`, 2);
if (args.includes('--help') || args.includes('-h')) {
  console.log(`usage: npx leanto init [leanto init options]\n\nAsking for help installs nothing. After a first successful init,\n'leanto init --help' lists every option. This launcher provisions\nthe pinned Lean toolchain (${TOOLCHAIN}) into $ELAN_HOME (default\n~/.elan) with consent (LEANTO_BOOTSTRAP_YES=1 or CI=true), seeds\nlogic/lean-toolchain and a lakefile requiring leanto ${version},\nthen runs that release's init with your arguments.`);
  process.exit(0);
}

const opt = (name) => { const i = args.indexOf(name); return i >= 0 && i + 1 < args.length ? args[i + 1] : null; };
const force = args.includes('--force');
const hostArg = opt('--host');
const host = hostArg ? path.resolve(hostArg) : process.cwd();
const dirName = opt('--dir') || 'logic';
// validate before writing anything: the Lean project must be a
// directory inside the host (absolute paths and `..` are refused, as
// `leanto init` itself refuses them -- but this launcher seeds files
// first, so it must refuse them before mkdir/write, not after)
if (path.isAbsolute(dirName) || dirName === '.' || dirName.split(/[\\/]/).includes('..'))
  die(`--dir ${dirName}: give a directory inside the host project, relative to it`);
if (!fs.existsSync(host) || !fs.statSync(host).isDirectory())
  die(`--host ${host}: no such directory`);
const dir = path.resolve(host, dirName);
if (fs.existsSync(dir) && !fs.realpathSync(dir).startsWith(fs.realpathSync(host) + path.sep))
  die(`--dir ${dirName}: ${dir} resolves outside the host project ${host}`);
const elanHome = process.env.ELAN_HOME || path.join(os.homedir(), '.elan');
const elanBin = path.join(elanHome, 'bin');
const lakePath = path.join(elanBin, 'lake');
const env = { ...process.env, ELAN_HOME: elanHome, ELAN_TOOLCHAIN: TOOLCHAIN, PATH: elanBin + path.delimiter + (process.env.PATH || '') };

function toolchainInstalled() {
  // presence only: asking elan's lake for its version with
  // ELAN_TOOLCHAIN set would download the toolchain, which must not
  // happen before consent. `elan toolchain list` never downloads.
  const elan = path.join(elanBin, 'elan');
  if (fs.existsSync(elan)) {
    const r = spawnSync(elan, ['toolchain', 'list'], { env, encoding: 'utf8' });
    if (r.status === 0 && (r.stdout + r.stderr).includes(TOOLCHAIN)) return true;
    if (r.status === 0 && !(r.stdout + r.stderr).includes(LEAN_VER)) return false;
  }
  const tcDir = path.join(elanHome, 'toolchains');
  try { return fs.readdirSync(tcDir).some((d) => d.includes(LEAN_VER)); } catch { return false; }
}
function lakeVersionOk() {
  // only called once the toolchain is known present (or just
  // installed): with the pin installed this downloads nothing
  if (!fs.existsSync(lakePath)) return false;
  const r = spawnSync(lakePath, ['--version'], { env, encoding: 'utf8' });
  return r.status === 0 && (r.stdout + r.stderr).includes(LEAN_VER);
}
function consent() {
  const yes = process.env.LEANTO_BOOTSTRAP_YES;
  if (yes === '1' || yes === 'true' || yes === 'yes' || process.env.CI === 'true') return true;
  if (!process.stdin.isTTY) return false;
  console.error(`leanto(npm): ${cmd} needs Lean ${TOOLCHAIN}, which is not installed yet.`);
  console.error(`It will download elan ${ELAN_VERSION} (checksummed) and Lean into ${elanHome} (no sudo, no shell-profile changes).`);
  process.stdout.write('Install now? [y/N] ');
  const buf = Buffer.alloc(64);
  let n = 0;
  try { n = fs.readSync(0, buf, 0, 64, null); } catch { return false; }
  return /^y(es)?$/i.test(buf.subarray(0, n).toString().trim());
}
function sleep(ms) { Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, ms); }
async function withLock(fn) {
  fs.mkdirSync(elanHome, { recursive: true });
  const lock = path.join(elanHome, '.leanto-bootstrap.lock');
  for (let i = 0; ; i++) {
    try { fs.mkdirSync(lock); break; }
    catch { if (i > 600) die(`timed out waiting for another bootstrap (${lock}); if none is running, remove it and retry`); sleep(1000); }
  }
  try { return await fn(); } finally { try { fs.rmdirSync(lock); } catch {} }
}
async function fetchTo(url, dest, redirects = 5) {
  const res = await fetch(url, { redirect: 'follow' });
  if (!res.ok) throw new Error(`HTTP ${res.status} for ${url}`);
  fs.writeFileSync(dest, Buffer.from(await res.arrayBuffer()));
}
async function installElan() {
  const key = `${process.platform}-${process.arch}`;
  const pinned = ELAN_SUMS[key];
  if (!pinned) die(`no pinned elan for ${process.platform}-${process.arch}; install elan yourself (https://lean-lang.org/install), then rerun: ${cmd}`);
  const sum = process.env.LEANTO_ELAN_SUM || pinned.sum;
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'leanto-elan-'));
  let failure = null;
  try {
    console.error(`leanto(npm): downloading elan ${ELAN_VERSION} into ${elanHome} (first use only)...`);
    const tgz = path.join(tmp, 'elan.tar.gz');
    if (process.env.LEANTO_ELAN_TARBALL) fs.copyFileSync(process.env.LEANTO_ELAN_TARBALL, tgz);
    else await fetchTo(`https://github.com/leanprover/elan/releases/download/${ELAN_VERSION}/elan-${pinned.target}.tar.gz`, tgz);
    finishInstall(tmp, tgz, sum);
  } catch (e) {
    failure = e; // cleaned up in finally below, reported after it
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
  if (failure) die(`${cmd}: ${failure.message}; check the connection and rerun: ${cmd}`);
}
function finishInstall(tmp, tgz, sum) {
  const got = crypto.createHash('sha256').update(fs.readFileSync(tgz)).digest('hex');
  if (got !== sum) throw new Error('elan download failed its checksum: refusing to run it');
  const r = spawnSync('tar', ['-xzf', tgz, '-C', tmp], { encoding: 'utf8' });
  if (r.status !== 0) throw new Error('elan download is not a readable tarball');
  const r2 = spawnSync(path.join(tmp, 'elan-init'), ['-y', '--no-modify-path', '--default-toolchain', 'none'], { env, stdio: 'inherit' });
  if (r2.status !== 0) throw new Error("elan's installer failed (a partial install is replaced on retry)");
}

function relpath(from, to) {
  const parts = (s) => s.split(path.sep).filter(Boolean);
  const f = parts(from), t = parts(to);
  let k = 0; while (k < f.length && k < t.length && f[k] === t[k]) k++;
  const out = [...Array(f.length - k).fill('..'), ...t.slice(k)].join('/');
  return out || '.';
}

async function main() {
  if (!toolchainInstalled()) {
    if (!consent()) die(`${cmd}: Lean ${TOOLCHAIN} is not installed, and downloading needs consent.\nleanto(npm): rerun with: LEANTO_BOOTSTRAP_YES=1 ${cmd}`, 2);
    await withLock(async () => {
      if (!toolchainInstalled()) {
        if (!fs.existsSync(lakePath)) await installElan();
        console.error(`leanto(npm): downloading Lean ${TOOLCHAIN} (first use only)...`);
        const r = spawnSync(lakePath, ['--version'], { env, encoding: 'utf8' });
        if (r.status !== 0 || !(r.stdout + r.stderr).includes(LEAN_VER))
          die(`${cmd}: downloading Lean ${TOOLCHAIN} failed (${(r.stderr || r.stdout || '').trim()}); check the connection and rerun: ${cmd}`);
      }
    });
  }
  if (!lakeVersionOk()) die(`elan installed, but its lake does not answer for ${TOOLCHAIN}; rerun: ${cmd}`);
  // seed the smallest project init needs (mirrors init.sh; leanto init
  // completes it and never rewrites these once they require leanto)
  fs.mkdirSync(dir, { recursive: true });
  const tcFile = path.join(dir, 'lean-toolchain');
  if (fs.existsSync(tcFile) && fs.readFileSync(tcFile, 'utf8').trim() !== TOOLCHAIN && !force)
    die(`${path.relative(host, tcFile)} says ${fs.readFileSync(tcFile, 'utf8').trim()}, the leanto ${version} launcher needs ${TOOLCHAIN} (--force replaces it)`);
  fs.writeFileSync(tcFile, TOOLCHAIN + '\n');
  const lf = path.join(dir, 'lakefile.toml');
  let lfText = fs.existsSync(lf) ? fs.readFileSync(lf, 'utf8') : '';
  if (!lfText.includes('name = "leanto"')) {
    if (lfText && !force) die(`${path.relative(host, lf)} exists and does not require leanto (--force replaces it)`);
    const lp = opt('--leanto-path');
    let src;
    if (lp) src = `path = "${relpath(dir, path.resolve(lp))}"`;
    else {
      const url = process.env.LEANTO_GIT_URL || 'https://github.com/jordw/leanto.git';
      const rev = process.env.LEANTO_LEANTO_REV || `v${version}`;
      // a branch ref given through the env is pinned by leanto init's own rules; a tag is kept as-is
      src = `git = "${url}"\nrev = "${rev}"`;
    }
    const pkg = path.basename(dir).replace(/[^A-Za-z0-9\n]/g, '_');
    fs.writeFileSync(lf, `name = "${pkg}"\n\n[[require]]\nname = "leanto"\n${src}\n`);
  }
  // --leanto-path is relative to the caller's cwd; leanto init runs in
  // <dir>, so absolutize it (init.sh does the same)
  const fwd = args.slice(1); // drop the 'init' subcommand itself
  const li = fwd.indexOf('--leanto-path');
  if (li >= 0 && fwd[li + 1]) fwd[li + 1] = path.resolve(fwd[li + 1]);
  console.error(`leanto(npm): running leanto ${version} init in ${path.relative(host, dir)}/ (first run downloads Lean ${TOOLCHAIN} and builds leanto)...`);
  const r = spawnSync(lakePath, ['exe', 'leanto', 'init', ...fwd], { cwd: dir, env, stdio: 'inherit' });
  process.exit(r.status === null ? 1 : r.status);
}
main().catch((e) => die(`${cmd}: ${e.message}`));
