/*! CppEngine.js - Single-File C++20/PPP3rd Compiler & VM (No WASM) */
(function (root) {
  'use strict';

  class CompileError extends Error { constructor(m, t) { super(m); this.line = t ? t[2] : 1; this.col = t ? t[3] : 1; } }
  class RuntimeTrap extends Error { constructor(m, l = 0) { super(m); this.line = l; } }
  const alignUp = (v, a) => (v + a - 1) & ~(a - 1);

  // 1. LEXER & PREPROCESSOR
  const RX_TOK = /\s+|\/\/[^\n]*|\/\*[\s\S]*?\*\/|R"([^()\s\\]*)\([\s\S]*?\)\1"|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|0[xX][0-9a-fA-F']+[uUlL]*|0[bB][01']+[uUlL]*|\d[\d']*(?:\.[\d']*)?(?:[eE][+-]?\d+)?[fFlLuU]*|\.\.\.|->\*|<<=|>>=|<=>|::|->|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||[+\-*\/%^&|~!=<>]=?|[{}()[\].,;:?#]|[a-zA-Z_]\w*/y;
  const unesc = s => s.replace(/\\(x[0-9a-fA-F]{1,2}|[0-7]{1,3}|[nrtvbfae\\'"0?])/g, (_, c) => {
    const m = { n: '\n', r: '\r', t: '\t', v: '\v', b: '\b', f: '\f', a: '\x07', e: '\x1b', '\\': '\\', "'": "'", '"': '"', '0': '\0', '?': '?' };
    return m[c] !== undefined ? m[c] : String.fromCharCode(c[0] === 'x' ? parseInt(c.slice(1), 16) : parseInt(c, 8));
  });

  function lexLine(text, ln) {
    const out = []; RX_TOK.lastIndex = 0;
    while (RX_TOK.lastIndex < text.length) {
      const st = RX_TOK.lastIndex, m = RX_TOK.exec(text);
      if (!m) throw new CompileError(`Unexpected '${text[st]}'`, ['', '', ln, st + 1]);
      const raw = m[0]; if (/^\s|^\/\/|^\/\*/.test(raw)) continue;
      const col = st + 1;
      if (raw[0] === 'R' && raw[1] === '"') { const i = raw.indexOf('('); out.push(['S', raw.slice(i + 1, raw.length - i), ln, col]); }
      else if (raw[0] === '"') out.push(['S', unesc(raw.slice(1, -1)), ln, col]);
      else if (raw[0] === "'") out.push(['C', unesc(raw.slice(1, -1)).charCodeAt(0) || 0, ln, col]);
      else if (/^\d/.test(raw) || (raw[0] === '.' && /\d/.test(raw[1] || ''))) out.push(['N', raw.replace(/'/g, ''), ln, col]);
      else if (/^[a-zA-Z_]/.test(raw)) out.push(['I', raw, ln, col]);
      else out.push(['O', raw, ln, col]);
    }
    return out;
  }

  function lex(src) {
    const clean = src.replace(/\\\r?\n/g, '').replace(/\/\*[\s\S]*?\*\//g, m => m.replace(/[^\n]/g, ' '));
    return clean.split(/\r?\n/).map((l, i) => ({ line: i + 1, raw: l, toks: lexLine(l, i + 1) }));
  }

  function evalPP(toks, macros) {
    const exp = [];
    for (let i = 0; i < toks.length; i++) {
      const t = toks[i];
      if (t[0] === 'I' && t[1] === 'defined') {
        const nm = toks[i + 1]?.[1] === '(' ? (i += 3, toks[i - 1]?.[1]) : (i += 1, toks[i]?.[1]);
        exp.push(['N', macros.has(nm) ? '1' : '0']);
      } else if (t[0] === 'I') { const m = macros.get(t[1]); exp.push(...(m && !m.params ? m.body : [['N', '0']])); }
      else exp.push(t);
    }
    try { return !!Function(`"use strict";return(${exp.map(t => t[0] === 'N' ? (parseInt(t[1], 0) || 0) : t[1]).join(' ') || 0});`)(); } catch { return false; }
  }

  function expandMacros(toks, macros, seen = new Set()) {
    const out = [];
    for (let i = 0; i < toks.length; i++) {
      const t = toks[i];
      if (t[0] === 'I' && macros.has(t[1]) && !seen.has(t[1])) {
        const m = macros.get(t[1]);
        if (!m.params) { seen.add(t[1]); out.push(...expandMacros(m.body.map(b => [b[0], b[1], t[2], t[3]]), macros, seen)); seen.delete(t[1]); continue; }
        if (toks[i + 1]?.[1] === '(') {
          let j = i + 2, d = 1, cur = [], args = [];
          while (j < toks.length && d > 0) {
            const x = toks[j++];
            if (x[1] === '(') { d++; cur.push(x); } else if (x[1] === ')') { if (--d > 0) cur.push(x); }
            else if (x[1] === ',' && d === 1) { args.push(cur); cur = []; } else cur.push(x);
          }
          if (cur.length || args.length) args.push(cur);
          const rep = [];
          for (let k = 0; k < m.body.length; k++) {
            const b = m.body[k];
            if (b[1] === '#' && m.body[k + 1]?.[0] === 'I') { const pi = m.params.indexOf(m.body[k + 1][1]); if (pi >= 0) { rep.push(['S', (args[pi] || []).map(a => a[1]).join(' '), t[2], t[3]]); k++; continue; } }
            const pi = b[0] === 'I' ? m.params.indexOf(b[1]) : -1;
            if (pi >= 0) rep.push(...(args[pi] || [])); else rep.push([b[0], b[1], t[2], t[3]]);
          }
          const pasted = [];
          for (let k = 0; k < rep.length; k++) {
            if (rep[k + 1]?.[1] === '##' && rep[k + 2]) { pasted.push(...lexLine(String(rep[k][1]) + String(rep[k + 2][1]), t[2])); k += 2; }
            else pasted.push(rep[k]);
          }
          seen.add(t[1]); out.push(...expandMacros(pasted, macros, seen)); seen.delete(t[1]); i = j - 1; continue;
        }
      }
      out.push(t);
    }
    return out;
  }

  const STD_H = new Set(['iostream', 'iomanip', 'sstream', 'fstream', 'format', 'print', 'vector', 'string', 'string_view', 'array', 'span', 'deque', 'list', 'stack', 'queue', 'map', 'unordered_map', 'set', 'unordered_set', 'utility', 'tuple', 'optional', 'variant', 'memory', 'functional', 'algorithm', 'ranges', 'numeric', 'cmath', 'cstring', 'cctype', 'cassert', 'limits', 'stdexcept', 'random', 'chrono', 'cstdint', 'cstdlib']);

  function preprocess(src, opts = {}, included = new Set()) {
    const lines = lex(src), macros = opts._macros || new Map(), files = opts.files || {}, mods = opts._mods || new Set(), cond = [], tokens = [];
    const active = () => cond.every(c => c.take);
    for (const ln of lines) {
      const t = ln.toks;
      if (t[0]?.[1] === '#') {
        const dir = t[1]?.[1] || '', rest = t.slice(2);
        if (dir === 'ifdef' || dir === 'ifndef') { const tk = dir === 'ifdef' ? macros.has(rest[0]?.[1]) : !macros.has(rest[0]?.[1]); cond.push({ take: active() && tk, done: tk }); }
        else if (dir === 'if') { const tk = evalPP(rest, macros); cond.push({ take: active() && tk, done: tk }); }
        else if (dir === 'elif') { const top = cond[cond.length - 1]; if (!top) throw new CompileError('Unexpected #elif', t[1]); const tk = !top.done && evalPP(rest, macros); top.take = cond.slice(0, -1).every(c => c.take) && tk; top.done = top.done || tk; }
        else if (dir === 'else') { const top = cond[cond.length - 1]; if (!top) throw new CompileError('Unexpected #else', t[1]); top.take = cond.slice(0, -1).every(c => c.take) && !top.done; top.done = true; }
        else if (dir === 'endif') { if (!cond.pop()) throw new CompileError('Unexpected #endif', t[1]); }
        else if (!active()) continue;
        else if (dir === 'define') {
          const nm = rest[0]?.[1]; if (!nm) continue;
          const after = ln.raw.slice(ln.raw.indexOf(nm) + nm.length);
          if (after[0] === '(' && rest[1]?.[1] === '(') { let k = 2, ps = []; while (k < rest.length && rest[k][1] !== ')') { if (rest[k][0] === 'I') ps.push(rest[k][1]); k++; } macros.set(nm, { params: ps, body: rest.slice(k + 1) }); }
          else macros.set(nm, { params: null, body: rest.slice(1) });
        } else if (dir === 'undef') macros.delete(rest[0]?.[1]);
        else if (dir === 'include') {
          const h = rest[0]?.[0] === 'S' ? rest[0][1] : (rest[0]?.[1] === '<' ? rest.slice(1, rest.findIndex(x => x[1] === '>')).map(x => x[1]).join('') : '');
          if (['PPP.h', 'PPPheaders.h', 'PPP_support.h'].includes(h)) { mods.add('std'); mods.add('PPP'); }
          else if (STD_H.has(h)) { mods.add('std'); mods.add(h); }
          else if (files[h] && !included.has(h)) { included.add(h); tokens.push(...preprocess(files[h], { ...opts, _macros: macros, _mods: mods }, included).tokens.slice(0, -1)); }
        }
        continue;
      }
      if (!active()) continue;
      if (t[0]?.[1] === 'import' && t[1]?.[0] === 'I') { mods.add(t[1][1]); if (t[1][1] === 'PPP') mods.add('std'); continue; }
      tokens.push(...expandMacros(t, macros));
    }
    if (cond.length) throw new CompileError('Unterminated #if', tokens[tokens.length - 1]);
    tokens.push(['E', '', lines.length + 1, 1]);
    return { tokens, mods };
  }

  // 2. TYPE SYSTEM
  const PRIM = { void: 'v', bool: 'b', char: 'c', schar: 'a', uchar: 'h', short: 's', ushort: 't', int: 'i', uint: 'j', llong: 'x', ullong: 'y', float: 'f', double: 'd', nullptr_t: 'n' };
  const PRIM_SIZE = { v: 0, b: 1, c: 1, a: 1, h: 1, s: 2, t: 2, i: 4, j: 4, x: 8, y: 8, f: 4, d: 8, n: 4 };
  const isRef = t => t[0] === 'R' || t[0] === 'O', stripRef = t => isRef(t) ? t.slice(1) : t;
  const isConst = t => t[0] === 'K', stripK = t => t[0] === 'K' ? t.slice(1) : t, baseT = t => stripK(stripRef(t));
  const isPtr = t => baseT(t)[0] === 'P', deref = t => { const b = baseT(t); return b[0] === 'P' ? b.slice(1) : b[0] === 'A' ? b.slice(b.indexOf('_') + 1) : ''; };
  const isArr = t => baseT(t)[0] === 'A', arrLen = t => parseInt(baseT(t).slice(1, baseT(t).indexOf('_')), 10);
  const isFuncPtr = t => baseT(t)[0] === 'F' || (isPtr(t) && deref(t)[0] === 'F');
  const isInt = t => 'bcahstijxy'.includes(baseT(t)), isFloat = t => 'fd'.includes(baseT(t)), isNum = t => isInt(t) || isFloat(t), isClass = t => baseT(t)[0] === 'C';
  const encodeFnSig = (r, p) => `F${r}_${p.join(',')}E`;
  function parseFnSig(f) {
    const s = f[0] === 'P' ? f.slice(1) : f, us = s.indexOf('_'), ret = s.slice(1, us), body = s.slice(us + 1, -1);
    if (!body) return { ret, params: [] };
    const params = []; let cur = '', d = 0;
    for (const c of body) { if (c === '<' || c === 'F') d++; else if (c === '>' || c === 'E') d--; if (c === ',' && d === 0) { params.push(cur); cur = ''; } else cur += c; }
    if (cur) params.push(cur); return { ret, params };
  }
  function formatType(t) {
    if (!t) return '?'; if (t[0] === 'K') return 'const ' + formatType(t.slice(1));
    if (t[0] === 'R') return formatType(t.slice(1)) + '&'; if (t[0] === 'O') return formatType(t.slice(1)) + '&&';
    if (t[0] === 'P') return formatType(t.slice(1)) + '*';
    if (t[0] === 'A') { const u = t.indexOf('_'); return `${formatType(t.slice(u + 1))}[${t.slice(1, u)}]`; }
    if (t[0] === 'C') return t.slice(1); return Object.entries(PRIM).find(([, v]) => v === t)?.[0] || t;
  }

  // 3. PUBLIC API
  class CppEngine {
    constructor(opts = {}) { this.opts = { pppChecked: opts.pppChecked !== undefined ? opts.pppChecked : true, memBytes: opts.memBytes || 2 * 1024 * 1024, maxSteps: opts.maxSteps || 500000 }; }
    compile(code, opts = {}) {
      try { const { tokens, mods } = preprocess(code, { files: opts.files || {} }); return { ok: true, diags: [], prog: new Compiler(tokens, mods, this.opts).compileTU() }; }
      catch (e) { return { ok: false, diags: [{ sev: 'error', line: e instanceof CompileError ? e.line : 1, col: e instanceof CompileError ? e.col : 1, msg: e.message }], prog: null }; }
    }
    *run(prog, opts = {}) { yield* new VM(prog, { ...this.opts, ...opts }).execute(); }
    exec(code, stdin = '', opts = {}) {
      const c = this.compile(code, opts);
      if (!c.ok) return { ok: false, diags: c.diags, stdout: '', stderr: c.diags.map(d => `Line ${d.line}: ${d.msg}`).join('\n'), exitCode: 1 };
      const gen = this.run(c.prog, { stdin, batchStdin: true, vfs: opts.vfs }); let last = null;
      while (true) { const s = gen.next(); last = s.value; if (s.done || !last || last.status === 'done' || last.status === 'error') break; if (last.status === 'input') return { ok: false, waitingInput: true, stdout: last.stdout, stderr: last.stderr, exitCode: 1 }; }
      return { ok: last?.status === 'done' && last.exitCode === 0, diags: [], stdout: last?.stdout || '', stderr: last?.stderr || '', exitCode: last?.exitCode ?? 0, ubWarnings: last?.snapshot?.ubWarnings || [], vfs: last?.snapshot?.vfs };
    }
  }

  // 4. COMPILER
  class Compiler {
    constructor(tokens, mods, opts) {
      this.T = tokens; this.p = 0; this.mods = mods; this.opts = opts;
      this.bc = []; this.lineMap = []; this.funcs = []; this.nativeMap = new Map(); this.nativeFuncsById = new Map();
      this.typeMeta = new Map(); this.roStrs = new Map(); this.roBytes = []; this.staticBase = 0x001000; this.staticPtr = 0x001000;
      this.globalInits = []; this.tplDepth = 0; this.lambdaCount = 0;
      this.rootScope = this.newScope(null, 'global'); this.scope = this.rootScope; this.curFn = null;
      this.loopStack = []; this.scopeDepth = 0; this.labels = new Map(); this.pendingGotos = [];
      this.initStdAndPPP();
    }
    newScope(parent, kind = 'block', ns = '') { return { parent, kind, ns, vars: new Map(), types: new Map(), funcs: new Map(), tpls: new Map(), namespaces: new Map(), concepts: new Map(), usings: [] }; }
    peek(off = 0) { return this.T[this.p + off] || ['E', '', 1, 1]; }
    next() { return this.T[this.p++] || ['E', '', 1, 1]; }
    eat(val) { if (this.peek()[1] === val) { this.p++; return true; } return false; }
    expect(val, msg) {
      const t = this.peek(), ok = (val === 'I' || val === 'S') ? (t[0] === val) : (t[1] === val);
      if (!ok) throw new CompileError(msg || `Expected ${val === 'I' ? 'identifier' : val === 'S' ? 'string literal' : `'${val}'`}, got '${t[1] || 'EOF'}'`, t);
      this.p++; return t;
    }
    err(msg, tok) { throw new CompileError(msg, tok || this.peek()); }
    emit(op, a = 0, b = 0, line) { const i = this.bc.length; this.bc.push([op, a, b]); this.lineMap[i] = line || this.peek()[2] || 1; return i; }
    patch(i, tgt) { this.bc[i][1] = tgt; }
    captureSegment(fn) { const sb = this.bc, sl = this.lineMap; this.bc = []; this.lineMap = []; const res = fn(), seg = { bc: this.bc, lm: this.lineMap, res }; this.bc = sb; this.lineMap = sl; return seg; }
    appendSegment(seg) { const base = this.bc.length; for (let i = 0; i < seg.bc.length; i++) { const ins = [...seg.bc[i]]; if (ins[0] === 'JMP' || ins[0] === 'JZ') ins[1] += base; this.bc.push(ins); this.lineMap.push(seg.lm[i]); } }

    sizeofT(t) { const b = baseT(t); if (PRIM_SIZE[b] !== undefined) return PRIM_SIZE[b]; if (b[0] === 'P' || b[0] === 'F') return 4; if (b[0] === 'A') { const u = b.indexOf('_'); return parseInt(b.slice(1, u), 10) * this.sizeofT(b.slice(u + 1)); } return this.typeMeta.get(b)?.size || 4; }
    alignofT(t) { const b = baseT(t); if (PRIM_SIZE[b] !== undefined) return Math.max(1, PRIM_SIZE[b]); if (b[0] === 'P' || b[0] === 'F') return 4; if (b[0] === 'A') return this.alignofT(b.slice(b.indexOf('_') + 1)); return this.typeMeta.get(b)?.align || 4; }
    internStr(str) {
      if (this.roStrs.has(str)) return this.roStrs.get(str);
      const addr = this.staticPtr; for (let i = 0; i < str.length; i++) this.roBytes.push(str.charCodeAt(i) & 0xff); this.roBytes.push(0);
      this.staticPtr = alignUp(this.staticPtr + str.length + 1, 4); while (this.roBytes.length < this.staticPtr - this.staticBase) this.roBytes.push(0);
      this.roStrs.set(str, addr); return addr;
    }
    allocStatic(sz, al = 4) { this.staticPtr = alignUp(this.staticPtr, al); const a = this.staticPtr; this.staticPtr += sz; while (this.roBytes.length < this.staticPtr - this.staticBase) this.roBytes.push(0); return a; }
    allocLocal(tid) { const sz = Math.max(4, this.sizeofT(tid)), al = Math.max(4, this.alignofT(tid)); this.curFn.localsSize = alignUp(this.curFn.localsSize, al); const off = this.curFn.localsSize; this.curFn.localsSize += sz; return off; }

    lookupVar(n) { for (let s = this.scope; s; s = s.parent) { if (s.vars.has(n)) return s.vars.get(n); for (const u of s.usings) if (u.vars.has(n)) return u.vars.get(n); } return null; }
    lookupType(n) { if (n.includes('::')) { const r = this.resolveQualified(n.split('::')); if (r?.type) return r.type; } for (let s = this.scope; s; s = s.parent) { if (s.types.has(n)) return s.types.get(n); for (const u of s.usings) if (u.types.has(n)) return u.types.get(n); } return null; }
    lookupFuncs(n) { const o = []; for (let s = this.scope; s; s = s.parent) { if (s.funcs.has(n)) o.push(...s.funcs.get(n)); for (const u of s.usings) if (u.funcs.has(n)) o.push(...u.funcs.get(n)); } return o; }
    lookupTpl(n) { const c = n.replace(/^(?:std|PPP)::/, ''); for (let s = this.scope; s; s = s.parent) { if (s.tpls.has(c)) return s.tpls.get(c); for (const u of s.usings) if (u.tpls.has(c)) return u.tpls.get(c); } return []; }
    resolveQualified(parts) {
      let cur = null; const first = parts[0];
      if (!first) cur = this.rootScope;
      else for (let s = this.scope; s; s = s.parent) {
        if (s.namespaces.has(first)) { cur = s.namespaces.get(first); break; }
        if (s.types.has(first)) { const tid = s.types.get(first); cur = { typeScope: this.typeMeta.get(baseT(tid)), tid }; break; }
        for (const u of s.usings) { if (u.namespaces.has(first)) { cur = u.namespaces.get(first); break; } if (u.types.has(first)) { const tid = u.types.get(first); cur = { typeScope: this.typeMeta.get(baseT(tid)), tid }; break; } }
        if (cur) break;
      }
      if (!cur) return null;
      for (let i = 1; i < parts.length; i++) {
        const seg = parts[i];
        if (cur.typeScope) { const m = cur.typeScope; return i === parts.length - 1 ? { funcs: m.methods.get(seg) || [], var: m.fields.get(seg)?.isStatic ? m.fields.get(seg) : null, enumVal: m.enumVals?.get(seg), enumTid: cur.tid } : null; }
        if (cur.namespaces.has(seg)) { cur = cur.namespaces.get(seg); continue; }
        if (i === parts.length - 1) return { type: cur.types.get(seg), funcs: cur.funcs.get(seg) || [], var: cur.vars.get(seg), tpls: cur.tpls.get(seg) || [] };
        if (cur.types.has(seg)) { const tid = cur.types.get(seg); cur = { typeScope: this.typeMeta.get(baseT(tid)), tid }; continue; }
        return null;
      }
      return { ns: cur };
    }

    isDerived(dTid, bTid) { const m = this.typeMeta.get(baseT(dTid)), tgt = baseT(bTid); return m ? m.bases.some(b => baseT(b.tid) === tgt || this.isDerived(b.tid, tgt)) : false; }
    getFnById(id) { return id < 0 ? this.nativeFuncsById.get(id) : this.funcs[id]; }

    rankArg(arg, pTid) {
      let aTid = arg.tid; if (isArr(aTid) && !isRef(pTid)) aTid = 'P' + aTid.slice(aTid.indexOf('_') + 1);
      if (isRef(pTid)) {
        const pIn = pTid.slice(1), pB = stripK(pIn), aB = baseT(aTid);
        if (pTid[0] === 'R') {
          if (!isConst(pIn) && (arg.cat !== 1 || isConst(stripRef(aTid)))) return 99;
          if (aB === pB) return 0; if (isClass(aB) && isClass(pB) && this.isDerived(aB, pB)) return 2;
          if (isConst(pIn)) return this.rankArg({ tid: aTid, cat: 0, isZero: arg.isZero }, pB);
          return 99;
        }
        if (pTid[0] === 'O') { if (arg.cat === 1) return 99; if (aB === pB) return 0; if (isClass(aB) && isClass(pB) && this.isDerived(aB, pB)) return 2; return this.rankArg({ tid: aTid, cat: 0, isZero: arg.isZero }, pB); }
      }
      const aB = baseT(aTid), pB = baseT(pTid);
      if (aB === pB || pB === 'z') return 0;
      if (isPtr(aB) && isPtr(pB)) {
        const ad = deref(aB), pd = deref(pB);
        if (stripK(ad) === stripK(pd)) return (isConst(ad) && !isConst(pd)) ? 99 : 0;
        if (stripK(pd) === 'v' && (!isConst(ad) || isConst(pd))) return 2;
        if (isClass(ad) && isClass(pd) && this.isDerived(ad, pd)) return 2;
        return 99;
      }
      if ((aB === 'n' || arg.isZero) && isPtr(pB)) return 2;
      if ('bcahst'.includes(aB) && pB === 'i') return 1; if (aB === 'f' && pB === 'd') return 1;
      if (isNum(aB) && isNum(pB)) return 2; if (isPtr(aB) && pB === 'b') return 2;
      if (isClass(pB)) { const m = this.typeMeta.get(pB); if (m?.ctors.some(cid => { const fn = this.getFnById(cid); return fn && fn.params.length === 1 && this.rankArg(arg, fn.params[0]) < 3; })) return 3; }
      return 99;
    }

    resolveOverload(cands, args, name = '') {
      let best = null, bestR = null, tie = false;
      for (const fn of cands) {
        if (fn.isDeleted) continue;
        const pCount = fn.params.length, minA = fn.minArgs ?? pCount;
        if ((!fn.variadic && args.length > pCount) || args.length < minA) continue;
        const ranks = []; let ok = true;
        for (let i = 0; i < args.length; i++) { const pt = i < pCount ? fn.params[i] : '...', r = pt === '...' ? 4 : this.rankArg(args[i], pt); if (r >= 99) { ok = false; break; } ranks.push(r); }
        if (!ok) continue;
        if (!best) { best = fn; bestR = ranks; tie = false; continue; }
        let better = false, worse = false;
        for (let i = 0; i < ranks.length; i++) { if (ranks[i] < bestR[i]) better = true; else if (ranks[i] > bestR[i]) worse = true; }
        if (better && !worse) { best = fn; bestR = ranks; tie = false; } else if ((!better && !worse) || (better && worse)) tie = true;
      }
      if (!best) this.err(`No matching function for call to '${name}(${args.map(a => formatType(a.tid)).join(', ')})'`);
      if (tie) this.err(`Ambiguous call to '${name}'`);
      return best;
    }

    emitCallArgs(fn, segs) {
      for (let i = 0; i < segs.length; i++) {
        const seg = segs[i], pt = i < fn.params.length ? fn.params[i] : '...', r = seg.res;
        this.appendSegment(seg);
        if (pt === '...') { if (r.cat !== 0 && !isClass(r.tid)) this.emit('LOAD', baseT(r.tid)); continue; }
        if (isRef(pt)) {
          const pB = baseT(pt);
          if (r.cat !== 1) {
            if (pB === 'Cstd::string' && isPtr(r.tid) && stripK(deref(r.tid)) === 'c') {
              const tO = this.allocLocal(pB), cc = this.typeMeta.get(pB).ctors.find(id => this.getFnById(id).params[0] === 'PKc');
              this.emit('LEA', 1, tO); this.emit('STK', 2); this.emit('CALL', cc, 2); this.emit('LEA', 1, tO);
            } else if (!isClass(pB) || this.typeMeta.get(pB)?.isNativeHandle) {
              const tO = this.allocLocal(pB); this.emitCast(r.tid, pB); this.emit('LEA', 1, tO); this.emit('STK', 2); this.emit('STORE', pB);
            }
          }
        } else {
          if (r.cat !== 0 && (!isClass(r.tid) || this.typeMeta.get(baseT(r.tid))?.isNativeHandle) && !isArr(r.tid)) this.emit('LOAD', baseT(r.tid));
          if (baseT(pt) === 'Cstd::string' && isPtr(r.tid) && stripK(deref(r.tid)) === 'c') {
            const tO = this.allocLocal('Cstd::string'), cc = this.typeMeta.get('Cstd::string').ctors.find(id => this.getFnById(id).params[0] === 'PKc');
            this.emit('LEA', 1, tO); this.emit('STK', 2); this.emit('CALL', cc, 2); this.emit('LEA', 1, tO);
          } else this.emitCast(r.tid, pt);
        }
      }
      if (fn.defSpans && segs.length < fn.params.length) {
        const sv = this.p;
        for (let i = segs.length; i < fn.params.length; i++) { const sp = fn.defSpans[i]; if (!sp) break; this.p = sp[0]; const dr = this.rval(this.expr(2)); this.emitCast(dr.tid, fn.params[i]); }
        this.p = sv;
      }
    }

    isTypeStart() {
      const t = this.peek(); if (t[0] !== 'I') return false;
      if (['const', 'constexpr', 'consteval', 'static', 'inline', 'virtual', 'unsigned', 'signed', 'long', 'short', 'void', 'bool', 'char', 'int', 'float', 'double', 'auto', 'struct', 'class', 'union', 'enum', 'typename'].includes(t[1])) return true;
      if (this.peek(1)[1] === '::') {
        const parts = []; let k = 0; while (this.peek(k)[0] === 'I' && this.peek(k + 1)[1] === '::') { parts.push(this.peek(k)[1]); k += 2; }
        if (this.peek(k)[0] === 'I') parts.push(this.peek(k)[1]); return !!this.resolveQualified(parts)?.type;
      }
      return !!this.lookupType(t[1]);
    }

    parseType(allowVoid = true) {
      let isK = false, isU = false, isS = false, lCnt = 0, isSh = false, base = '';
      while (true) {
        const w = this.peek()[1];
        if (w === 'const') { this.p++; isK = true; } else if (w === 'unsigned') { this.p++; isU = true; }
        else if (w === 'signed') { this.p++; isS = true; } else if (w === 'long') { this.p++; lCnt++; }
        else if (w === 'short') { this.p++; isSh = true; } else if (w === 'typename') this.p++; else break;
      }
      const t = this.peek();
      if (t[1] === 'int') { this.p++; base = isU ? (lCnt >= 2 ? 'y' : 'j') : (lCnt >= 2 ? 'x' : 'i'); }
      else if (t[1] === 'char') { this.p++; base = isU ? 'h' : (isS ? 'a' : 'c'); }
      else if (t[1] === 'double') { this.p++; base = 'd'; } else if (t[1] === 'float') { this.p++; base = 'f'; }
      else if (t[1] === 'bool') { this.p++; base = 'b'; } else if (t[1] === 'void') { this.p++; if (!allowVoid) this.err('void not allowed'); base = 'v'; }
      else if (t[1] === 'auto') { this.p++; base = 'z'; }
      else if (t[1] === 'decltype') { this.p++; this.expect('('); base = this.captureSegment(() => this.expr()).res.tid; this.expect(')'); }
      else if (isU || isS || lCnt || isSh) base = isSh ? (isU ? 't' : 's') : lCnt >= 2 ? (isU ? 'y' : 'x') : isU ? 'j' : 'i';
      else {
        const parts = []; if (this.eat('::')) parts.push('');
        parts.push(this.expect('I')[1]); while (this.eat('::')) parts.push(this.expect('I')[1]);
        const full = parts.join('::');
        if (this.peek()[1] === '<') base = this.instantiateClassTpl(full, this.parseTemplateArgs());
        else { const r = this.lookupType(full); if (!r) this.err(`Unknown type '${full}'`); base = r; }
      }
      if (this.eat('const')) isK = true;
      let tid = (isK && !isConst(base)) ? 'K' + base : base;
      while (true) { if (this.eat('*')) { tid = 'P' + tid; if (this.eat('const')) tid = 'K' + tid; } else if (this.eat('&&')) tid = 'O' + tid; else if (this.eat('&')) tid = 'R' + tid; else break; }
      return tid;
    }

    parseTemplateArgs() {
      this.expect('<'); const args = [];
      while (this.peek()[1] !== '>' && this.peek()[1] !== '>>') {
        if (this.isTypeStart()) args.push({ isType: true, tid: this.parseType() });
        else { const v = this.evalConstExpr(() => this.expr(2)); args.push({ isType: false, val: v.val, tid: v.tid }); }
        if (!this.eat(',')) break;
      }
      if (this.peek()[1] === '>>') this.T[this.p] = ['O', '>', this.peek()[2], this.peek()[3]]; else this.expect('>');
      return args;
    }

    snapshotState() { return { bcLen: this.bc.length, funcsLen: this.funcs.length, staticPtr: this.staticPtr, roLen: this.roBytes.length }; }
    restoreState(s) { this.bc.length = s.bcLen; this.lineMap.length = s.bcLen; this.funcs.length = s.funcsLen; this.staticPtr = s.staticPtr; this.roBytes.length = s.roLen; }

    evalConstExpr(fnP) {
      const snap = this.snapshotState(), startPc = this.bc.length, oldFn = this.curFn; this.curFn = { id: -1, localsSize: 0 };
      const r = this.rval(fnP()); this.emit('RET', 1, 0); const miniBc = this.bc.slice(startPc); this.curFn = oldFn; this.restoreState(snap);
      if (r.ce) return { val: r.val, tid: r.tid };
      return { val: new VM({ bc: miniBc, lineMap: [], funcs: this.funcs, nativeMap: this.nativeMap, typeMeta: this.typeMeta, roBytes: this.roBytes, staticBase: this.staticBase }, this.opts).runMini(0), tid: r.tid };
    }

    compileTU() {
      while (this.peek()[0] !== 'E') this.compileTopDecl();
      const mainC = this.rootScope.funcs.get('main'); if (!mainC?.length) this.err("Undefined reference to 'main'");
      const mainFn = mainC[0], initFn = this.regFunc('__init', '__init', [], 'v', false);
      initFn.pc = this.bc.length; this.curFn = initFn;
      for (const g of this.globalInits) { this.p = g.span[0]; this.emit('LEA', 0, g.addr); const r = this.rval(this.expr(2)); this.emitCast(r.tid, g.tid); this.emit('STORE', g.tid); this.emit('STK', 1); }
      this.emit('RET', 0, 0); this.curFn = null;
      return { bc: this.bc, lineMap: this.lineMap, funcs: this.funcs, nativeMap: this.nativeMap, typeMeta: this.typeMeta, roBytes: this.roBytes, staticBase: this.staticBase, staticEnd: this.staticPtr, initFn, mainFn, _streamAddrs: this.streamInitAddrs };
    }

    compileTopDecl() {
      if (this.eat(';')) return;
      const w = this.peek()[1];
      if (w === 'using') return this.parseUsing(); if (w === 'namespace') return this.parseNamespace();
      if (w === 'template') return this.parseTemplateDecl(); if (w === 'concept') return this.parseConceptDecl();
      if (w === 'static_assert') return this.parseStaticAssert();
      if (['struct', 'class', 'union'].includes(w) && ['{', ':', ';'].includes(this.peek(2)[1])) return this.parseClassDecl();
      if (w === 'enum') return this.parseEnumDecl();
      this.parseDeclOrFunc(true);
    }

    parseUsing() {
      this.expect('using');
      if (this.eat('namespace')) { const pts = [this.expect('I')[1]]; while (this.eat('::')) pts.push(this.expect('I')[1]); const ns = this.resolveQualified(pts); if (ns?.ns) this.scope.usings.push(ns.ns); this.expect(';'); return; }
      const alias = this.expect('I')[1]; this.expect('='); this.scope.types.set(alias, this.parseType()); this.expect(';');
    }

    parseNamespace() {
      this.expect('namespace'); const name = this.expect('I')[1]; this.expect('{');
      let ns = this.scope.namespaces.get(name); if (!ns) { ns = this.newScope(this.scope, 'ns', name); this.scope.namespaces.set(name, ns); }
      const prev = this.scope; this.scope = ns; while (!this.eat('}') && this.peek()[0] !== 'E') this.compileTopDecl(); this.scope = prev;
    }

    parseEnumDecl() {
      this.expect('enum'); const isCls = this.eat('class') || this.eat('struct'), name = this.expect('I')[1], tid = 'C' + (this.scope.ns ? this.scope.ns + '::' : '') + name;
      const meta = { kind: 'enum', name, size: 4, align: 4, fields: new Map(), bases: [], vtable: [], ctors: [], dtor: 0, methods: new Map(), convOps: new Map(), enumVals: new Map() };
      this.typeMeta.set(tid, meta); this.scope.types.set(name, tid);
      if (this.eat('{')) { let nv = 0; while (!this.eat('}') && this.peek()[0] !== 'E') { const id = this.expect('I')[1]; if (this.eat('=')) nv = Number(this.evalConstExpr(() => this.expr(2)).val); meta.enumVals.set(id, nv); if (!isCls) this.scope.vars.set(id, { mode: -1, tid: 'i', ce: true, ceVal: nv }); nv++; this.eat(','); } }
      this.eat(';');
    }

    parseClassDecl(tplSpecArgs = null, tplNameOverride = null) {
      const kind = this.next()[1], name = tplNameOverride || this.expect('I')[1], tid = 'C' + (this.scope.ns ? this.scope.ns + '::' : '') + name;
      if (this.eat(';')) { if (!this.typeMeta.has(tid)) { this.typeMeta.set(tid, { kind, name, size: 0, align: 1, fields: new Map(), fieldList: [], bases: [], vtable: [], ctors: [], dtor: 0, methods: new Map(), convOps: new Map() }); this.scope.types.set(name, tid); } return tid; }
      const meta = { kind, name, size: 0, align: 1, fields: new Map(), fieldList: [], bases: [], vtable: [], ctors: [], dtor: 0, methods: new Map(), convOps: new Map() };
      this.typeMeta.set(tid, meta); this.scope.types.set(name, tid);
      let hasVt = false;
      if (this.eat(':')) {
        do {
          let access = kind === 'class' ? 'private' : 'public'; if (['public', 'protected', 'private'].includes(this.peek()[1])) access = this.next()[1];
          const bTid = this.parseType(), bm = this.typeMeta.get(baseT(bTid)); if (!bm) this.err(`Incomplete base '${formatType(bTid)}'`);
          const off = alignUp(meta.size, bm.align); meta.bases.push({ tid: bTid, off, access });
          if (bm.vtable.length) { hasVt = true; if (!meta.vtable.length) meta.vtable = [...bm.vtable]; }
          for (const [fn, fi] of bm.fields) meta.fields.set(fn, { ...fi, off: fi.off + off });
          for (const [mn, ml] of bm.methods) { if (!meta.methods.has(mn)) meta.methods.set(mn, []); meta.methods.get(mn).push(...ml); }
          meta.size = off + bm.size; meta.align = Math.max(meta.align, bm.align);
        } while (this.eat(','));
      }
      this.expect('{'); const clsScope = this.newScope(this.scope, 'class', name); clsScope.types.set(name, tid);
      const prevScope = this.scope; this.scope = clsScope; let access = kind === 'class' ? 'private' : 'public'; const pending = [];
      while (this.peek()[1] !== '}' && this.peek()[0] !== 'E') {
        if (this.eat(';')) continue;
        if (['public', 'private', 'protected'].includes(this.peek()[1]) && this.peek(1)[1] === ':') { access = this.next()[1]; this.next(); continue; }
        if (this.eat('friend')) { while (!this.eat(';') && this.peek()[0] !== 'E') this.p++; continue; }
        let isVirt = false, isStat = false;
        while (true) { const w = this.peek()[1]; if (w === 'virtual') { this.p++; isVirt = true; hasVt = true; } else if (w === 'static') { this.p++; isStat = true; } else if (['explicit', 'inline', 'constexpr'].includes(w)) this.p++; else break; }
        if (this.peek()[1] === '~' && this.peek(1)[1] === name) {
          this.p += 2; this.expect('('); this.expect(')'); while (['override', 'noexcept'].includes(this.peek()[1])) this.p++;
          const bs = this.skipOrReadBody(), df = this.regFunc(`~${name}`, `${tid}Dtor`, [], 'v', false); df.clsTid = tid; df.isDtor = true; meta.dtor = df.id;
          if (bs) pending.push({ fn: df, span: bs, isDtor: true }); continue;
        }
        if (this.peek()[1] === name && this.peek(1)[1] === '(') {
          this.p++; const ps = this.parseParamList(); let il = null;
          if (this.peek()[1] === ':') { const st = this.p + 1; while (this.peek()[1] !== '{' && this.peek()[1] !== ';' && this.peek()[0] !== 'E') this.p++; il = [st, this.p]; }
          let isDel = false, isDef = false; if (this.eat('=')) { if (this.eat('delete')) isDel = true; else if (this.eat('default')) isDef = true; this.expect(';'); }
          const bs = (isDel || isDef) ? null : this.skipOrReadBody(), cf = this.regFunc(name, `${tid}Ctor_${ps.map(p => p.tid).join('_')}`, ps.map(p => p.tid), 'v', false);
          cf.paramNames = ps.map(p => p.name); cf.minArgs = ps.filter(p => !p.defSpan).length; cf.defSpans = ps.map(p => p.defSpan); cf.clsTid = tid; cf.isCtor = true; cf.isDeleted = isDel;
          meta.ctors.push(cf.id); if (bs || isDef) pending.push({ fn: cf, span: bs, initListSpan: il, isCtor: true }); continue;
        }
        const mTid = this.parseType(); let mName = this.peek()[1] === 'operator' ? this.parseOperatorName() : this.expect('I')[1];
        if (this.peek()[1] === '(') {
          const ps = this.parseParamList(), isCM = this.eat('const'); while (['override', 'final', 'noexcept'].includes(this.peek()[1])) this.p++;
          let isP = false, isD = false; if (this.eat('=')) { if (this.eat('0')) isP = true; else if (this.eat('delete')) isD = true; else this.eat('default'); this.expect(';'); }
          const bs = (isP || isD) ? null : this.skipOrReadBody(), fn = this.regFunc(mName, `${tid}::${mName}_${ps.map(p => p.tid).join('_')}`, ps.map(p => p.tid), mTid, false);
          fn.paramNames = ps.map(p => p.name); fn.minArgs = ps.filter(p => !p.defSpan).length; fn.defSpans = ps.map(p => p.defSpan); fn.clsTid = tid; fn.isMethod = true; fn.isConstMethod = isCM; fn.isDeleted = isD;
          if (!meta.methods.has(mName)) meta.methods.set(mName, []); meta.methods.get(mName).push(fn);
          if (isVirt || meta.bases.some(b => this.typeMeta.get(baseT(b.tid))?.methods.get(mName)?.some(x => x.vIdx >= 0))) {
            hasVt = true; let vIdx = meta.vtable.findIndex(vid => this.funcs[vid]?.name === mName);
            if (vIdx < 0) { vIdx = meta.vtable.length; meta.vtable.push(fn.id); } else meta.vtable[vIdx] = fn.id; fn.vIdx = vIdx;
          }
          if (bs) pending.push({ fn, span: bs });
        } else {
          do {
            if (!mName) mName = this.expect('I')[1];
            let fTid = mTid; if (this.eat('[')) { const n = Number(this.evalConstExpr(() => this.expr()).val); this.expect(']'); fTid = `A${n}_${fTid}`; }
            let initSpan = null;
            if (this.eat('=') || this.peek()[1] === '{') {
              if (this.peek()[1] !== '{') { const st = this.p; while (this.peek()[1] !== ',' && this.peek()[1] !== ';' && this.peek()[0] !== 'E') this.p++; initSpan = [st, this.p]; }
              else { const st = this.p + 1; this.skipBalanced('{', '}'); initSpan = [st, this.p - 1]; }
            }
            if (isStat) meta.fields.set(mName, { off: 0, tid: fTid, access, isStatic: true, staticAddr: this.allocStatic(this.sizeofT(fTid), this.alignofT(fTid)) });
            else {
              if (hasVt && meta.size === 0 && !meta.bases.length) { meta.size = 4; meta.align = 4; }
              const fSz = this.sizeofT(fTid), fAl = this.alignofT(fTid), off = kind !== 'union' ? alignUp(meta.size, fAl) : 0;
              meta.size = kind !== 'union' ? off + fSz : Math.max(meta.size, fSz); meta.align = Math.max(meta.align, fAl);
              const fObj = { name: mName, off, tid: fTid, access, initSpan }; meta.fields.set(mName, fObj); meta.fieldList.push(fObj);
            }
            mName = '';
          } while (this.eat(',')); this.expect(';');
        }
      }
      this.expect('}'); this.eat(';');
      if (hasVt && meta.size === 0) { meta.size = 4; meta.align = 4; }
      meta.size = Math.max(1, alignUp(meta.size, meta.align));
      if (meta.vtable.length) {
        meta.vtableAddr = this.allocStatic(meta.vtable.length * 4, 4);
        for (let i = 0; i < meta.vtable.length; i++) { const id = meta.vtable[i], o = (meta.vtableAddr - this.staticBase) + i * 4; this.roBytes[o] = id & 0xff; this.roBytes[o + 1] = (id >> 8) & 0xff; this.roBytes[o + 2] = (id >> 16) & 0xff; this.roBytes[o + 3] = (id >> 24) & 0xff; }
      }
      if (!meta.ctors.length) { const dc = this.regFunc(name, `${tid}Ctor_def`, [], 'v', false); dc.clsTid = tid; dc.isCtor = true; meta.ctors.push(dc.id); pending.push({ fn: dc, span: null, isCtor: true }); }
      const endPos = this.p; for (const pm of pending) this.compileMethodBody(pm, tid, meta);
      this.p = endPos; this.scope = prevScope; return tid;
    }

    compileMethodBody(pm, clsTid, meta) {
      const fn = pm.fn; fn.pc = this.bc.length; const prevFn = this.curFn, prevScope = this.scope;
      this.curFn = fn; this.scope = this.newScope(prevScope, 'fn');
      const thisOff = this.allocLocal('P' + clsTid); this.scope.vars.set('this', { mode: 1, off: thisOff, tid: 'P' + clsTid });
      for (const [fnm, fo] of meta.fields) this.scope.vars.set(fnm, fo.isStatic ? { mode: 0, off: fo.staticAddr, tid: fo.tid } : { mode: 2, off: fo.off, tid: fo.tid, thisOff });
      if (fn.paramNames) for (let i = 0; i < fn.params.length; i++) { const pt = fn.params[i], off = this.allocLocal(isRef(pt) ? 'j' : pt); this.scope.vars.set(fn.paramNames[i] || `__p${i}`, { mode: 1, off, tid: pt, isRefVar: isRef(pt) }); }
      if (pm.isCtor) {
        if (meta.vtableAddr) { this.emit('LEA', 1, thisOff); this.emit('LOAD', 'j'); this.emit('LIT', meta.vtableAddr, 'j'); this.emit('STORE', 'j'); this.emit('STK', 1); }
        const inited = new Set();
        if (pm.initListSpan) {
          this.p = pm.initListSpan[0];
          while (this.p < pm.initListSpan[1]) {
            const mName = this.expect('I')[1], isBr = this.peek()[1] === '{'; this.next(); const fObj = meta.fields.get(mName);
            if (fObj) {
              inited.add(mName); this.emit('LEA', 1, thisOff); this.emit('LOAD', 'j'); if (fObj.off) this.emit('LEA', 2, fObj.off);
              const arg = this.rval(this.expr(2)); this.emitCast(arg.tid, fObj.tid); this.emit('STORE', fObj.tid); this.emit('STK', 1);
            } else {
              const bMeta = meta.bases.find(b => this.typeMeta.get(baseT(b.tid))?.name === mName);
              if (bMeta) {
                const segs = []; while (this.peek()[1] !== ')' && this.peek()[1] !== '}' && this.peek()[0] !== 'E') { segs.push(this.captureSegment(() => this.expr(2))); if (!this.eat(',')) break; }
                const bm = this.typeMeta.get(baseT(bMeta.tid)), ctorFn = this.resolveOverload(bm.ctors.map(id => this.getFnById(id)), segs.map(s => s.res), mName);
                this.emit('LEA', 1, thisOff); this.emit('LOAD', 'j'); if (bMeta.off) this.emit('LEA', 2, bMeta.off);
                this.emitCallArgs(ctorFn, segs); this.emit('CALL', ctorFn.id, Math.max(segs.length, ctorFn.params.length) + 1);
              }
            }
            this.expect(isBr ? '}' : ')'); this.eat(',');
          }
        }
        for (const fObj of meta.fieldList) {
          if (!inited.has(fObj.name)) {
            if (fObj.initSpan) { this.p = fObj.initSpan[0]; this.emit('LEA', 1, thisOff); this.emit('LOAD', 'j'); if (fObj.off) this.emit('LEA', 2, fObj.off); const r = this.rval(this.expr()); this.emitCast(r.tid, fObj.tid); this.emit('STORE', fObj.tid); this.emit('STK', 1); }
            else if (isClass(fObj.tid)) { const fm = this.typeMeta.get(baseT(fObj.tid)); if (fm?.ctors.length) { try { const dc = this.resolveOverload(fm.ctors.map(id => this.getFnById(id)), [], fm.name); this.emit('LEA', 1, thisOff); this.emit('LOAD', 'j'); if (fObj.off) this.emit('LEA', 2, fObj.off); this.emit('CALL', dc.id, 1); } catch {} } }
          }
        }
      }
      if (pm.span) { this.p = pm.span[0]; this.compileBlock(false); }
      if (pm.isDtor) for (let i = meta.fieldList.length - 1; i >= 0; i--) { const f = meta.fieldList[i], fm = this.typeMeta.get(baseT(f.tid)); if (fm?.dtor) { this.emit('LEA', 1, thisOff); this.emit('LOAD', 'j'); if (f.off) this.emit('LEA', 2, f.off); this.emit('CALL', fm.dtor, 1); } }
      this.emit('RET', 0, 0); this.curFn = prevFn; this.scope = prevScope;
    }

    skipOrReadBody() { if (this.eat(';')) return null; const st = this.p; this.expect('{'); this.skipBalanced('{', '}'); return [st, this.p]; }
    skipBalanced(o, c) { let d = 1; while (this.peek()[0] !== 'E' && d > 0) { const w = this.next()[1]; if (w === o) d++; else if (w === c) d--; } }
    parseOperatorName() { this.expect('operator'); const t = this.next(); if (t[1] === '(' && this.peek()[1] === ')') { this.next(); return 'operator()'; } if (t[1] === '[' && this.peek()[1] === ']') { this.next(); return 'operator[]'; } return 'operator' + t[1]; }
    parseParamList() {
      this.expect('('); const ps = [];
      while (this.peek()[1] !== ')' && this.peek()[0] !== 'E') {
        if (this.eat('...')) { ps.push({ tid: '...', name: '', variadic: true }); break; }
        const tid = this.parseType(); if (tid === 'v' && this.peek()[1] === ')') break;
        const name = this.peek()[0] === 'I' ? this.next()[1] : ''; if (this.eat('[')) this.skipBalanced('[', ']');
        let defSpan = null;
        if (this.eat('=')) { const st = this.p; let d = 0; while (this.peek()[0] !== 'E' && (d > 0 || (this.peek()[1] !== ',' && this.peek()[1] !== ')'))) { const w = this.next()[1]; if (w === '(' || w === '{' || w === '<') d++; else if (w === ')' || w === '}' || w === '>') d--; } defSpan = [st, this.p]; }
        ps.push({ tid, name, defSpan }); if (!this.eat(',')) break;
      }
      this.expect(')'); return ps;
    }
    regFunc(name, mangled, params, ret, isNative, nativeFn = null) {
      const id = isNative ? -(this.funcs.length + this.nativeMap.size + 1) : this.funcs.length;
      const fn = { id, name, mangled, pc: 0, params, ret, localsSize: 0, isNative, fn: nativeFn, minArgs: params.length, variadic: false };
      if (isNative) { this.nativeMap.set(id, nativeFn); this.nativeFuncsById.set(id, fn); } else this.funcs.push(fn); return fn;
    }

    parseDeclOrFunc(isGlobal) {
      let isStatic = false, isConstExpr = false;
      while (true) { const w = this.peek()[1]; if (w === 'static') { this.p++; isStatic = true; } else if (w === 'constexpr' || w === 'consteval') { this.p++; isConstExpr = true; } else if (w === 'inline') this.p++; else break; }
      const baseTid = this.parseType();
      if (this.peek()[1] === '[' && baseT(baseTid) === 'z') {
        this.next(); const names = []; while (!this.eat(']')) { names.push(this.expect('I')[1]); this.eat(','); }
        this.expect('='); const r = this.expr(), meta = this.typeMeta.get(baseT(r.tid)); if (!meta) this.err('Structured binding requires tuple/pair/struct');
        const tmpOff = this.allocLocal(r.tid); this.emit('LEA', 1, tmpOff); this.emit('STK', 2); this.emit('STORE', r.cat === 0 ? r.tid : 'j'); this.emit('STK', 1);
        let idx = 0; for (const [, f] of meta.fields) { if (idx >= names.length) break; const vOff = this.allocLocal(f.tid); this.emit('LEA', 1, vOff); this.emit('LEA', 1, tmpOff); if (r.cat !== 0) this.emit('LOAD', 'j'); if (f.off) this.emit('LEA', 2, f.off); this.emit('LOAD', f.tid); this.emit('STORE', f.tid); this.emit('STK', 1); this.scope.vars.set(names[idx++], { mode: 1, off: vOff, tid: f.tid }); }
        this.expect(';'); return;
      }
      if (this.peek()[1] === '(' && this.peek(1)[1] === '*') {
        this.p += 2; const fpName = this.expect('I')[1]; this.expect(')');
        const ps = this.parseParamList(), fpTid = 'P' + encodeFnSig(baseTid, ps.map(p => p.tid)), off = isGlobal ? this.allocStatic(4, 4) : this.allocLocal(fpTid);
        this.scope.vars.set(fpName, { mode: isGlobal ? 0 : 1, off, tid: fpTid });
        if (this.eat('=')) { if (isGlobal) { const st = this.p; while (this.peek()[1] !== ';' && this.peek()[0] !== 'E') this.p++; this.globalInits.push({ span: [st, this.p], addr: off, tid: fpTid }); } else { this.emit('LEA', 1, off); this.rval(this.expr()); this.emit('STORE', fpTid); this.emit('STK', 1); } }
        this.expect(';'); return;
      }
      let name = this.peek()[1] === 'operator' ? this.parseOperatorName() : this.expect('I')[1];
      if (this.peek()[1] === '(' && isGlobal) {
        const ps = this.parseParamList(), retTid = this.eat('->') ? this.parseType() : baseTid, bs = this.skipOrReadBody();
        const pTids = ps.filter(p => !p.variadic).map(p => p.tid), mangled = `${name}_${pTids.join('_')}`;
        if (!this.scope.funcs.has(name)) this.scope.funcs.set(name, []);
        let fn = this.scope.funcs.get(name).find(f => f.mangled === mangled);
        if (!fn) { fn = this.regFunc(name, mangled, pTids, retTid, false); fn.paramNames = ps.map(p => p.name); fn.minArgs = ps.filter(p => !p.variadic && !p.defSpan).length; fn.defSpans = ps.map(p => p.defSpan); fn.variadic = ps.some(p => p.variadic); fn.isConstExpr = isConstExpr; this.scope.funcs.get(name).push(fn); }
        if (bs) { const ep = this.p; this.compileFunctionBody(fn, bs); this.p = ep; } return;
      }
      do {
        if (!name) name = this.expect('I')[1];
        let vTid = baseTid, dims = []; while (this.eat('[')) { if (this.eat(']')) dims.push(-1); else { dims.push(Number(this.evalConstExpr(() => this.expr()).val)); this.expect(']'); } }
        for (let i = dims.length - 1; i >= 0; i--) vTid = `A${dims[i]}_${vTid}`;
        const hasEq = this.eat('='), hasBr = !hasEq && this.peek()[1] === '{', hasPar = !hasEq && !hasBr && this.peek()[1] === '(';
        if (isArr(vTid) && arrLen(vTid) < 0 && (hasEq || hasBr)) {
          if (this.peek()[1] === '{') { const sn = this.p; this.next(); let c = 0; while (this.peek()[1] !== '}' && this.peek()[0] !== 'E') { c++; let d = 0; while (this.peek()[0] !== 'E' && (d > 0 || (this.peek()[1] !== ',' && this.peek()[1] !== '}'))) { const w = this.next()[1]; if (w === '{' || w === '(') d++; else if (w === '}' || w === ')') d--; } this.eat(','); } this.p = sn; vTid = `A${c}_${vTid.slice(vTid.indexOf('_') + 1)}`; }
          else if (this.peek()[0] === 'S') vTid = `A${this.peek()[1].length + 1}_c`;
        }
        if (isRef(vTid) && !hasEq && !hasBr && !hasPar) this.err(`Reference '${name}' requires initializer`);
        const slotTid = isRef(vTid) ? 'j' : vTid, mode = (isGlobal || isStatic) ? 0 : 1; let off = 0;
        if (hasEq || hasBr || hasPar) {
          if (isGlobal) {
            off = this.allocStatic(this.sizeofT(slotTid), this.alignofT(slotTid));
            if (isConstExpr) { const cv = this.evalConstExpr(() => this.expr(2)); this.scope.vars.set(name, { mode, off, tid: vTid, ce: true, ceVal: cv.val }); this.writeStaticConst(off, slotTid, cv.val); }
            else { const st = this.p; while (this.peek()[1] !== ',' && this.peek()[1] !== ';' && this.peek()[0] !== 'E') { if (this.peek()[1] === '{') { this.next(); this.skipBalanced('{', '}'); } else if (this.peek()[1] === '(') { this.next(); this.skipBalanced('(', ')'); } else this.p++; } this.globalInits.push({ span: [st, this.p], addr: off, tid: vTid }); this.scope.vars.set(name, { mode, off, tid: vTid }); }
          } else {
            let ceVal, isCe = false;
            if (isArr(vTid) && (this.peek()[1] === '{' || this.peek()[0] === 'S')) { off = this.allocLocal(vTid); this.initLocalArray(off, vTid); }
            else if ((hasPar || hasBr || (hasEq && this.peek()[1] === '{')) && isClass(vTid)) { off = this.allocLocal(vTid); this.initLocalClassCtor(off, vTid, hasPar ? '(' : '{'); }
            else {
              const isB = this.peek()[1] === '{'; if (isB || hasPar) this.next();
              const r = this.expr(2); if (isB) this.expect('}'); else if (hasPar) this.expect(')');
              if (baseT(vTid) === 'z') vTid = (isConst(vTid) ? 'K' : '') + (isRef(vTid) ? vTid[0] : '') + baseT(r.tid);
              off = this.allocLocal(isRef(vTid) ? 'j' : vTid); isCe = isConstExpr && r.ce; ceVal = r.val;
              if (isRef(vTid)) {
                if (vTid[0] === 'R' && !isConst(vTid.slice(1)) && (r.cat !== 1 || isConst(stripRef(r.tid)))) this.err(`Non-const lvalue ref '${formatType(vTid)}' cannot bind to temporary or const`);
                if (r.cat === 1) { this.emit('LEA', 1, off); this.emit('STK', 2); this.emit('STORE', 'j'); this.emit('STK', 1); }
                else { const tO = this.allocLocal(r.tid); this.emit('LEA', 1, tO); this.emit('STK', 2); this.emit('STORE', r.tid); this.emit('STK', 1); this.emit('LEA', 1, off); this.emit('LEA', 1, tO); this.emit('STORE', 'j'); this.emit('STK', 1); }
              } else if (isClass(vTid)) {
                const meta = this.typeMeta.get(baseT(vTid));
                if (baseT(r.tid) !== baseT(vTid)) { const rv = this.rval(r), ct = this.resolveOverload(meta.ctors.map(id => this.getFnById(id)), [{ tid: rv.tid, cat: 0 }], meta.name); this.emit('LEA', 1, off); this.emit('STK', 2); this.emit('CALL', ct.id, 2); }
                else if (meta?.copyCtor && !(r.cat === 0 && meta.isNativeHandle)) { this.emit('LEA', 1, off); this.emit('STK', 2); this.emit('CALL', meta.copyCtor.id, 2); }
                else { this.emit('LEA', 1, off); this.emit('STK', 2); this.emit('STORE', vTid); this.emit('STK', 1); }
              } else { const rv = this.rval(r); this.emitCast(rv.tid, vTid); this.emit('LEA', 1, off); this.emit('STK', 2); this.emit('STORE', vTid); this.emit('STK', 1); }
            }
            this.scope.vars.set(name, { mode: 1, off, tid: vTid, isRefVar: isRef(vTid), ce: isCe, ceVal });
            const m = this.typeMeta.get(baseT(vTid)); if (m?.dtor && !isRef(vTid)) { this.emit('LEA', 1, off); this.emit('SCOPE', 1, m.dtor); }
          }
        } else {
          off = mode === 0 ? this.allocStatic(this.sizeofT(slotTid), this.alignofT(slotTid)) : this.allocLocal(slotTid);
          this.scope.vars.set(name, { mode, off, tid: vTid });
          const m = this.typeMeta.get(baseT(vTid));
          if (m && mode === 1) {
            if (m.ctors.length) { const dc = this.resolveOverload(m.ctors.map(id => this.getFnById(id)), [], m.name); this.emit('LEA', 1, off); this.emit('CALL', dc.id, 1); }
            if (m.dtor) { this.emit('LEA', 1, off); this.emit('SCOPE', 1, m.dtor); }
          }
        }
        name = '';
      } while (this.eat(','));
      this.expect(';');
    }

    initLocalArray(off, tid) {
      const eT = tid.slice(tid.indexOf('_') + 1), eSz = this.sizeofT(eT), n = arrLen(tid);
      if (this.peek()[0] === 'S') { const s = this.next()[1]; for (let i = 0; i < n; i++) { this.emit('LEA', 1, off + i); this.emit('LIT', i < s.length ? s.charCodeAt(i) : 0, 'c'); this.emit('STORE', 'c'); this.emit('STK', 1); } return; }
      this.expect('{'); let i = 0;
      while (!this.eat('}') && this.peek()[0] !== 'E') {
        if (i >= n) this.err('Too many array initializers');
        if (isArr(eT) && this.peek()[1] === '{') this.initLocalArray(off + i * eSz, eT);
        else { this.emit('LEA', 1, off + i * eSz); const r = this.rval(this.expr(2)); this.emitCast(r.tid, eT); this.emit('STORE', eT); this.emit('STK', 1); }
        i++; this.eat(',');
      }
      for (; i < n; i++) { this.emit('LEA', 1, off + i * eSz); this.emit('LIT', 0, eT); this.emit('STORE', eT); this.emit('STK', 1); }
    }

    initLocalClassCtor(off, tid, openTok) {
      const closeTok = openTok === '{' ? '}' : ')'; this.expect(openTok); const meta = this.typeMeta.get(baseT(tid));
      if (openTok === '{' && meta.initListCtor) {
        const segs = []; while (this.peek()[1] !== closeTok && this.peek()[0] !== 'E') { segs.push(this.captureSegment(() => this.rval(this.expr(2)))); if (!this.eat(',')) break; }
        this.expect(closeTok); this.emit('LEA', 1, off);
        const sCtor = meta.elemTid === 'Cstd::string' ? this.typeMeta.get('Cstd::string').ctors.find(id => this.getFnById(id).params[0] === 'PKc') : null;
        for (const s of segs) {
          this.appendSegment(s);
          if (sCtor && isPtr(s.res.tid) && stripK(deref(s.res.tid)) === 'c') { const tO = this.allocLocal('Cstd::string'); this.emit('LEA', 1, tO); this.emit('STK', 2); this.emit('CALL', sCtor, 2); this.emit('LEA', 1, tO); this.emit('LOAD', 'j'); }
          else if (meta.elemTid) this.emitCast(s.res.tid, meta.elemTid);
        }
        this.emit('CALL', meta.initListCtor.id, segs.length + 1); return;
      }
      const segs = []; while (this.peek()[1] !== closeTok && this.peek()[0] !== 'E') { segs.push(this.captureSegment(() => this.expr(2))); if (!this.eat(',')) break; }
      this.expect(closeTok);
      if (openTok === '{' && !meta.isNativeHandle && meta.fieldList.length && segs.length <= meta.fieldList.length && meta.ctors.length <= 1) {
        for (let i = 0; i < segs.length; i++) { const f = meta.fieldList[i]; this.emit('LEA', 1, off + f.off); this.appendSegment(segs[i]); const rv = this.rval(segs[i].res); this.emitCast(rv.tid, f.tid); this.emit('STORE', f.tid); this.emit('STK', 1); }
        return;
      }
      const ct = this.resolveOverload(meta.ctors.map(id => this.getFnById(id)), segs.map(s => s.res), meta.name);
      this.emit('LEA', 1, off); this.emitCallArgs(ct, segs); this.emit('CALL', ct.id, Math.max(segs.length, ct.params.length) + 1);
    }

    writeStaticConst(addr, tid, val) {
      const off = addr - this.staticBase, buf = new ArrayBuffer(8), dv = new DataView(buf), sz = this.sizeofT(tid);
      if (tid === 'd') dv.setFloat64(0, Number(val), true); else if (tid === 'f') dv.setFloat32(0, Number(val), true);
      else if (tid === 'x') dv.setBigInt64(0, BigInt(val), true); else if (tid === 'y') dv.setBigUint64(0, BigInt(val), true);
      else if (sz === 1) dv.setInt8(0, Number(val)); else if (sz === 2) dv.setInt16(0, Number(val), true); else dv.setInt32(0, Number(val), true);
      const u8 = new Uint8Array(buf); for (let i = 0; i < sz; i++) this.roBytes[off + i] = u8[i];
    }

    compileFunctionBody(fn, span) {
      fn.pc = this.bc.length; const prevFn = this.curFn, prevScope = this.scope; this.curFn = fn; this.scope = this.newScope(prevScope, 'fn'); this.labels.clear(); this.pendingGotos = [];
      for (let i = 0; i < fn.params.length; i++) { const pt = fn.params[i], off = this.allocLocal(isRef(pt) ? 'j' : pt); this.scope.vars.set(fn.paramNames[i] || `__p${i}`, { mode: 1, off, tid: pt, isRefVar: isRef(pt) }); }
      this.p = span[0]; this.compileBlock(false);
      for (const g of this.pendingGotos) { const l = this.labels.get(g.name); if (!l) this.err(`Undeclared label '${g.name}'`); this.patch(g.jmpPc, l.pc); }
      if (fn.name === 'main' && fn.ret === 'i') { this.emit('LIT', 0, 'i'); this.emit('RET', 1, 0); } else this.emit('RET', 0, 0);
      this.curFn = prevFn; this.scope = prevScope;
    }

    compileBlock(newLex = true) {
      this.expect('{'); const prev = this.scope;
      if (newLex) { this.scope = this.newScope(prev, 'block'); this.scopeDepth++; this.emit('SCOPE', 0, 0); }
      while (!this.eat('}') && this.peek()[0] !== 'E') this.compileStmt();
      if (newLex) { this.emit('SCOPE', 2, 0); this.scopeDepth--; this.scope = prev; }
    }
    emitToBool(res) { const r = this.rval(res); if (isClass(r.tid)) { const m = this.typeMeta.get(baseT(r.tid)); if (m?.boolConv) this.emit('CALL', m.boolConv.id, 1); } }

    compileStmt() {
      const t = this.peek();
      if (this.eat(';')) return;
      if (t[1] === '{') return this.compileBlock(true);
      if (t[0] === 'I' && this.peek(1)[1] === ':') { this.p += 2; this.labels.set(t[1], { pc: this.bc.length, depth: this.scopeDepth }); return this.compileStmt(); }
      if (t[1] === 'using') return this.parseUsing();
      if (t[1] === 'static_assert') return this.parseStaticAssert();
      if (this.eat('if')) {
        const isC = this.eat('constexpr'); this.expect('('); this.scope = this.newScope(this.scope, 'if'); this.scopeDepth++; this.emit('SCOPE', 0, 0);
        if (this.isTypeStart()) this.parseDeclOrFunc(false);
        if (isC) { const cv = this.evalConstExpr(() => this.expr()); this.expect(')'); if (cv.val) { this.compileStmt(); if (this.eat('else')) this.skipStmt(); } else { this.skipStmt(); if (this.eat('else')) this.compileStmt(); } }
        else { this.emitToBool(this.expr()); this.expect(')'); const jz = this.emit('JZ', 0, 0); this.compileStmt(); if (this.eat('else')) { const jmp = this.emit('JMP', 0, 0); this.patch(jz, this.bc.length); this.compileStmt(); this.patch(jmp, this.bc.length); } else this.patch(jz, this.bc.length); }
        this.emit('SCOPE', 2, 0); this.scopeDepth--; this.scope = this.scope.parent; return;
      }
      if (this.eat('while')) {
        this.expect('('); const top = this.bc.length; this.emitToBool(this.expr()); this.expect(')');
        const jz = this.emit('JZ', 0, 0), lp = { breakJumps: [], contTarget: top, contJumps: [], depth: this.scopeDepth };
        this.loopStack.push(lp); this.compileStmt(); this.emit('JMP', top); const e = this.bc.length; this.patch(jz, e); for (const b of lp.breakJumps) this.patch(b, e); this.loopStack.pop(); return;
      }
      if (this.eat('do')) {
        const top = this.bc.length, lp = { breakJumps: [], contTarget: -1, contJumps: [], depth: this.scopeDepth }; this.loopStack.push(lp); this.compileStmt();
        const cPc = this.bc.length; for (const c of lp.contJumps) this.patch(c, cPc);
        this.expect('while'); this.expect('('); this.emitToBool(this.expr()); this.expect(')'); this.expect(';'); this.emit('JZ', top, 1);
        const e = this.bc.length; for (const b of lp.breakJumps) this.patch(b, e); this.loopStack.pop(); return;
      }
      if (this.eat('for')) {
        this.expect('('); this.scope = this.newScope(this.scope, 'for'); this.scopeDepth++; this.emit('SCOPE', 0, 0);
        if (this.isRangeFor()) { this.compileRangeFor(); this.emit('SCOPE', 2, 0); this.scopeDepth--; this.scope = this.scope.parent; return; }
        if (!this.eat(';')) { if (this.isTypeStart()) this.parseDeclOrFunc(false); else { this.expr(); this.emit('STK', 1); this.expect(';'); } }
        const cPc = this.bc.length; let jz = -1; if (!this.eat(';')) { this.emitToBool(this.expr()); jz = this.emit('JZ', 0, 0); this.expect(';'); }
        const stepSpan = this.peek()[1] === ')' ? null : [this.p, 0];
        if (stepSpan) { let d = 0; while (this.peek()[0] !== 'E' && (d > 0 || this.peek()[1] !== ')')) { const w = this.next()[1]; if (w === '(') d++; else if (w === ')') d--; } stepSpan[1] = this.p; }
        this.expect(')'); const lp = { breakJumps: [], contTarget: -1, contJumps: [], depth: this.scopeDepth }; this.loopStack.push(lp); this.compileStmt();
        const sPc = this.bc.length; for (const c of lp.contJumps) this.patch(c, sPc);
        if (stepSpan) { const sv = this.p; this.p = stepSpan[0]; this.expr(); this.emit('STK', 1); this.p = sv; }
        this.emit('JMP', cPc); const e = this.bc.length; if (jz >= 0) this.patch(jz, e); for (const b of lp.breakJumps) this.patch(b, e);
        this.loopStack.pop(); this.emit('SCOPE', 2, 0); this.scopeDepth--; this.scope = this.scope.parent; return;
      }
      if (this.eat('switch')) {
        this.expect('('); const cond = this.rval(this.expr()); this.expect(')'); this.expect('{');
        const tmpOff = this.allocLocal(cond.tid); this.emit('LEA', 1, tmpOff); this.emit('STK', 2); this.emit('STORE', cond.tid); this.emit('STK', 1);
        const disp = this.emit('JMP', 0, 0), cases = []; let defPc = -1;
        const lp = { breakJumps: [], contTarget: -1, contJumps: [], depth: this.scopeDepth, isSwitch: true }; this.loopStack.push(lp);
        while (!this.eat('}') && this.peek()[0] !== 'E') { if (this.eat('case')) { const cv = this.evalConstExpr(() => this.expr()); this.expect(':'); cases.push({ val: cv.val, pc: this.bc.length }); } else if (this.eat('default')) { this.expect(':'); defPc = this.bc.length; } else this.compileStmt(); }
        const aj = this.emit('JMP', 0, 0); this.patch(disp, this.bc.length);
        for (const c of cases) { this.emit('LEA', 1, tmpOff); this.emit('LOAD', cond.tid); this.emit('LIT', c.val, cond.tid); this.emit('BIN', '==', cond.tid); this.emit('JZ', c.pc, 1); }
        this.emit('JMP', defPc >= 0 ? defPc : this.bc.length); const e = this.bc.length; this.patch(aj, e); for (const b of lp.breakJumps) this.patch(b, e); this.loopStack.pop(); return;
      }
      if (this.eat('break')) { const lp = this.loopStack[this.loopStack.length - 1]; if (!lp) this.err('break not in loop'); this.emit('SCOPE', 3, lp.depth); lp.breakJumps.push(this.emit('JMP', 0, 0)); this.expect(';'); return; }
      if (this.eat('continue')) { const lp = [...this.loopStack].reverse().find(l => !l.isSwitch); if (!lp) this.err('continue not in loop'); this.emit('SCOPE', 3, lp.depth); if (lp.contTarget >= 0) this.emit('JMP', lp.contTarget); else lp.contJumps.push(this.emit('JMP', 0, 0)); this.expect(';'); return; }
      if (this.eat('goto')) { this.pendingGotos.push({ name: this.expect('I')[1], jmpPc: this.emit('JMP', 0, 0) }); this.expect(';'); return; }
      if (this.eat('return')) {
        if (this.eat(';')) { if (this.curFn.ret !== 'v' && this.curFn.name !== 'main') this.err('Non-void function must return a value'); this.emit('RET', 0, 0); }
        else { const r = this.expr(); if (isRef(this.curFn.ret)) { if (r.cat !== 1) this.err('Returning reference to temporary'); } else { const rv = this.rval(r); if (this.curFn.ret !== 'z') this.emitCast(rv.tid, this.curFn.ret); else this.curFn.ret = rv.tid; } this.expect(';'); this.emit('RET', 1, 0); }
        return;
      }
      if (this.eat('try')) {
        const tryPc = this.emit('EX', 0, 0); this.compileBlock(true); this.emit('EX', 1, 0);
        const endJmps = [this.emit('JMP', 0, 0)], handlers = [];
        while (this.eat('catch')) {
          this.expect('('); const prev = this.scope; this.scope = this.newScope(prev, 'catch'); this.scopeDepth++; this.emit('SCOPE', 0, 0);
          if (!this.eat('...')) { const cT = this.parseType(), vN = this.peek()[0] === 'I' ? this.next()[1] : '', off = this.allocLocal(isRef(cT) ? 'j' : cT); handlers.push({ tid: baseT(cT), pc: this.bc.length, off }); if (vN) this.scope.vars.set(vN, { mode: 1, off, tid: cT, isRefVar: isRef(cT) }); }
          else handlers.push({ tid: '...', pc: this.bc.length, off: -1 });
          this.expect(')'); this.compileBlock(false); this.emit('SCOPE', 2, 0); this.scopeDepth--; this.scope = prev; endJmps.push(this.emit('JMP', 0, 0));
        }
        this.patch(tryPc, handlers); const e = this.bc.length; for (const j of endJmps) this.patch(j, e); return;
      }
      if (this.isTypeStart()) return this.parseDeclOrFunc(false);
      this.expr(); this.emit('STK', 1); this.expect(';');
    }

    skipStmt() { if (this.peek()[1] === '{') { this.next(); this.skipBalanced('{', '}'); } else while (!this.eat(';') && this.peek()[0] !== 'E') this.p++; }
    isRangeFor() { const sn = this.p; let d = 0, f = false; while (this.peek()[0] !== 'E') { const w = this.next()[1]; if (w === '(' || w === '{' || w === '[') d++; else if (w === ')' || w === '}' || w === ']') { if (d === 0) break; d--; } else if (w === ';' && d === 0) break; else if (w === ':' && d === 0) { f = true; break; } } this.p = sn; return f; }

    compileRangeFor() {
      const declTid = this.parseType(), vName = this.expect('I')[1]; this.expect(':'); const rng = this.expr(); this.expect(')');
      if (isArr(rng.tid)) {
        const n = arrLen(rng.tid), eT = rng.tid.slice(rng.tid.indexOf('_') + 1), eSz = this.sizeofT(eT), bO = this.allocLocal('j'), iO = this.allocLocal('i');
        this.emit('LEA', 1, bO); this.emit('STK', 2); this.emit('STORE', 'j'); this.emit('STK', 1); this.emit('LEA', 1, iO); this.emit('LIT', 0, 'i'); this.emit('STORE', 'i'); this.emit('STK', 1);
        const rT = baseT(declTid) === 'z' ? (isConst(declTid) ? 'K' : '') + (isRef(declTid) ? declTid[0] : '') + eT : declTid, vO = this.allocLocal(isRef(rT) ? 'j' : rT);
        this.scope.vars.set(vName, { mode: 1, off: vO, tid: rT, isRefVar: isRef(rT) });
        const top = this.bc.length; this.emit('LEA', 1, iO); this.emit('LOAD', 'i'); this.emit('LIT', n, 'i'); this.emit('BIN', '<', 'i'); const jz = this.emit('JZ', 0, 0);
        this.emit('LEA', 1, vO); this.emit('LEA', 1, bO); this.emit('LOAD', 'j'); this.emit('LEA', 1, iO); this.emit('LOAD', 'i'); this.emit('LIT', eSz, 'i'); this.emit('BIN', '*', 'i'); this.emit('BIN', '+', 'j');
        if (!isRef(rT)) this.emit('LOAD', eT); this.emit('STORE', isRef(rT) ? 'j' : rT); this.emit('STK', 1);
        const lp = { breakJumps: [], contTarget: -1, contJumps: [], depth: this.scopeDepth }; this.loopStack.push(lp); this.compileStmt();
        const sPc = this.bc.length; for (const c of lp.contJumps) this.patch(c, sPc);
        this.emit('LEA', 1, iO); this.emit('UN', 'pre++', 'i'); this.emit('STK', 1); this.emit('JMP', top); const e = this.bc.length; this.patch(jz, e); for (const b of lp.breakJumps) this.patch(b, e); this.loopStack.pop(); return;
      }
      const meta = this.typeMeta.get(baseT(rng.tid)); if (!meta?.methods.has('begin')) this.err(`Type '${formatType(rng.tid)}' has no begin/end`);
      const rO = this.allocLocal('j'); this.emit('LEA', 1, rO); this.emit('STK', 2); this.emit('STORE', 'j'); this.emit('STK', 1);
      const bF = meta.methods.get('begin')[0], eF = meta.methods.get('end')[0], itT = bF.ret, itM = this.typeMeta.get(baseT(itT)), itO = this.allocLocal(itT), eO = this.allocLocal(itT);
      this.emit('LEA', 1, itO); this.emit('LEA', 1, rO); this.emit('LOAD', 'j'); this.emit('CALL', bF.id, 1); this.emit('STORE', itT); this.emit('STK', 1);
      this.emit('LEA', 1, eO); this.emit('LEA', 1, rO); this.emit('LOAD', 'j'); this.emit('CALL', eF.id, 1); this.emit('STORE', itT); this.emit('STK', 1);
      const dF = itM.methods.get('operator*')[0], eT = stripRef(dF.ret), rT = baseT(declTid) === 'z' ? (isConst(declTid) ? 'K' : '') + (isRef(declTid) ? declTid[0] : '') + eT : declTid;
      const vO = this.allocLocal(isRef(rT) ? 'j' : rT); this.scope.vars.set(vName, { mode: 1, off: vO, tid: rT, isRefVar: isRef(rT) });
      const neqF = itM.methods.get('operator!=')[0], incF = itM.methods.get('operator++')[0], top = this.bc.length;
      this.emit('LEA', 1, itO); this.emit('LEA', 1, eO); this.emit('CALL', neqF.id, 2); const jz = this.emit('JZ', 0, 0);
      this.emit('LEA', 1, vO); this.emit('LEA', 1, itO); this.emit('CALL', dF.id, 1);
      if (!isRef(rT) && isRef(dF.ret) && (!isClass(eT) || this.typeMeta.get(baseT(eT))?.isNativeHandle)) this.emit('LOAD', eT);
      this.emit('STORE', isRef(rT) ? 'j' : rT); this.emit('STK', 1);
      const lp = { breakJumps: [], contTarget: -1, contJumps: [], depth: this.scopeDepth }; this.loopStack.push(lp); this.compileStmt();
      const sPc = this.bc.length; for (const c of lp.contJumps) this.patch(c, sPc);
      this.emit('LEA', 1, itO); this.emit('CALL', incF.id, 1); this.emit('STK', 1); this.emit('JMP', top); const e = this.bc.length; this.patch(jz, e); for (const b of lp.breakJumps) this.patch(b, e); this.loopStack.pop();
    }

    parseTemplateDecl() {
      this.expect('template'); this.expect('<'); const tparams = [];
      while (this.peek()[1] !== '>' && this.peek()[1] !== '>>') {
        if (this.eat('typename') || this.eat('class')) tparams.push({ isType: true, isPack: this.eat('...'), name: this.expect('I')[1] });
        else if (this.peek()[0] === 'I' && this.peek(1)[0] === 'I') tparams.push({ isType: true, concept: this.next()[1], name: this.expect('I')[1] });
        else tparams.push({ isType: false, tid: this.parseType(), name: this.expect('I')[1] });
        if (!this.eat(',')) break;
      }
      if (this.peek()[1] === '>>') this.T[this.p] = ['O', '>', this.peek()[2], this.peek()[3]]; else this.expect('>');
      if (this.eat('requires')) while (this.peek()[1] !== '{' && !this.isTypeStart()) this.p++;
      if (['class', 'struct'].includes(this.peek()[1])) {
        const name = this.peek(1)[1], start = this.p; this.p += 2; if (this.peek()[1] === ':') while (this.peek()[1] !== '{') this.p++;
        if (this.eat('{')) this.skipBalanced('{', '}'); this.eat(';');
        if (!this.scope.tpls.has(name)) this.scope.tpls.set(name, []);
        this.scope.tpls.get(name).push({ kind: 'class', tparams, span: [start, this.p], scope: this.scope, instCache: new Map() });
      } else {
        const start = this.p; let k = this.p; while (this.T[k] && this.T[k][1] !== '(' && this.T[k][1] !== ';') k++;
        const fnName = this.T[k - 1][1]; this.p = k; this.parseParamList(); if (this.eat('->')) this.parseType(); this.skipOrReadBody();
        if (!this.scope.tpls.has(fnName)) this.scope.tpls.set(fnName, []);
        this.scope.tpls.get(fnName).push({ kind: 'fn', tparams, span: [start, this.p], scope: this.scope, instCache: new Map() });
      }
    }

    instantiateClassTpl(name, targs) {
      const clean = name.replace(/^(?:std|PPP)::/, ''), key = `C${clean}<${targs.map(a => a.isType ? a.tid : a.val).join(',')}>`;
      if (this.typeMeta.has(key)) return key;
      const factory = this.stlTemplates?.get(clean); if (factory) return factory(targs, key);
      const tpl = this.lookupTpl(clean).find(t => t.kind === 'class' && t.tparams.length === targs.length);
      if (!tpl) this.err(`No class template '${name}'`); if (++this.tplDepth > 64) this.err('Template recursion limit');
      const svP = this.p, svS = this.scope; this.scope = this.newScope(tpl.scope, 'tpl');
      for (let i = 0; i < tpl.tparams.length; i++) { if (tpl.tparams[i].isType) this.scope.types.set(tpl.tparams[i].name, targs[i].tid); else this.scope.vars.set(tpl.tparams[i].name, { mode: -1, tid: tpl.tparams[i].tid, ce: true, ceVal: targs[i].val }); }
      this.p = tpl.span[0]; const inst = this.parseClassDecl(targs, `${clean}<${targs.map(a => a.isType ? a.tid : a.val).join(',')}>`);
      this.p = svP; this.scope = svS; this.tplDepth--; return inst;
    }

    instantiateFnTpl(name, expT, callArgs) {
      const clean = name.replace(/^(?:std|PPP)::/, '');
      if (this.stlFnTemplates?.has(clean)) return this.stlFnTemplates.get(clean)(expT, callArgs);
      const tpls = this.lookupTpl(clean);
      for (const tpl of tpls) {
        if (tpl.kind !== 'fn') continue; if (++this.tplDepth > 64) this.err('Template recursion limit');
        const svP = this.p, svS = this.scope;
        try {
          this.scope = this.newScope(tpl.scope, 'tplfn');
          for (let i = 0; i < tpl.tparams.length; i++) {
            const tp = tpl.tparams[i];
            if (i < expT.length) { if (tp.isType) this.scope.types.set(tp.name, expT[i].tid); else this.scope.vars.set(tp.name, { mode: -1, tid: tp.tid, ce: true, ceVal: expT[i].val }); }
            else if (tp.isType && callArgs[i]) this.scope.types.set(tp.name, baseT(callArgs[i].tid));
          }
          const cKey = tpl.tparams.map(tp => this.scope.types.get(tp.name) || this.scope.vars.get(tp.name)?.ceVal).join(',');
          if (tpl.instCache.has(cKey)) { this.tplDepth--; this.p = svP; this.scope = svS; return tpl.instCache.get(cKey); }
          this.p = tpl.span[0]; const retTid = this.parseType(); this.expect('I');
          const ps = this.parseParamList(), fRet = this.eat('->') ? this.parseType() : retTid, bs = this.skipOrReadBody();
          const fn = this.regFunc(clean, `${clean}<${cKey}>`, ps.map(p => p.tid), fRet, false);
          fn.paramNames = ps.map(p => p.name); fn.minArgs = ps.filter(p => !p.defSpan).length; fn.defSpans = ps.map(p => p.defSpan);
          tpl.instCache.set(cKey, fn); if (bs) this.compileFunctionBody(fn, bs);
          this.tplDepth--; this.p = svP; this.scope = svS; return fn;
        } catch (e) { this.tplDepth--; this.p = svP; this.scope = svS; if (tpl === tpls[tpls.length - 1]) throw e; }
      }
      this.err(`No matching template function '${name}'`);
    }

    parseConceptDecl() { this.expect('concept'); const nm = this.expect('I')[1]; this.expect('='); const st = this.p; while (!this.eat(';') && this.peek()[0] !== 'E') this.p++; this.scope.concepts.set(nm, { span: [st, this.p - 1] }); }
    parseStaticAssert() { this.expect('static_assert'); this.expect('('); const cv = this.evalConstExpr(() => this.expr(2)); let msg = 'static_assert failed'; if (this.eat(',')) msg = this.expect('S')[1]; this.expect(')'); this.expect(';'); if (!cv.val) this.err(`static_assert failed: ${msg}`); }

    // Expressions
    rval(res) {
      if (res.cat !== 0) {
        if (isArr(res.tid)) return { tid: 'P' + res.tid.slice(res.tid.indexOf('_') + 1), cat: 0 };
        if (isClass(res.tid) && !this.typeMeta.get(baseT(res.tid))?.isNativeHandle) return { tid: stripRef(res.tid), cat: 0 };
        this.emit('LOAD', stripRef(res.tid)); return { tid: baseT(res.tid), cat: 0, ce: res.ce, val: res.val };
      }
      return res;
    }
    emitCast(f, t) { f = baseT(f); t = baseT(t); if (f !== t && t !== 'v' && t !== 'z' && !(isPtr(f) && isPtr(t)) && isNum(f) && isNum(t)) this.emit('UN', `cast:${t}`, f); }

    expr(minBp = 0) {
      let left = this.prefix();
      while (true) {
        const opTok = this.peek(), op = opTok[1]; if (opTok[0] === 'E') break;
        if (minBp <= 19) {
          if (op === '++' || op === '--') { this.p++; if (left.cat !== 1) this.err('Not assignable'); if (isConst(stripRef(left.tid))) this.err('Cannot modify const'); this.emit('UN', `post${op}`, baseT(left.tid)); left = { tid: baseT(left.tid), cat: 0 }; continue; }
          if (op === '[') {
            this.p++;
            if (isClass(left.tid)) { const ops = this.typeMeta.get(baseT(left.tid))?.methods.get('operator[]'); if (ops) { const seg = this.captureSegment(() => this.expr()); this.expect(']'); const fn = this.resolveOverload(ops, [seg.res], 'operator[]'); this.emitCallArgs(fn, [seg]); this.emit('CALL', fn.id, 2); left = { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 }; continue; } }
            if (!isArr(left.tid) && left.cat === 1) this.emit('LOAD', 'j');
            this.rval(this.expr()); this.expect(']');
            const eT = deref(left.tid); if (!eT) this.err('Not array/pointer');
            const eSz = this.sizeofT(eT); if (eSz !== 1) { this.emit('LIT', eSz, 'i'); this.emit('BIN', '*', 'i'); }
            this.emit('BIN', '+', 'j'); left = { tid: eT, cat: 1 }; continue;
          }
          if (op === '.' || op === '->') {
            this.p++;
            if (op === '->') { if (isClass(left.tid)) { const ar = this.typeMeta.get(baseT(left.tid))?.methods.get('operator->')?.[0]; if (ar) { this.emit('CALL', ar.id, 1); left = { tid: ar.ret, cat: 0 }; } } else if (left.cat === 1) this.emit('LOAD', 'j'); }
            const mName = this.peek()[1] === 'operator' ? this.parseOperatorName() : this.expect('I')[1];
            const clsTid = op === '->' ? deref(left.tid) : left.tid, meta = this.typeMeta.get(baseT(clsTid)); if (!meta) this.err(`Member base '${formatType(clsTid)}' is not a class`);
            if (this.peek()[1] === '(') {
              this.next(); const segs = []; if (this.peek()[1] !== ')') do { segs.push(this.captureSegment(() => this.expr(2))); } while (this.eat(',')); this.expect(')');
              const cands = meta.methods.get(mName); if (!cands) this.err(`No member '${mName}' in '${meta.name}'`);
              const fn = this.resolveOverload(cands, segs.map(s => s.res), `${meta.name}::${mName}`); this.emitCallArgs(fn, segs);
              const argc = Math.max(segs.length, fn.params.length) + 1; if (fn.vIdx >= 0) this.emit('VCALL', fn.vIdx, argc); else this.emit('CALL', fn.id, argc);
              left = { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 };
            } else {
              const f = meta.fields.get(mName); if (!f) this.err(`No member '${mName}' in '${meta.name}'`);
              if (f.isStatic) { this.emit('STK', 1); this.emit('LEA', 0, f.staticAddr); } else if (f.off !== 0) this.emit('LEA', 2, f.off);
              left = { tid: f.tid, cat: 1 };
            }
            continue;
          }
          if (op === '(') {
            this.p++; const segs = []; if (this.peek()[1] !== ')') do { segs.push(this.captureSegment(() => this.expr(2))); } while (this.eat(',')); this.expect(')');
            if (isClass(left.tid)) { const fn = this.resolveOverload(this.typeMeta.get(baseT(left.tid)).methods.get('operator()') || [], segs.map(s => s.res), 'operator()'); this.emitCallArgs(fn, segs); this.emit('CALL', fn.id, Math.max(segs.length, fn.params.length) + 1); left = { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 }; }
            else if (isFuncPtr(left.tid)) { const sig = parseFnSig(left.tid), fnO = this.allocLocal('j'); if (left.cat === 1) this.emit('LOAD', 'j'); this.emit('LEA', 1, fnO); this.emit('STK', 2); this.emit('STORE', 'j'); this.emit('STK', 1); for (const s of segs) { this.appendSegment(s); if (s.res.cat !== 0) this.emit('LOAD', baseT(s.res.tid)); } this.emit('LEA', 1, fnO); this.emit('LOAD', 'j'); this.emit('ICALL', segs.length); left = { tid: stripRef(sig.ret), cat: isRef(sig.ret) ? 1 : 0 }; }
            else this.err(`'${formatType(left.tid)}' is not callable`); continue;
          }
        }
        const bp = INFIX_BP[op]; if (!bp || bp[0] < minBp) break;
        this.p++;
        if (op === '?') {
          this.emitToBool(left); const jz = this.emit('JZ', 0, 0), tS = this.captureSegment(() => this.expr(0)); this.expect(':'); const fS = this.captureSegment(() => this.expr(bp[1]));
          const keep = tS.res.cat === 1 && fS.res.cat === 1 && baseT(tS.res.tid) === baseT(fS.res.tid);
          this.appendSegment(tS); if (!keep && tS.res.cat !== 0) this.emit('LOAD', baseT(tS.res.tid));
          const jmp = this.emit('JMP', 0, 0); this.patch(jz, this.bc.length);
          this.appendSegment(fS); if (!keep && fS.res.cat !== 0) this.emit('LOAD', baseT(fS.res.tid));
          this.patch(jmp, this.bc.length); left = { tid: tS.res.tid, cat: keep ? 1 : 0 }; continue;
        }
        if (op === ',') { this.emit('STK', 1); left = this.expr(bp[1]); continue; }
        if (op === '&&' || op === '||') {
          this.emitToBool(left); this.emit('STK', 0); const j = this.emit('JZ', 0, op === '||' ? 1 : 0);
          this.emit('STK', 1); this.emitToBool(this.expr(bp[1])); this.emit('UN', 'cast:b', 'i'); this.patch(j, this.bc.length); left = { tid: 'b', cat: 0 }; continue;
        }
        if (op === '=' || (op.endsWith('=') && !['==', '!=', '<=', '>='].includes(op))) {
          if (left.cat !== 1) this.err('Not assignable'); if (isConst(stripRef(left.tid))) this.err('Cannot assign to const');
          if (op === '=') {
            const seg = this.captureSegment(() => this.expr(bp[1]));
            if (isClass(left.tid)) { const opEq = this.typeMeta.get(baseT(left.tid))?.methods.get('operator='); if (opEq?.length) { const fn = this.resolveOverload(opEq, [seg.res], 'operator='); this.emitCallArgs(fn, [seg]); this.emit('CALL', fn.id, 2); left = { tid: stripRef(fn.ret), cat: 1 }; continue; } }
            this.appendSegment(seg); const rv = this.rval(seg.res); this.emitCast(rv.tid, left.tid); this.emit('STORE', baseT(left.tid)); left = { tid: baseT(left.tid), cat: 1 }; continue;
          } else {
            const bOp = op.slice(0, -1);
            if (isClass(left.tid)) { const cs = this.typeMeta.get(baseT(left.tid))?.methods.get('operator' + op); if (cs) { const seg = this.captureSegment(() => this.expr(bp[1])), fn = this.resolveOverload(cs, [seg.res], 'operator' + op); this.emitCallArgs(fn, [seg]); this.emit('CALL', fn.id, 2); left = { tid: stripRef(fn.ret), cat: 1 }; continue; } }
            this.emit('STK', 0); this.emit('LOAD', baseT(left.tid)); const rhs = this.rval(this.expr(bp[1])), resTid = this.emitBinOp(bOp, { tid: baseT(left.tid), cat: 0 }, rhs);
            this.emitCast(resTid, left.tid); this.emit('STORE', baseT(left.tid)); left = { tid: baseT(left.tid), cat: 1 }; continue;
          }
        }
        if (isClass(left.tid)) {
          const mC = this.typeMeta.get(baseT(left.tid))?.methods.get('operator' + op) || [], fC = this.lookupFuncs('operator' + op);
          if (mC.length || fC.length) {
            const snapP = this.p, seg = this.captureSegment(() => this.expr(bp[1])); let matched = null;
            for (const m of mC) { try { matched = this.resolveOverload([m], [seg.res]); break; } catch {} }
            if (matched) { const fn = this.resolveOverload(mC, [seg.res], 'operator' + op); this.emitCallArgs(fn, [seg]); this.emit('CALL', fn.id, 2); left = { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 }; continue; }
            if (fC.length) { try { const fn = this.resolveOverload(fC, [left, seg.res], 'operator' + op); this.emitCallArgs(fn, [{ bc: [], lm: [], res: left }, seg]); this.emit('CALL', fn.id, 2); left = { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 }; continue; } catch {} }
            this.p = snapP; this.err(`Invalid operands to '${op}' ('${formatType(left.tid)}' and '${formatType(seg.res.tid)}')`);
          }
        }
        const lv = this.rval(left), rv = this.rval(this.expr(bp[1])); left = { tid: this.emitBinOp(op, lv, rv), cat: 0 };
      }
      return left;
    }

    emitBinOp(op, lv, rv) {
      if (isPtr(lv.tid) && isInt(rv.tid) && (op === '+' || op === '-')) { const st = this.sizeofT(deref(lv.tid)); if (st !== 1) { this.emit('LIT', st, 'i'); this.emit('BIN', '*', 'i'); } this.emit('BIN', op, 'j'); return lv.tid; }
      if (isPtr(lv.tid) && isPtr(rv.tid) && op === '-') { this.emit('BIN', '-', 'i'); const st = this.sizeofT(deref(lv.tid)); if (st > 1) { this.emit('LIT', st, 'i'); this.emit('BIN', '/', 'i'); } return 'i'; }
      const cT = this.commonType(lv.tid, rv.tid); if (baseT(rv.tid) !== cT) this.emitCast(rv.tid, cT);
      if (baseT(lv.tid) !== cT) { this.emit('STK', 2); this.emitCast(lv.tid, cT); this.emit('STK', 2); }
      this.emit('BIN', op, cT); return ['==', '!=', '<', '<=', '>', '>='].includes(op) ? 'b' : op === '<=>' ? 'i' : cT;
    }
    commonType(a, b) { a = baseT(a); b = baseT(b); return a === b ? a : (a === 'd' || b === 'd') ? 'd' : (a === 'f' || b === 'f') ? 'f' : (a === 'y' || b === 'y') ? 'y' : (a === 'x' || b === 'x') ? 'x' : (a === 'j' || b === 'j') ? 'j' : 'i'; }

    prefix() {
      const t = this.peek();
      if (t[1] === '++' || t[1] === '--') {
        this.p++; const r = this.expr(17); if (r.cat !== 1) this.err('Not assignable');
        if (isClass(r.tid)) { const fn = this.typeMeta.get(baseT(r.tid))?.methods.get('operator' + t[1])?.[0]; if (fn) { this.emit('CALL', fn.id, 1); return { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 }; } }
        this.emit('UN', `pre${t[1]}`, baseT(r.tid)); return { tid: baseT(r.tid), cat: 1 };
      }
      if (t[1] === '*') { this.p++; const r = this.expr(17); if (isClass(r.tid)) { const dF = this.typeMeta.get(baseT(r.tid))?.methods.get('operator*')?.[0]; if (dF) { this.emit('CALL', dF.id, 1); return { tid: stripRef(dF.ret), cat: isRef(dF.ret) ? 1 : 0 }; } } const rv = this.rval(r); if (!isPtr(rv.tid)) this.err('Requires pointer'); return { tid: deref(rv.tid), cat: 1 }; }
      if (t[1] === '&') { this.p++; const r = this.expr(17); if (r.cat !== 1) this.err('Cannot take address of rvalue'); return { tid: 'P' + baseT(r.tid), cat: 0 }; }
      if (['-', '+', '!', '~'].includes(t[1])) { this.p++; if (t[1] === '!') { this.emitToBool(this.expr(17)); this.emit('UN', '!', 'b'); return { tid: 'b', cat: 0 }; } const rv = this.rval(this.expr(17)); if (t[1] === '+') return rv; this.emit('UN', t[1], rv.tid); return { tid: rv.tid, cat: 0 }; }
      if (t[1] === 'sizeof' || t[1] === 'alignof') { const isSz = t[1] === 'sizeof'; this.p++; let tid; if (this.peek()[1] === '(' && this.isTypeAhead()) { this.next(); tid = this.parseType(); this.expect(')'); } else { const sn = this.snapshotState(); tid = this.expr(17).tid; this.restoreState(sn); } const val = isSz ? this.sizeofT(tid) : this.alignofT(tid); this.emit('LIT', val, 'j'); return { tid: 'j', cat: 0, ce: true, val }; }
      if (['static_cast', 'reinterpret_cast', 'const_cast', 'dynamic_cast'].includes(t[1])) { this.p++; this.expect('<'); const toT = this.parseType(); if (this.peek()[1] === '>>') this.T[this.p] = ['O', '>', t[2], t[3]]; else this.expect('>'); this.expect('('); const r = this.rval(this.expr()); this.expect(')'); this.emitCast(r.tid, toT); return { tid: toT, cat: isRef(toT) ? 1 : 0 }; }
      if (t[1] === 'new') {
        this.p++; const tid = this.parseType();
        if (this.eat('[')) { this.rval(this.expr()); this.expect(']'); const sz = this.sizeofT(tid); if (sz !== 1) { this.emit('LIT', sz, 'j'); this.emit('BIN', '*', 'j'); } this.emit('CALL', this.nativeIds.newArr, 1); return { tid: 'P' + tid, cat: 0 }; }
        const pO = this.allocLocal('j'); this.emit('LIT', this.sizeofT(tid), 'j'); this.emit('CALL', this.nativeIds.newObj, 1); this.emit('LEA', 1, pO); this.emit('STK', 2); this.emit('STORE', 'j'); this.emit('STK', 1);
        const meta = this.typeMeta.get(baseT(tid));
        if (this.eat('(') || this.eat('{')) {
          const cl = this.T[this.p - 1][1] === '{' ? '}' : ')', segs = []; while (this.peek()[1] !== cl && this.peek()[0] !== 'E') { segs.push(this.captureSegment(() => this.expr(2))); if (!this.eat(',')) break; } this.expect(cl);
          if (meta?.ctors.length) { const ct = this.resolveOverload(meta.ctors.map(id => this.getFnById(id)), segs.map(s => s.res), meta.name); this.emit('LEA', 1, pO); this.emit('LOAD', 'j'); this.emitCallArgs(ct, segs); this.emit('CALL', ct.id, Math.max(segs.length, ct.params.length) + 1); }
          else if (segs.length === 1) { this.emit('LEA', 1, pO); this.emit('LOAD', 'j'); this.appendSegment(segs[0]); this.rval(segs[0].res); this.emit('STORE', tid); this.emit('STK', 1); }
        }
        this.emit('LEA', 1, pO); this.emit('LOAD', 'j'); return { tid: 'P' + tid, cat: 0 };
      }
      if (t[1] === 'delete') { this.p++; const isA = this.eat('['); if (isA) this.expect(']'); const r = this.rval(this.expr(17)), m = this.typeMeta.get(baseT(deref(r.tid))); if (m?.dtor && !isA) { this.emit('STK', 0); this.emit('CALL', m.dtor, 1); } this.emit('CALL', isA ? this.nativeIds.delArr : this.nativeIds.delObj, 1); return { tid: 'v', cat: 0 }; }
      if (t[1] === 'throw') { this.p++; if (this.peek()[1] === ';') this.emit('EX', 2, ''); else { const r = this.rval(this.expr(1)); this.emit('EX', 2, baseT(r.tid)); } return { tid: 'v', cat: 0 }; }
      return this.primary();
    }

    isTypeAhead() { const s = this.p; this.p++; const r = this.isTypeStart(); this.p = s; return r; }

    primary() {
      const t = this.peek();
      if (t[1] === '(') { if (this.isTypeAhead()) { this.next(); const toT = this.parseType(); this.expect(')'); const r = this.rval(this.expr(17)); this.emitCast(r.tid, toT); return { tid: toT, cat: 0 }; } this.next(); const r = this.expr(); this.expect(')'); return r; }
      if (t[1] === '[') return this.compileLambda();
      if (t[0] === 'N') {
        this.p++; const raw = t[1].toLowerCase();
        if (raw.includes('.') || raw.includes('e') || (raw.endsWith('f') && !raw.startsWith('0x'))) { const tid = raw.endsWith('f') ? 'f' : 'd', v = parseFloat(raw); this.emit('LIT', v, tid); return { tid, cat: 0, ce: true, val: v }; }
        const isU = raw.includes('u'), isLL = raw.includes('ll'), clean = raw.replace(/[ulf]+$/, ''), tid = isLL ? (isU ? 'y' : 'x') : (isU ? 'j' : 'i'), v = isLL ? BigInt(clean) : parseInt(clean, 0);
        this.emit('LIT', v, tid); return { tid, cat: 0, ce: true, val: v, isZero: v === 0 || v === 0n };
      }
      if (t[0] === 'C') { this.p++; this.emit('LIT', t[1], 'c'); return { tid: 'c', cat: 0, ce: true, val: t[1] }; }
      if (t[0] === 'S') { let full = ''; while (this.peek()[0] === 'S') full += this.next()[1]; this.emit('LIT', this.internStr(full), 'PKc'); return { tid: 'PKc', cat: 0 }; }
      if (t[1] === 'true' || t[1] === 'false') { this.p++; const v = t[1] === 'true' ? 1 : 0; this.emit('LIT', v, 'b'); return { tid: 'b', cat: 0, ce: true, val: v }; }
      if (t[1] === 'nullptr') { this.p++; this.emit('LIT', 0, 'n'); return { tid: 'n', cat: 0, ce: true, val: 0, isZero: true }; }

      if (t[0] === 'I' || t[1] === '::') {
        const parts = []; if (this.eat('::')) parts.push(''); parts.push(this.expect('I')[1]); while (this.eat('::')) parts.push(this.expect('I')[1]);
        const full = parts.join('::'), clean = full.replace(/^(?:std|PPP)::/, '');
        if (clean === 'move' && this.peek()[1] === '(') { this.next(); const r = this.expr(); this.expect(')'); return { tid: baseT(r.tid), cat: 2 }; }
        let tplArgs = null;
        if (this.peek()[1] === '<' && (this.lookupTpl(full).length || this.stlTemplates?.has(clean) || this.stlFnTemplates?.has(clean))) {
          tplArgs = this.parseTemplateArgs();
          if (this.stlTemplates?.has(clean) || this.lookupTpl(full).some(x => x.kind === 'class')) return this.compileTempConstruct(this.instantiateClassTpl(clean, tplArgs));
        }
        if (this.peek()[1] === '(') {
          const asT = this.lookupType(full); if (asT && isClass(asT)) return this.compileTempConstruct(asT);
          this.next(); const segs = []; if (this.peek()[1] !== ')') do { segs.push(this.captureSegment(() => this.expr(2))); } while (this.eat(',')); this.expect(')');
          const v = parts.length === 1 ? this.lookupVar(full) : null;
          if (v && (isFuncPtr(v.tid) || isClass(v.tid))) {
            if (isFuncPtr(v.tid)) { const sig = parseFnSig(v.tid); for (const s of segs) { this.appendSegment(s); if (s.res.cat !== 0) this.emit('LOAD', baseT(s.res.tid)); } this.emit('LEA', v.mode, v.off); this.emit('LOAD', 'j'); this.emit('ICALL', segs.length); return { tid: stripRef(sig.ret), cat: isRef(sig.ret) ? 1 : 0 }; }
            const fn = this.resolveOverload(this.typeMeta.get(baseT(v.tid)).methods.get('operator()') || [], segs.map(s => s.res), 'operator()');
            this.emit('LEA', v.mode, v.off); if (v.isRefVar) this.emit('LOAD', 'j'); this.emitCallArgs(fn, segs); this.emit('CALL', fn.id, Math.max(segs.length, fn.params.length) + 1); return { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 };
          }
          const cands = parts.length > 1 ? (this.resolveQualified(parts)?.funcs || []) : this.lookupFuncs(full);
          if (tplArgs || this.stlFnTemplates?.has(clean) || this.lookupTpl(full).length) {
            if (!tplArgs && cands.length) { try { const fn = this.resolveOverload(cands, segs.map(s => s.res), full); this.emitCallArgs(fn, segs); this.emit('CALL', fn.id, Math.max(segs.length, fn.params.length)); return { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 }; } catch {} }
            const fn = this.instantiateFnTpl(clean, tplArgs || [], segs.map(s => s.res)); this.emitCallArgs(fn, segs); this.emit('CALL', fn.id, Math.max(segs.length, fn.params.length)); return { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 };
          }
          if (!cands.length) this.err(`Use of undeclared identifier '${full}'`);
          const fn = this.resolveOverload(cands, segs.map(s => s.res), full); this.emitCallArgs(fn, segs); this.emit('CALL', fn.id, Math.max(segs.length, fn.params.length)); return { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 };
        }
        const asT = this.lookupType(full); if (asT && this.peek()[1] === '{') return this.compileTempConstruct(asT);
        if (parts.length > 1) {
          const qr = this.resolveQualified(parts);
          if (qr?.enumVal !== undefined) { this.emit('LIT', qr.enumVal, qr.enumTid); return { tid: qr.enumTid, cat: 0, ce: true, val: qr.enumVal }; }
          if (qr?.var) { if (qr.var.ce) { this.emit('LIT', qr.var.ceVal, qr.var.tid); return { tid: qr.var.tid, cat: 0, ce: true, val: qr.var.ceVal }; } this.emit('LEA', qr.var.mode ?? 0, qr.var.off ?? qr.var.staticAddr); if (qr.var.isRefVar) this.emit('LOAD', 'j'); return { tid: stripRef(qr.var.tid), cat: 1 }; }
          if (qr?.funcs?.length) { const sig = 'P' + encodeFnSig(qr.funcs[0].ret, qr.funcs[0].params); this.emit('LIT', qr.funcs[0].id, sig); return { tid: sig, cat: 0 }; }
          this.err(`Use of undeclared identifier '${full}'`);
        }
        const v = this.lookupVar(full);
        if (v) {
          if (v.ce && v.mode === -1) { this.emit('LIT', v.ceVal, v.tid); return { tid: v.tid, cat: 0, ce: true, val: v.ceVal }; }
          if (v.mode === 2) { this.emit('LEA', 1, v.thisOff); this.emit('LOAD', 'j'); if (v.off) this.emit('LEA', 2, v.off); } else this.emit('LEA', v.mode, v.off);
          if (v.isRefVar) this.emit('LOAD', 'j'); return { tid: stripRef(v.tid), cat: 1, ce: v.ce, val: v.ceVal };
        }
        const fns = this.lookupFuncs(full); if (fns.length) { const sig = 'P' + encodeFnSig(fns[0].ret, fns[0].params); this.emit('LIT', fns[0].id, sig); return { tid: sig, cat: 0 }; }
        this.err(`Use of undeclared identifier '${full}'`);
      }
      this.err(`Expected expression, got '${t[1]}'`);
    }

    compileTempConstruct(tid) {
      const open = this.next()[1], close = open === '{' ? '}' : ')', meta = this.typeMeta.get(baseT(tid)), tO = this.allocLocal(tid), segs = [];
      while (this.peek()[1] !== close && this.peek()[0] !== 'E') { segs.push(this.captureSegment(() => this.expr(2))); if (!this.eat(',')) break; }
      this.expect(close); this.emit('LEA', 1, tO);
      if (open === '{' && meta?.initListCtor) { for (const s of segs) { this.appendSegment(s); this.rval(s.res); } this.emit('CALL', meta.initListCtor.id, segs.length + 1); }
      else if (meta?.ctors.length) { const ct = this.resolveOverload(meta.ctors.map(id => this.getFnById(id)), segs.map(s => s.res), meta.name); this.emitCallArgs(ct, segs); this.emit('CALL', ct.id, Math.max(segs.length, ct.params.length) + 1); }
      this.emit('LEA', 1, tO); if (meta?.dtor) { this.emit('STK', 0); this.emit('SCOPE', 1, meta.dtor); } return { tid: baseT(tid), cat: 0 };
    }

    compileLambda() {
      this.expect('['); let defCap = ''; const caps = [];
      while (!this.eat(']') && this.peek()[0] !== 'E') { if (this.eat('=')) defCap = '='; else if (this.eat('&')) { if (this.peek()[0] === 'I') caps.push({ name: this.next()[1], byRef: true }); else defCap = '&'; } else if (this.peek()[0] === 'I') caps.push({ name: this.next()[1], byRef: false }); this.eat(','); }
      const ps = this.peek()[1] === '(' ? this.parseParamList() : []; this.eat('mutable');
      const retT = this.eat('->') ? this.parseType() : 'z', bStart = this.p; this.expect('{'); this.skipBalanced('{', '}'); const bSpan = [bStart, this.p];
      const lnm = `__Lambda_${this.lambdaCount++}`, lT = 'C' + lnm, meta = { kind: 'struct', name: lnm, size: 0, align: 4, fields: new Map(), fieldList: [], bases: [], vtable: [], ctors: [], dtor: 0, methods: new Map(), convOps: new Map() };
      this.typeMeta.set(lT, meta);
      if (defCap) for (let s = this.scope; s && !['global', 'ns'].includes(s.kind); s = s.parent) for (const [vn] of s.vars) if (!caps.some(c => c.name === vn)) caps.push({ name: vn, byRef: defCap === '&' });
      const tO = this.allocLocal(lT);
      for (const c of caps) {
        const v = this.lookupVar(c.name); if (!v) continue;
        const fT = c.byRef ? 'R' + stripRef(v.tid) : stripRef(v.tid), fSz = c.byRef ? 4 : this.sizeofT(fT), fO = alignUp(meta.size, 4); meta.size = fO + fSz;
        meta.fields.set(c.name, { name: c.name, off: fO, tid: fT, isRefVar: c.byRef });
        this.emit('LEA', 1, tO + fO); this.emit('LEA', v.mode, v.off); if (v.isRefVar) this.emit('LOAD', 'j');
        if (!c.byRef) { this.emit('LOAD', baseT(v.tid)); this.emit('STORE', baseT(v.tid)); } else this.emit('STORE', 'j'); this.emit('STK', 1);
      }
      meta.size = Math.max(4, alignUp(meta.size, 4));
      const fn = this.regFunc('operator()', `${lT}::opCall`, ps.map(p => p.tid), retT, false); fn.paramNames = ps.map(p => p.name); fn.minArgs = ps.length; fn.clsTid = lT; fn.isMethod = true; meta.methods.set('operator()', [fn]);
      const svP = this.p; this.compileMethodBody({ fn, span: bSpan }, lT, meta); this.p = svP;
      this.emit('LEA', 1, tO); return { tid: lT, cat: 0 };
    }

    // ---- STL & PPP3rd DSL Registry ----
    initStdAndPPP() {
      this.stlTemplates = new Map(); this.stlFnTemplates = new Map(); this.nativeIds = {};
      const regN = (n, m, p, r, fn) => this.regFunc(n, m, p, r, true, fn);
      this.nativeIds.newObj = regN('__new', '__new', ['j'], 'Pv', (vm, sz) => vm.heapAlloc(sz, false)).id;
      this.nativeIds.newArr = regN('__newArr', '__newArr', ['j'], 'Pv', (vm, sz) => vm.heapAlloc(sz, true)).id;
      this.nativeIds.delObj = regN('__del', '__del', ['Pv'], 'v', (vm, p) => vm.heapFree(p, false)).id;
      this.nativeIds.delArr = regN('__delArr', '__delArr', ['Pv'], 'v', (vm, p) => vm.heapFree(p, true)).id;

      const stdNs = this.newScope(this.rootScope, 'ns', 'std'), pppNs = this.newScope(this.rootScope, 'ns', 'PPP'), rangesNs = this.newScope(stdNs, 'ns', 'ranges');
      stdNs.namespaces.set('ranges', rangesNs); this.rootScope.namespaces.set('std', stdNs); this.rootScope.namespaces.set('PPP', pppNs);

      const addM = (m, n, p, r, fn, ma) => { const f = regN(n, `${m.name}::${n}_${p.join('_')}`, p, r, fn); f.params = p; f.minArgs = ma ?? p.length; if (!m.methods.has(n)) m.methods.set(n, []); m.methods.get(n).push(f); return f; };
      const addF = (ns, n, p, r, fn, ma) => { const f = regN(n, `${ns.ns}::${n}_${p.join('_')}`, p, r, fn); if (ma !== undefined) f.minArgs = ma; if (!ns.funcs.has(n)) ns.funcs.set(n, []); ns.funcs.get(n).push(f); return f; };
      const addC = (ns, n, isH = true) => { const tid = `C${ns.ns ? ns.ns + '::' : ''}${n}`, meta = { kind: 'class', name: n, size: 4, align: 4, fields: new Map(), fieldList: [], bases: [], vtable: [], ctors: [], dtor: 0, methods: new Map(), convOps: new Map(), isNativeHandle: isH }; this.typeMeta.set(tid, meta); ns.types.set(n, tid); return { tid, meta }; };

      // std::string
      const { tid: sT, meta: sM } = addC(stdNs, 'string');
      stdNs.types.set('Checked_string', sT); stdNs.types.set('string_view', sT); pppNs.types.set('Checked_string', sT);
      const getS = (vm, a) => vm.handles.get(vm.memRead(a, 'j')) ?? '', setS = (vm, a, v) => { let id = vm.memRead(a, 'j'); if (!id || !vm.handles.has(id)) { id = vm.allocHandle(v); vm.memWrite(a, 'j', id); } else vm.handles.set(id, v); };
      sM.ctors.push(addM(sM, 'string', [], 'v', (vm, s) => setS(vm, s, '')).id, addM(sM, 'string', ['PKc'], 'v', (vm, s, p) => setS(vm, s, vm.readCStr(p))).id);
      sM.copyCtor = addM(sM, 'string', ['RK' + sT], 'v', (vm, s, o) => vm.memWrite(s, 'j', vm.allocHandle(getS(vm, o)))); sM.ctors.push(sM.copyCtor.id);
      [['operator=', ['PKc'], 'R' + sT, (vm, s, p) => (setS(vm, s, vm.readCStr(p)), s)], ['operator=', ['RK' + sT], 'R' + sT, (vm, s, r) => (setS(vm, s, getS(vm, r)), s)],
       ['size', [], 'j', (vm, s) => getS(vm, s).length], ['length', [], 'j', (vm, s) => getS(vm, s).length], ['empty', [], 'b', (vm, s) => getS(vm, s).length === 0 ? 1 : 0],
       ['clear', [], 'v', (vm, s) => setS(vm, s, '')], ['push_back', ['c'], 'v', (vm, s, c) => setS(vm, s, getS(vm, s) + String.fromCharCode(c & 0xff))],
       ['pop_back', [], 'v', (vm, s) => setS(vm, s, getS(vm, s).slice(0, -1))], ['substr', ['j', 'j'], sT, (vm, s, p, l) => vm.allocHandle(getS(vm, s).substr(p, l)), 1],
       ['find', ['RK' + sT, 'j'], 'j', (vm, s, sub, p = 0) => { const r = getS(vm, s).indexOf(getS(vm, sub), p); return r < 0 ? 0xffffffff : r; }, 1],
       ['c_str', [], 'PKc', (vm, s) => vm.allocTempCStr(getS(vm, s))],
       ['operator[]', ['j'], 'c', (vm, s, i) => { const st = getS(vm, s); if (this.opts.pppChecked && (i < 0 || i >= st.length)) vm.throwNative('Cstd::out_of_range', 'string OOB'); return st.charCodeAt(i) || 0; }],
       ['at', ['j'], 'c', (vm, s, i) => { const st = getS(vm, s); if (i < 0 || i >= st.length) vm.throwNative('Cstd::out_of_range', 'string::at'); return st.charCodeAt(i); }],
       ['operator+', ['RK' + sT], sT, (vm, s, r) => vm.allocHandle(getS(vm, s) + getS(vm, r))], ['operator+', ['PKc'], sT, (vm, s, p) => vm.allocHandle(getS(vm, s) + vm.readCStr(p))],
       ['operator+=', ['RK' + sT], 'R' + sT, (vm, s, r) => (setS(vm, s, getS(vm, s) + getS(vm, r)), s)], ['operator+=', ['c'], 'R' + sT, (vm, s, c) => (setS(vm, s, getS(vm, s) + String.fromCharCode(c)), s)],
       ['operator==', ['RK' + sT], 'b', (vm, s, r) => getS(vm, s) === getS(vm, r) ? 1 : 0], ['operator!=', ['RK' + sT], 'b', (vm, s, r) => getS(vm, s) !== getS(vm, r) ? 1 : 0],
       ['operator<', ['RK' + sT], 'b', (vm, s, r) => getS(vm, s) < getS(vm, r) ? 1 : 0], ['operator>', ['RK' + sT], 'b', (vm, s, r) => getS(vm, s) > getS(vm, r) ? 1 : 0]
      ].forEach(x => addM(sM, ...x));
      addF(stdNs, 'to_string', ['i'], sT, (vm, n) => vm.allocHandle(String(n))); addF(stdNs, 'to_string', ['d'], sT, (vm, n) => vm.allocHandle(String(n)));
      addF(stdNs, 'stoi', ['RK' + sT], 'i', (vm, s) => { const n = parseInt(getS(vm, s), 10); if (isNaN(n)) vm.throwNative('Cstd::invalid_argument', 'stoi'); return n; });
      addF(stdNs, 'stod', ['RK' + sT], 'd', (vm, s) => { const n = parseFloat(getS(vm, s)); if (isNaN(n)) vm.throwNative('Cstd::invalid_argument', 'stod'); return n; });

      // Streams
      const { tid: osT, meta: osM } = addC(stdNs, 'ostream'), { tid: isT, meta: isM } = addC(stdNs, 'istream');
      const { meta: ossM } = addC(stdNs, 'ostringstream'), { meta: issM } = addC(stdNs, 'istringstream'), { meta: ofsM } = addC(stdNs, 'ofstream'), { meta: ifsM } = addC(stdNs, 'ifstream');
      ossM.bases.push({ tid: osT, off: 0 }); ofsM.bases.push({ tid: osT, off: 0 }); issM.bases.push({ tid: isT, off: 0 }); ifsM.bases.push({ tid: isT, off: 0 });
      const fmtOut = (st, v) => (typeof v === 'number' && !Number.isInteger(v)) ? (st.fixed ? v.toFixed(st.prec) : Number(v.toPrecision(st.prec)).toString()) : String(v);
      const writeSt = (vm, self, txt) => { const st = vm.handles.get(vm.memRead(self, 'j')), o = st.width > txt.length ? (st.left ? txt.padEnd(st.width, st.fill) : txt.padStart(st.width, st.fill)) : txt; st.width = 0; if (st.kind === 'cout') vm.stdout += o; else if (st.kind === 'cerr') vm.stderr += o; else if (st.kind === 'file') vm.vfs[st.fname] = (vm.vfs[st.fname] || '') + o; else st.buf += o; return self; };
      for (const pt of ['i', 'j', 'x', 'y', 'd', 'f', 'b', 'c', 'PKc', 'RK' + sT, 'Pv']) {
        addM(osM, 'operator<<', [pt], 'R' + osT, (vm, self, v) => {
          const st = vm.handles.get(vm.memRead(self, 'j'));
          const s = pt === 'PKc' ? vm.readCStr(v) : pt === 'c' ? String.fromCharCode(v & 0xff) : pt === 'b' ? (st.boolalpha ? (v ? 'true' : 'false') : (v ? '1' : '0')) : pt === 'RK' + sT ? getS(vm, v) : pt === 'Pv' ? '0x' + (v >>> 0).toString(16) : fmtOut(st, v);
          return writeSt(vm, self, s);
        });
      }
      const { tid: manipT } = addC(stdNs, '__manip');
      addM(osM, 'operator<<', [manipT], 'R' + osT, (vm, self, mh) => (vm.handles.get(mh)(vm, self, vm.handles.get(vm.memRead(self, 'j'))), self));
      const endlAddr = this.allocStatic(4, 4), coutAddr = this.allocStatic(4, 4), cerrAddr = this.allocStatic(4, 4), cinAddr = this.allocStatic(4, 4);
      stdNs.vars.set('endl', { mode: 0, off: endlAddr, tid: manipT }); stdNs.vars.set('cout', { mode: 0, off: coutAddr, tid: osT });
      stdNs.vars.set('cerr', { mode: 0, off: cerrAddr, tid: osT }); stdNs.vars.set('cin', { mode: 0, off: cinAddr, tid: isT });
      this.streamInitAddrs = { endlAddr, coutAddr, cerrAddr, cinAddr };

      const needIn = (vm, st) => { if (st.kind === 'cin' && !st.eof && st.pos >= st.buf.length && !vm.stdinClosed) throw { __needInput: true }; };
      const readTok = (vm, st) => {
        while (true) { while (st.pos < st.buf.length && /\s/.test(st.buf[st.pos])) st.pos++; if (st.pos < st.buf.length) break; needIn(vm, st); st.eof = true; st.fail = true; return null; }
        const s = st.pos; while (st.pos < st.buf.length && !/\s/.test(st.buf[st.pos])) st.pos++; return st.buf.slice(s, st.pos);
      };
      for (const pt of ['Ri', 'Rd', 'Rf', 'Rc', 'R' + sT]) {
        addM(isM, 'operator>>', [pt], 'R' + isT, (vm, self, dst) => {
          const st = vm.handles.get(vm.memRead(self, 'j')); if (st.fail) return self;
          if (pt === 'Rc') { while (st.pos < st.buf.length && /\s/.test(st.buf[st.pos])) st.pos++; if (st.pos >= st.buf.length) { needIn(vm, st); st.eof = true; st.fail = true; return self; } vm.memWrite(dst, 'c', st.buf.charCodeAt(st.pos++)); return self; }
          const sv = st.pos, tok = readTok(vm, st); if (tok === null) return self;
          if (pt === 'R' + sT) { setS(vm, dst, tok); return self; }
          const n = pt === 'Ri' ? parseInt(tok, 10) : parseFloat(tok); if (Number.isNaN(n)) { st.pos = sv; st.fail = true; return self; }
          vm.memWrite(dst, pt.slice(1), n); return self;
        });
      }
      addM(isM, 'putback', ['c'], 'R' + isT, (vm, s, ch) => { const st = vm.handles.get(vm.memRead(s, 'j')); st.buf = st.buf.slice(0, st.pos) + String.fromCharCode(ch & 0xff) + st.buf.slice(st.pos); st.fail = false; st.eof = false; return s; });
      addM(isM, 'get', ['Rc'], 'R' + isT, (vm, s, d) => { const st = vm.handles.get(vm.memRead(s, 'j')); if (st.pos >= st.buf.length) { needIn(vm, st); st.eof = true; st.fail = true; return s; } vm.memWrite(d, 'c', st.buf.charCodeAt(st.pos++)); return s; });
      addM(isM, 'clear', [], 'v', (vm, s) => { const st = vm.handles.get(vm.memRead(s, 'j')); st.fail = false; st.eof = false; });
      addM(isM, 'fail', [], 'b', (vm, s) => vm.handles.get(vm.memRead(s, 'j')).fail ? 1 : 0);
      addM(isM, 'eof', [], 'b', (vm, s) => vm.handles.get(vm.memRead(s, 'j')).eof ? 1 : 0);
      addM(isM, 'good', [], 'b', (vm, s) => { const st = vm.handles.get(vm.memRead(s, 'j')); return (!st.fail && !st.eof) ? 1 : 0; });
      isM.boolConv = addM(isM, '__bool', [], 'b', (vm, s) => vm.handles.get(vm.memRead(s, 'j')).fail ? 0 : 1);
      ossM.ctors.push(addM(ossM, 'ostringstream', [], 'v', (vm, s) => vm.memWrite(s, 'j', vm.allocHandle({ kind: 'str', buf: '', width: 0, prec: 6, fixed: false, fill: ' ' }))).id);
      addM(ossM, 'str', [], sT, (vm, s) => vm.allocHandle(vm.handles.get(vm.memRead(s, 'j')).buf));
      issM.ctors.push(addM(issM, 'istringstream', ['RK' + sT], 'v', (vm, s, a) => vm.memWrite(s, 'j', vm.allocHandle({ kind: 'str', buf: getS(vm, a), pos: 0, fail: false, eof: false }))).id);
      ofsM.ctors.push(addM(ofsM, 'ofstream', ['RK' + sT], 'v', (vm, s, a) => { const fn = getS(vm, a); vm.vfs[fn] = ''; vm.memWrite(s, 'j', vm.allocHandle({ kind: 'file', fname: fn, width: 0, prec: 6, fixed: false, fill: ' ' })); }).id);
      ifsM.ctors.push(addM(ifsM, 'ifstream', ['RK' + sT], 'v', (vm, s, a) => { const fn = getS(vm, a), has = fn in vm.vfs; vm.memWrite(s, 'j', vm.allocHandle({ kind: 'file', fname: fn, buf: vm.vfs[fn] || '', pos: 0, fail: !has, eof: false })); }).id);
      ifsM.boolConv = isM.boolConv; ofsM.boolConv = addM(ofsM, '__bool', [], 'b', () => 1);
      addF(stdNs, 'getline', ['R' + isT, 'R' + sT], 'R' + isT, (vm, isa, sa) => {
        const st = vm.handles.get(vm.memRead(isa, 'j')); if (st.pos >= st.buf.length) { needIn(vm, st); st.eof = true; st.fail = true; return isa; }
        let nl = st.buf.indexOf('\n', st.pos); if (nl < 0) nl = st.buf.length; setS(vm, sa, st.buf.slice(st.pos, nl)); st.pos = nl < st.buf.length ? nl + 1 : st.buf.length; return isa;
      });

      // format / print
      const fmtH = (vm, fP, args) => {
        let idx = 0;
        return (typeof fP === 'number' ? vm.readCStr(fP) : fP).replace(/\{([^}]*)\}/g, (_, sp) => {
          const val = args[idx++]; if (!sp) return String(val ?? '');
          const m = sp.match(/:(?:(.)?([<>^]))?(\d+)?(?:\.(\d+))?([dfsxX])?/); if (!m) return String(val ?? '');
          const [, fill = ' ', align = '>', w, prec, tp] = m;
          let s = tp === 'x' ? Number(val).toString(16) : tp === 'X' ? Number(val).toString(16).toUpperCase() : prec !== undefined ? Number(val).toFixed(parseInt(prec, 10)) : String(val);
          return w ? (align === '<' ? s.padEnd(parseInt(w, 10), fill) : s.padStart(parseInt(w, 10), fill)) : s;
        });
      };
      addF(stdNs, 'format', ['PKc'], sT, (vm, f, ...r) => vm.allocHandle(fmtH(vm, f, r)), 1).variadic = true;
      addF(stdNs, 'print', ['PKc'], 'v', (vm, f, ...r) => { vm.stdout += fmtH(vm, f, r); }, 1).variadic = true;
      addF(stdNs, 'println', ['PKc'], 'v', (vm, f, ...r) => { vm.stdout += fmtH(vm, f, r) + '\n'; }, 1).variadic = true;

      // Exceptions & PPP
      const { tid: exT, meta: exM } = addC(stdNs, 'exception');
      exM.ctors.push(addM(exM, 'exception', [], 'v', (vm, s) => setS(vm, s, 'std::exception')).id); addM(exM, 'what', [], 'PKc', (vm, s) => vm.allocTempCStr(getS(vm, s)));
      for (const en of ['runtime_error', 'out_of_range', 'invalid_argument', 'logic_error', 'bad_alloc']) {
        const { meta: em } = addC(stdNs, en); em.bases.push({ tid: exT, off: 0 });
        em.ctors.push(addM(em, en, ['PKc'], 'v', (vm, s, p) => setS(vm, s, vm.readCStr(p))).id, addM(em, en, ['RK' + sT], 'v', (vm, s, a) => setS(vm, s, getS(vm, a))).id);
        addM(em, 'what', [], 'PKc', (vm, s) => vm.allocTempCStr(getS(vm, s)));
      }
      const errFn = (vm, msg) => vm.throwNative('Cstd::runtime_error', typeof msg === 'number' ? vm.readCStr(msg) : getS(vm, msg));
      for (const ns of [pppNs, stdNs, this.rootScope]) {
        addF(ns, 'error', ['PKc'], 'v', (vm, p) => errFn(vm, p)); addF(ns, 'error', ['RK' + sT], 'v', (vm, s) => errFn(vm, getS(vm, s)));
        addF(ns, 'simple_error', ['RK' + sT], 'v', (vm, s) => errFn(vm, getS(vm, s))); addF(ns, 'expect', ['b', 'PKc'], 'v', (vm, c, p) => { if (!c) vm.throwNative('Cstd::runtime_error', vm.readCStr(p)); });
        addF(ns, 'random_int', ['i', 'i'], 'i', (vm, lo, hi) => Math.floor(Math.random() * (hi - lo + 1)) + lo);
      }
      this.stlFnTemplates.set('narrow', (ta, a) => {
        const toT = ta[0].tid, fT = baseT(a[0]?.tid || 'd');
        return regN('narrow', `narrow_${toT}_${fT}`, [fT], toT, (vm, val) => { const n = Number(val), o = toT === 'i' ? (n | 0) : toT === 'c' ? ((n << 24) >> 24) : toT === 'j' ? (n >>> 0) : n; if (Number(o) !== n) vm.throwNative('Cstd::runtime_error', 'narrowing_error'); return o; });
      });
      this.stlFnTemplates.set('swap', (_, a) => { const t = baseT(a[0]?.tid || 'i'), sz = this.sizeofT(t); return regN('swap', `swap_${t}`, ['R' + t, 'R' + t], 'v', (vm, x, y) => { const tmp = vm.heapAlloc(sz, false); vm.memcpy(tmp, x, sz); vm.memcpy(x, y, sz); vm.memcpy(y, tmp, sz); vm.heapFree(tmp, false); }); });

      // Sequence Containers
      const mkSeq = (nm, chk) => this.stlTemplates.set(nm, (targs, key) => {
        const eT = targs[0].tid, eSz = Math.max(1, this.sizeofT(eT)), initN = targs[1] && !targs[1].isType ? Number(targs[1].val) : 0;
        const { meta } = addC(stdNs, key); meta.elemTid = eT; this.typeMeta.set(key, meta); stdNs.types.delete(key);
        const { tid: itT, meta: itM } = addC(stdNs, `__it_${key}`); itM.elemTid = eT; itM.elemSz = eSz;
        [['operator*', [], 'R' + eT, (vm, s) => vm.memRead(s, 'j')], ['operator++', [], 'R' + itT, (vm, s) => (vm.memWrite(s, 'j', vm.memRead(s, 'j') + eSz), s)],
         ['operator--', [], 'R' + itT, (vm, s) => (vm.memWrite(s, 'j', vm.memRead(s, 'j') - eSz), s)], ['operator+', ['i'], itT, (vm, s, n) => vm.memRead(s, 'j') + n * eSz],
         ['operator-', ['i'], itT, (vm, s, n) => vm.memRead(s, 'j') - n * eSz], ['operator-', ['RK' + itT], 'i', (vm, s, o) => ((vm.memRead(s, 'j') - vm.memRead(o, 'j')) / eSz) | 0],
         ['operator==', ['RK' + itT], 'b', (vm, s, o) => vm.memRead(s, 'j') === vm.memRead(o, 'j') ? 1 : 0], ['operator!=', ['RK' + itT], 'b', (vm, s, o) => vm.memRead(s, 'j') !== vm.memRead(o, 'j') ? 1 : 0],
         ['operator<', ['RK' + itT], 'b', (vm, s, o) => vm.memRead(s, 'j') < vm.memRead(o, 'j') ? 1 : 0]
        ].forEach(x => addM(itM, ...x));

        const getV = (vm, s) => { let v = vm.handles.get(vm.memRead(s, 'j')); if (!v) { v = { ptr: initN ? vm.heapAlloc(initN * eSz, true) : 0, sz: initN, cap: initN, elemTid: eT, elemSz: eSz }; vm.memWrite(s, 'j', vm.allocHandle(v)); } return v; };
        const ensure = (vm, v, need) => { if (need <= v.cap) return; const nC = Math.max(8, v.cap * 2, need), nP = vm.heapAlloc(nC * eSz, true); if (v.ptr && v.sz) { vm.memcpy(nP, v.ptr, v.sz * eSz); vm.heapFree(v.ptr, true); } v.ptr = nP; v.cap = nC; };
        meta.ctors.push(
          addM(meta, nm, [], 'v', (vm, s) => vm.memWrite(s, 'j', vm.allocHandle({ ptr: initN ? vm.heapAlloc(initN * eSz, true) : 0, sz: initN, cap: initN, elemTid: eT, elemSz: eSz }))).id,
          addM(meta, nm, ['j'], 'v', (vm, s, n) => vm.memWrite(s, 'j', vm.allocHandle({ ptr: n ? vm.heapAlloc(n * eSz, true) : 0, sz: n, cap: n, elemTid: eT, elemSz: eSz }))).id,
          addM(meta, nm, ['j', 'RK' + eT], 'v', (vm, s, n, valA) => { const ptr = n ? vm.heapAlloc(n * eSz, true) : 0; for (let i = 0; i < n; i++) { if (isClass(eT) && !this.typeMeta.get(baseT(eT))?.isNativeHandle) vm.memcpy(ptr + i * eSz, valA, eSz); else vm.memWrite(ptr + i * eSz, eT, vm.memRead(valA, eT)); } vm.memWrite(s, 'j', vm.allocHandle({ ptr, sz: n, cap: n, elemTid: eT, elemSz: eSz })); }).id
        );
        meta.copyCtor = addM(meta, nm, ['RK' + key], 'v', (vm, s, o) => { const src = getV(vm, o), nP = src.sz ? vm.heapAlloc(src.sz * eSz, true) : 0; if (src.sz) vm.memcpy(nP, src.ptr, src.sz * eSz); vm.memWrite(s, 'j', vm.allocHandle({ ptr: nP, sz: src.sz, cap: src.sz, elemTid: eT, elemSz: eSz })); });
        meta.ctors.push(meta.copyCtor.id);
        meta.initListCtor = regN(nm + '_init', key + '_init', [], 'v', (vm, s, ...vals) => { const n = vals.length, ptr = n ? vm.heapAlloc(n * eSz, true) : 0; for (let i = 0; i < n; i++) vm.memWrite(ptr + i * eSz, eT, vals[i]); vm.memWrite(s, 'j', vm.allocHandle({ ptr, sz: n, cap: n, elemTid: eT, elemSz: eSz })); });
        [['push_back', ['RK' + eT], 'v', (vm, s, valA) => { const v = getV(vm, s); ensure(vm, v, v.sz + 1); const dst = v.ptr + v.sz * eSz; if (isClass(eT) && !this.typeMeta.get(baseT(eT))?.isNativeHandle) vm.memcpy(dst, valA, eSz); else vm.memWrite(dst, eT, vm.memRead(valA, eT)); v.sz++; }],
         ['pop_back', [], 'v', (vm, s) => { const v = getV(vm, s); if (v.sz > 0) v.sz--; }], ['size', [], 'j', (vm, s) => getV(vm, s).sz],
         ['empty', [], 'b', (vm, s) => getV(vm, s).sz === 0 ? 1 : 0], ['clear', [], 'v', (vm, s) => { getV(vm, s).sz = 0; }],
         ['begin', [], itT, (vm, s) => getV(vm, s).ptr], ['end', [], itT, (vm, s) => { const v = getV(vm, s); return v.ptr + v.sz * eSz; }],
         ['operator[]', ['j'], 'R' + eT, (vm, s, i) => { const v = getV(vm, s); if ((chk || this.opts.pppChecked) && (i < 0 || i >= v.sz)) vm.throwNative('Cstd::out_of_range', `index ${i} OOB (${v.sz})`); return v.ptr + i * eSz; }],
         ['at', ['j'], 'R' + eT, (vm, s, i) => { const v = getV(vm, s); if (i < 0 || i >= v.sz) vm.throwNative('Cstd::out_of_range', 'at OOB'); return v.ptr + i * eSz; }],
         ['back', [], 'R' + eT, (vm, s) => { const v = getV(vm, s); return v.ptr + (v.sz - 1) * eSz; }], ['front', [], 'R' + eT, (vm, s) => getV(vm, s).ptr]
        ].forEach(x => addM(meta, ...x));
        return key;
      });
      for (const nm of ['vector', 'deque', 'array', 'list']) mkSeq(nm, false);
      for (const nm of ['Checked_vector', 'span', 'Checked_span']) mkSeq(nm, true);

      // Associative Containers
      for (const mName of ['map', 'unordered_map', 'set', 'unordered_set']) {
        this.stlTemplates.set(mName, (targs, key) => {
          const kT = targs[0].tid, vT = targs[1]?.tid || kT, isSet = mName.includes('set'), { meta } = addC(stdNs, key);
          this.typeMeta.set(key, meta); stdNs.types.delete(key);
          const getM = (vm, s) => { let m = vm.handles.get(vm.memRead(s, 'j')); if (!m) { m = new Map(); vm.memWrite(s, 'j', vm.allocHandle(m)); } return m; };
          const kVal = (vm, a) => kT === sT ? getS(vm, a) : vm.memRead(a, kT);
          meta.ctors.push(addM(meta, mName, [], 'v', (vm, s) => vm.memWrite(s, 'j', vm.allocHandle(new Map()))).id);
          [['size', [], 'j', (vm, s) => getM(vm, s).size], ['empty', [], 'b', (vm, s) => getM(vm, s).size === 0 ? 1 : 0], ['clear', [], 'v', (vm, s) => getM(vm, s).clear()],
           ['count', ['RK' + kT], 'j', (vm, s, k) => getM(vm, s).has(kVal(vm, k)) ? 1 : 0], ['contains', ['RK' + kT], 'b', (vm, s, k) => getM(vm, s).has(kVal(vm, k)) ? 1 : 0],
           ['erase', ['RK' + kT], 'j', (vm, s, k) => getM(vm, s).delete(kVal(vm, k)) ? 1 : 0]
          ].forEach(x => addM(meta, ...x));
          if (isSet) addM(meta, 'insert', ['RK' + kT], 'v', (vm, s, k) => getM(vm, s).set(kVal(vm, k), 1));
          else addM(meta, 'operator[]', ['RK' + kT], 'R' + vT, (vm, s, k) => { const m = getM(vm, s), kv = kVal(vm, k); if (!m.has(kv)) m.set(kv, vm.heapAlloc(Math.max(4, this.sizeofT(vT)), false)); return m.get(kv); });
          return key;
        });
      }

      // Adapters, optional, pair, smart_ptr
      for (const aName of ['stack', 'queue', 'priority_queue']) {
        this.stlTemplates.set(aName, (targs, key) => {
          const t = targs[0].tid, { meta } = addC(stdNs, key); this.typeMeta.set(key, meta); stdNs.types.delete(key);
          const getA = (vm, s) => { let a = vm.handles.get(vm.memRead(s, 'j')); if (!a) { a = []; vm.memWrite(s, 'j', vm.allocHandle(a)); } return a; };
          meta.ctors.push(addM(meta, aName, [], 'v', (vm, s) => vm.memWrite(s, 'j', vm.allocHandle([]))).id);
          addM(meta, 'push', ['RK' + t], 'v', (vm, s, a) => { const arr = getA(vm, s); arr.push(vm.memRead(a, t)); if (aName === 'priority_queue') arr.sort((x, y) => x - y); });
          addM(meta, 'pop', [], 'v', (vm, s) => { const arr = getA(vm, s); aName === 'queue' ? arr.shift() : arr.pop(); });
          addM(meta, aName === 'queue' ? 'front' : 'top', [], t, (vm, s) => { const arr = getA(vm, s); return aName === 'queue' ? arr[0] : arr[arr.length - 1]; });
          addM(meta, 'size', [], 'j', (vm, s) => getA(vm, s).length); addM(meta, 'empty', [], 'b', (vm, s) => getA(vm, s).length === 0 ? 1 : 0);
          return key;
        });
      }
      this.stlTemplates.set('optional', (targs, key) => {
        const t = targs[0].tid, { meta } = addC(stdNs, key); this.typeMeta.set(key, meta); stdNs.types.delete(key);
        meta.ctors.push(addM(meta, 'optional', [], 'v', (vm, s) => vm.memWrite(s, 'j', vm.allocHandle({ has: false, val: 0 }))).id, addM(meta, 'optional', ['RK' + t], 'v', (vm, s, v) => vm.memWrite(s, 'j', vm.allocHandle({ has: true, val: vm.memRead(v, t) }))).id);
        addM(meta, 'has_value', [], 'b', (vm, s) => vm.handles.get(vm.memRead(s, 'j')).has ? 1 : 0);
        addM(meta, 'value', [], t, (vm, s) => { const o = vm.handles.get(vm.memRead(s, 'j')); if (!o.has) vm.throwNative('Cstd::runtime_error', 'bad_optional_access'); return o.val; });
        addM(meta, 'operator*', [], t, (vm, s) => vm.handles.get(vm.memRead(s, 'j')).val);
        meta.boolConv = addM(meta, '__bool', [], 'b', (vm, s) => vm.handles.get(vm.memRead(s, 'j')).has ? 1 : 0);
        return key;
      });
      this.stlTemplates.set('pair', (targs, key) => {
        const aT = targs[0].tid, bT = targs[1].tid, aSz = Math.max(4, this.sizeofT(aT)), bSz = Math.max(4, this.sizeofT(bT));
        const meta = { kind: 'struct', name: key, size: aSz + bSz, align: 4, fields: new Map(), fieldList: [], bases: [], vtable: [], ctors: [], dtor: 0, methods: new Map(), convOps: new Map() };
        meta.fields.set('first', { name: 'first', off: 0, tid: aT }); meta.fields.set('second', { name: 'second', off: aSz, tid: bT });
        this.typeMeta.set(key, meta); meta.ctors.push(addM(meta, 'pair', ['RK' + aT, 'RK' + bT], 'v', (vm, s, a, b) => { vm.memWrite(s, aT, vm.memRead(a, aT)); vm.memWrite(s + aSz, bT, vm.memRead(b, bT)); }).id);
        return key;
      });
      this.stlTemplates.set('unique_ptr', (targs, key) => {
        const t = targs[0].tid, pT = 'P' + t, { meta } = addC(stdNs, key); this.typeMeta.set(key, meta); stdNs.types.delete(key);
        meta.ctors.push(addM(meta, 'unique_ptr', [], 'v', (vm, s) => vm.memWrite(s, 'j', 0)).id, addM(meta, 'unique_ptr', [pT], 'v', (vm, s, p) => vm.memWrite(s, 'j', p)).id);
        meta.dtor = addM(meta, '~unique_ptr', [], 'v', (vm, s) => { const p = vm.memRead(s, 'j'); if (p) vm.heapFree(p, false); }).id;
        addM(meta, 'get', [], pT, (vm, s) => vm.memRead(s, 'j')); addM(meta, 'operator*', [], 'R' + t, (vm, s) => vm.memRead(s, 'j')); addM(meta, 'operator->', [], pT, (vm, s) => vm.memRead(s, 'j'));
        return key;
      });
      this.stlTemplates.set('shared_ptr', (targs, key) => {
        const t = targs[0].tid, pT = 'P' + t, { meta } = addC(stdNs, key); this.typeMeta.set(key, meta); stdNs.types.delete(key);
        meta.ctors.push(addM(meta, 'shared_ptr', [], 'v', (vm, s) => vm.memWrite(s, 'j', vm.allocHandle({ ptr: 0, rc: 0 }))).id, addM(meta, 'shared_ptr', [pT], 'v', (vm, s, p) => vm.memWrite(s, 'j', vm.allocHandle({ ptr: p, rc: 1 }))).id, addM(meta, 'shared_ptr', ['RK' + key], 'v', (vm, s, o) => { const id = vm.memRead(o, 'j'), cb = vm.handles.get(id); if (cb) cb.rc++; vm.memWrite(s, 'j', id); }).id);
        meta.dtor = addM(meta, '~shared_ptr', [], 'v', (vm, s) => { const cb = vm.handles.get(vm.memRead(s, 'j')); if (cb && --cb.rc === 0 && cb.ptr) vm.heapFree(cb.ptr, false); }).id;
        addM(meta, 'use_count', [], 'i', (vm, s) => vm.handles.get(vm.memRead(s, 'j'))?.rc || 0); addM(meta, 'get', [], pT, (vm, s) => vm.handles.get(vm.memRead(s, 'j'))?.ptr || 0);
        addM(meta, 'operator*', [], 'R' + t, (vm, s) => vm.handles.get(vm.memRead(s, 'j')).ptr); addM(meta, 'operator->', [], pT, (vm, s) => vm.handles.get(vm.memRead(s, 'j')).ptr);
        return key;
      });
      for (const mk of ['make_unique', 'make_shared']) {
        this.stlFnTemplates.set(mk, (ta, a) => {
          const t = ta[0].tid, sm = mk === 'make_unique' ? 'unique_ptr' : 'shared_ptr', sTid = this.instantiateClassTpl(sm, [{ isType: true, tid: t }]);
          return regN(mk, `${mk}_${t}`, a.map(x => x.tid), sTid, (vm, ...vs) => { const p = vm.heapAlloc(Math.max(4, this.sizeofT(t)), false); if (vs.length === 1) vm.memWrite(p, t, vs[0]); return sm === 'unique_ptr' ? p : vm.allocHandle({ ptr: p, rc: 1 }); });
        });
      }

      // <random>
      for (const eng of ['default_random_engine', 'mt19937']) {
        const { meta: em } = addC(stdNs, eng), cf = addM(em, eng, ['j'], 'v', (vm, s, seed = 5489) => vm.memWrite(s, 'j', seed), 0); em.ctors.push(cf.id);
        addM(em, 'operator()', [], 'j', (vm, s) => { let x = vm.memRead(s, 'j') || 1; x ^= x << 13; x ^= x >>> 17; x ^= x << 5; vm.memWrite(s, 'j', x >>> 0); return x >>> 0; });
      }
      this.stlTemplates.set('uniform_int_distribution', (ta, key) => {
        const t = ta[0]?.tid || 'i', { meta } = addC(stdNs, key); this.typeMeta.set(key, meta); stdNs.types.delete(key);
        meta.ctors.push(addM(meta, 'uniform_int_distribution', [t, t], 'v', (vm, s, lo = 0, hi = 100) => vm.memWrite(s, 'j', vm.allocHandle({ lo, hi })), 0).id);
        addM(meta, 'operator()', ['z'], t, (vm, s) => { const d = vm.handles.get(vm.memRead(s, 'j')); return Math.floor(Math.random() * (d.hi - d.lo + 1)) + d.lo; });
        return key;
      });

      // <algorithm>, <ranges>, <cmath>, <iomanip>
      const regAlgo = (ns) => {
        this.stlFnTemplates.set('sort', (_, a) => {
          const im = this.typeMeta.get(baseT(a[0]?.tid || '')) || { elemTid: 'i', elemSz: 4 }, eT = im.elemTid, sz = im.elemSz, cT = a[2]?.tid;
          const opC = cT && isClass(cT) ? this.typeMeta.get(baseT(cT))?.methods.get('operator()')?.[0] : null;
          return regN('sort', 'sort_' + eT, a.length === 3 ? [a[0].tid, a[1].tid, a[2].tid] : [a[0].tid, a[1].tid], 'v', (vm, b, e, cmp = 0) => {
            const arr = []; for (let p = b; p < e; p += sz) arr.push(vm.memRead(p, eT));
            if (cmp) arr.sort((x, y) => (opC ? vm.callSync(opC.id, [cmp, x, y]) : vm.callSync(cmp, [x, y])) ? -1 : 1);
            else arr.sort((x, y) => x < y ? -1 : x > y ? 1 : 0);
            for (let i = 0; i < arr.length; i++) vm.memWrite(b + i * sz, eT, arr[i]);
          });
        });
        addF(ns, 'sort', ['z', 'z'], 'v', (vm, b, e) => { const arr = []; for (let p = b; p < e; p += 4) arr.push(vm.memRead(p, 'i')); arr.sort((x, y) => x - y); for (let i = 0; i < arr.length; i++) vm.memWrite(b + i * 4, 'i', arr[i]); });
        addF(ns, 'reverse', ['z', 'z'], 'v', (vm, b, e) => { const n = ((e - b) / 4) | 0; for (let i = 0; i < (n >> 1); i++) { const p1 = b + i * 4, p2 = b + (n - 1 - i) * 4, t = vm.memRead(p1, 'i'); vm.memWrite(p1, 'i', vm.memRead(p2, 'i')); vm.memWrite(p2, 'i', t); } });
        addF(ns, 'find', ['z', 'z', 'i'], 'z', (vm, b, e, val) => { for (let p = b; p < e; p += 4) if (vm.memRead(p, 'i') === val) return p; return e; });
        addF(ns, 'accumulate', ['z', 'z', 'i'], 'i', (vm, b, e, init) => { let a = init; for (let p = b; p < e; p += 4) a += vm.memRead(p, 'i'); return a; });
        addF(ns, 'min', ['i', 'i'], 'i', (vm, a, b) => a < b ? a : b); addF(ns, 'max', ['i', 'i'], 'i', (vm, a, b) => a > b ? a : b);
        addF(ns, 'min', ['d', 'd'], 'd', (vm, a, b) => a < b ? a : b); addF(ns, 'max', ['d', 'd'], 'd', (vm, a, b) => a > b ? a : b);
      };
      regAlgo(stdNs); regAlgo(rangesNs);
      for (const m of ['sqrt', 'sin', 'cos', 'tan', 'abs', 'floor', 'ceil', 'round', 'log', 'log10', 'exp']) addF(stdNs, m, ['d'], 'd', (vm, x) => Math[m](x));
      addF(stdNs, 'pow', ['d', 'd'], 'd', (vm, a, b) => Math.pow(a, b)); addF(stdNs, 'abs', ['i'], 'i', (vm, x) => Math.abs(x) | 0);
      addF(stdNs, 'round_to', ['d', 'i'], 'd', (vm, v, n) => Number(v.toFixed(n)));

      const mkMp = (n, ps, fn) => addF(stdNs, n, ps, manipT, (vm, ...a) => vm.allocHandle((v, s, st) => fn(st, ...a)));
      mkMp('setw', ['i'], (st, w) => { st.width = w; }); mkMp('setprecision', ['i'], (st, p) => { st.prec = p; });
      const fA = this.allocStatic(4, 4), lA = this.allocStatic(4, 4), rA = this.allocStatic(4, 4), bA = this.allocStatic(4, 4);
      stdNs.vars.set('fixed', { mode: 0, off: fA, tid: manipT }); stdNs.vars.set('left', { mode: 0, off: lA, tid: manipT });
      stdNs.vars.set('right', { mode: 0, off: rA, tid: manipT }); stdNs.vars.set('boolalpha', { mode: 0, off: bA, tid: manipT });
      Object.assign(this.streamInitAddrs, { fixedAddr: fA, leftAddr: lA, rightAddr: rA, boolAlphaAddr: bA });
      if (this.mods.has('std')) this.rootScope.usings.push(stdNs);
      if (this.mods.has('PPP')) this.rootScope.usings.push(pppNs);
    }
  }

  const INFIX_BP = {
    ',': [1, 2], '=': [3, 2], '+=': [3, 2], '-=': [3, 2], '*=': [3, 2], '/=': [3, 2], '%=': [3, 2], '<<=': [3, 2], '>>=': [3, 2], '&=': [3, 2], '^=': [3, 2], '|=': [3, 2],
    '?': [4, 3], '||': [5, 6], '&&': [7, 8], '|': [9, 10], '^': [11, 12], '&': [13, 14], '==': [15, 16], '!=': [15, 16],
    '<': [17, 18], '<=': [17, 18], '>': [17, 18], '>=': [17, 18], '<=>': [17, 18], '<<': [19, 20], '>>': [19, 20], '+': [21, 22], '-': [21, 22], '*': [23, 24], '/': [23, 24], '%': [23, 24]
  };

  // 5. POLYMORPHIC GENERATOR VM
  class VM {
    constructor(prog, opts) {
      this.prog = prog; this.opts = opts;
      this.mem = new ArrayBuffer(opts.memBytes || 2 * 1024 * 1024); this.dv = new DataView(this.mem); this.u8 = new Uint8Array(this.mem); this.shadow = new Uint8Array(this.mem.byteLength);
      this.allocs = new Map(); this.handles = new Map(); this.nextHandle = 1; this.ubWarnings = []; this.vfs = opts.vfs ? { ...opts.vfs } : {};
      this.heapPtr = 0x040000; this.heapEnd = 0x13FFFF; this.stackBase = 0x140000; this.fp = this.stackBase; this.sp = this.stackBase; this.tempCstrPtr = 0x000100;
      for (let i = 0; i < prog.roBytes.length; i++) { this.u8[prog.staticBase + i] = prog.roBytes[i]; this.shadow[prog.staticBase + i] = 1; }
      this.stdout = ''; this.stderr = ''; this.stdinBuf = opts.stdin || ''; this.stdinClosed = !!opts.batchStdin;
      this.opStack = []; this.frames = []; this.exVal = null; this.exTid = ''; this.steps = 0; this.pc = 0;
      const a = prog._streamAddrs || {};
      if (a.coutAddr) this.memWrite(a.coutAddr, 'j', this.allocHandle({ kind: 'cout', width: 0, prec: 6, fixed: false, fill: ' ', left: false, boolalpha: false }));
      if (a.cerrAddr) this.memWrite(a.cerrAddr, 'j', this.allocHandle({ kind: 'cerr', width: 0, prec: 6, fixed: false, fill: ' ', left: false, boolalpha: false }));
      if (a.cinAddr) this.memWrite(a.cinAddr, 'j', this.allocHandle({ kind: 'cin', buf: this.stdinBuf, pos: 0, fail: false, eof: false }));
      if (a.endlAddr) this.memWrite(a.endlAddr, 'j', this.allocHandle((vm) => { vm.stdout += '\n'; }));
      if (a.fixedAddr) this.memWrite(a.fixedAddr, 'j', this.allocHandle((vm, s, st) => { st.fixed = true; }));
      if (a.leftAddr) this.memWrite(a.leftAddr, 'j', this.allocHandle((vm, s, st) => { st.left = true; }));
      if (a.rightAddr) this.memWrite(a.rightAddr, 'j', this.allocHandle((vm, s, st) => { st.left = false; }));
      if (a.boolAlphaAddr) this.memWrite(a.boolAlphaAddr, 'j', this.allocHandle((vm, s, st) => { st.boolalpha = true; }));
    }
    allocHandle(obj) { const id = this.nextHandle++; this.handles.set(id, obj); return id; }
    heapAlloc(sz, isArr) { sz = Math.max(4, alignUp(sz, 4)); if (this.heapPtr + sz >= this.heapEnd) this.throwNative('Cstd::bad_alloc', 'Heap exhausted'); const p = this.heapPtr; this.heapPtr += sz; this.allocs.set(p, { size: sz, isArray: isArr, freed: false }); this.u8.fill(0, p, p + sz); this.shadow.fill(1, p, p + sz); return p; }
    heapFree(p, isArr) { if (!p) return; const a = this.allocs.get(p); if (!a) { this.ubWarnings.push(`Invalid delete on 0x${p.toString(16)}`); return; } if (a.freed) throw new RuntimeTrap('Double free', this.curLine()); if (a.isArray !== isArr) this.ubWarnings.push(`Mismatched delete/delete[]`); a.freed = true; this.shadow.fill(2, p, p + a.size); }
    checkAddr(a) { if (a === 0) throw new RuntimeTrap('Null pointer dereference', this.curLine()); if (a < 0 || a >= this.mem.byteLength) throw new RuntimeTrap(`Segfault at 0x${a.toString(16)}`, this.curLine()); if (this.shadow[a] === 2) throw new RuntimeTrap('Use-after-free detected', this.curLine()); }
    memRead(a, tid) {
      this.checkAddr(a); const t = baseT(tid);
      if (t === 'b' || t === 'h') return this.dv.getUint8(a); if (t === 'c' || t === 'a') return this.dv.getInt8(a);
      if (t === 's') return this.dv.getInt16(a, true); if (t === 't') return this.dv.getUint16(a, true);
      if (t === 'i') return this.dv.getInt32(a, true); if (t === 'x') return this.dv.getBigInt64(a, true);
      if (t === 'y') return this.dv.getBigUint64(a, true); if (t === 'f') return this.dv.getFloat32(a, true);
      if (t === 'd') return this.dv.getFloat64(a, true); return this.dv.getUint32(a, true);
    }
    memWrite(a, tid, v) {
      this.checkAddr(a); const t = baseT(tid);
      if (t === 'b') this.dv.setUint8(a, v ? 1 : 0); else if (t === 'h') this.dv.setUint8(a, Number(v));
      else if (t === 'c' || t === 'a') this.dv.setInt8(a, Number(v)); else if (t === 's') this.dv.setInt16(a, Number(v), true);
      else if (t === 't') this.dv.setUint16(a, Number(v), true); else if (t === 'i') this.dv.setInt32(a, Number(v), true);
      else if (t === 'x') this.dv.setBigInt64(a, BigInt(v), true); else if (t === 'y') this.dv.setBigUint64(a, BigInt(v), true);
      else if (t === 'f') this.dv.setFloat32(a, Number(v), true); else if (t === 'd') this.dv.setFloat64(a, Number(v), true);
      else this.dv.setUint32(a, Number(v) >>> 0, true); this.shadow[a] = 1;
    }
    memcpy(d, s, sz) { this.checkAddr(d); this.checkAddr(s); this.u8.copyWithin(d, s, s + sz); this.shadow.fill(1, d, d + sz); }
    readCStr(a) { if (!a) return ''; let s = ''; while (this.u8[a] !== 0 && a < this.mem.byteLength) s += String.fromCharCode(this.u8[a++]); return s; }
    allocTempCStr(s) { const a = this.tempCstrPtr; for (let i = 0; i < s.length; i++) this.u8[a + i] = s.charCodeAt(i) & 0xff; this.u8[a + s.length] = 0; this.shadow.fill(1, a, a + s.length + 1); return a; }
    curLine() { return this.prog.lineMap[this.pc] || 0; }
    throwNative(tid, msg) { const h = this.allocHandle(msg), addr = this.heapAlloc(4, false); this.memWrite(addr, 'j', h); this.exVal = addr; this.exTid = tid; throw { __cppEx: true }; }
    callSync(fnId, args) { if (fnId < 0) return this.prog.nativeMap.get(fnId)(this, ...args); const fn = this.prog.funcs[fnId], bd = this.frames.length, sv = this.pc; this.pushFrame(fn, args); while (this.frames.length > bd) this.stepOne(); this.pc = sv; return fn.ret !== 'v' ? this.opStack.pop() : undefined; }
    sizeofT(t) { const b = baseT(t); return PRIM_SIZE[b] !== undefined ? PRIM_SIZE[b] : (b[0] === 'P' || b[0] === 'F') ? 4 : (this.prog.typeMeta.get(b)?.size || 4); }

    pushFrame(fn, args) {
      const pFp = this.fp, pSp = this.sp; this.fp = this.sp; this.sp = alignUp(this.fp + fn.localsSize + 64, 8); this.shadow.fill(1, this.fp, this.sp);
      let off = 0, sIdx = 0; if (fn.isMethod || fn.isCtor || fn.isDtor) { this.memWrite(this.fp, 'j', args[0]); off = 4; sIdx = 1; }
      for (let i = 0; i < fn.params.length; i++) {
        const pt = fn.params[i], sT = isRef(pt) ? 'j' : pt, sz = Math.max(4, this.sizeofT(sT)); off = alignUp(off, Math.max(4, sz));
        if (isClass(sT) && !this.prog.typeMeta.get(baseT(sT))?.isNativeHandle) this.memcpy(this.fp + off, args[sIdx + i], sz); else this.memWrite(this.fp + off, sT, args[sIdx + i]);
        off += sz;
      }
      this.frames.push({ fn, retPc: this.pc, prevFp: pFp, prevSp: pSp, scopes: [[]], catches: [] }); this.pc = fn.pc;
    }
    runMini(startPc) { this.pc = startPc; this.frames.push({ fn: { localsSize: 0 }, retPc: -1, prevFp: this.fp, prevSp: this.sp, scopes: [[]], catches: [] }); while (this.frames.length > 0) this.stepOne(); return this.opStack.pop(); }

    *execute() {
      const { initFn, mainFn } = this.prog;
      try {
        if (initFn) { this.pushFrame(initFn, []); while (this.frames.length > 0) { if (++this.steps > this.opts.maxSteps) throw new RuntimeTrap('Step limit exceeded', this.curLine()); this.stepOne(); } }
        this.pc = -1; this.pushFrame(mainFn, []); let lastLn = -1;
        while (this.frames.length > 0) {
          if (++this.steps > this.opts.maxSteps) throw new RuntimeTrap('Step limit exceeded', this.curLine());
          const prevOut = this.stdout;
          try { this.stepOne(); }
          catch (ex) {
            if (ex && ex.__needInput) {
              const inp = yield { status: 'input', line: this.curLine(), stdout: this.stdout, stderr: this.stderr, snapshot: { callStack: this.frames.map(f => f.fn.name), ubWarnings: this.ubWarnings, vfs: this.vfs } };
              const ch = this.handles.get(this.memRead(this.prog._streamAddrs.cinAddr, 'j'));
              if (inp === null || inp === undefined) this.stdinClosed = true; else ch.buf += String(inp) + '\n';
              continue;
            }
            if (ex && ex.__cppEx) this.handleException(); else throw ex;
          }
          const ln = this.curLine();
          if (ln !== lastLn || this.stdout !== prevOut) { lastLn = ln; yield { status: 'step', line: ln, stdout: this.stdout, stderr: this.stderr, snapshot: { callStack: this.frames.map(f => f.fn.name), ubWarnings: this.ubWarnings, vfs: this.vfs } }; }
        }
        let leak = 0; for (const [, a] of this.allocs) if (!a.freed) leak += a.size; if (leak > 0) this.ubWarnings.push(`Memory leak: ${leak} bytes`);
        yield { status: 'done', line: 0, stdout: this.stdout, stderr: this.stderr, exitCode: this.opStack.length ? Number(this.opStack.pop()) : 0, snapshot: { ubWarnings: this.ubWarnings, vfs: this.vfs } };
      } catch (e) {
        this.stderr += `\nRuntime Error: ${e instanceof RuntimeTrap ? `${e.message} (line ${e.line})` : (e.message || String(e))}\n`;
        yield { status: 'error', line: this.curLine(), stdout: this.stdout, stderr: this.stderr, exitCode: 1, snapshot: { ubWarnings: this.ubWarnings, vfs: this.vfs } };
      }
    }

    unwindScope(list) { for (let i = list.length - 1; i >= 0; i--) this.callSync(list[i].dtor, [list[i].addr]); }
    handleException() {
      while (this.frames.length > 0) {
        const fr = this.frames[this.frames.length - 1];
        if (fr.catches.length > 0) {
          const c = fr.catches.pop(), h = c.handlers.find(x => x.tid === '...' || x.tid === this.exTid);
          if (h) { while (fr.scopes.length > c.scopeDepth) this.unwindScope(fr.scopes.pop()); if (h.off >= 0) this.memWrite(this.fp + h.off, 'j', this.exVal); this.pc = h.pc; return; }
        }
        while (fr.scopes.length > 0) this.unwindScope(fr.scopes.pop()); this.fp = fr.prevFp; this.sp = fr.prevSp; this.frames.pop();
      }
      const msg = typeof this.exVal === 'number' ? (this.handles.get(this.memRead(this.exVal, 'j')) || this.exTid) : this.exTid;
      throw new RuntimeTrap(`Uncaught C++ exception (${this.exTid}): ${msg}`, this.curLine());
    }

    stepOne() {
      const svPc = this.pc, ins = this.prog.bc[this.pc++]; if (!ins) { this.frames.pop(); return; }
      const [op, a, b] = ins, fr = this.frames[this.frames.length - 1], st = this.opStack;
      switch (op) {
        case 'LIT': st.push(a); break;
        case 'LOAD': st.push(this.memRead(st.pop(), a)); break;
        case 'STORE': { const val = st.pop(), addr = st.pop(); if (isClass(a) && !this.prog.typeMeta.get(baseT(a))?.isNativeHandle) this.memcpy(addr, val, this.sizeofT(a)); else this.memWrite(addr, a, val); st.push(addr); break; }
        case 'LEA': st.push(a === 0 ? b : a === 1 ? (this.fp + b) : (st.pop() + b)); break;
        case 'STK': if (a === 0) st.push(st[st.length - 1]); else if (a === 1) st.pop(); else { const x = st.pop(), y = st.pop(); st.push(x, y); } break;
        case 'BIN': { const r = st.pop(), l = st.pop(); st.push(this.evalBin(a, b, l, r)); break; }
        case 'UN': {
          const v = st.pop();
          if (a === '-') st.push(-v); else if (a === '~') st.push(~v); else if (a === '!') st.push(v ? 0 : 1);
          else if (a === 'pre++' || a === 'pre--') { const c = this.memRead(v, b), d = isPtr(b) ? this.sizeofT(deref(b)) : 1; this.memWrite(v, b, a === 'pre++' ? c + d : c - d); st.push(v); }
          else if (a === 'post++' || a === 'post--') { const c = this.memRead(v, b), d = isPtr(b) ? this.sizeofT(deref(b)) : 1; this.memWrite(v, b, a === 'post++' ? c + d : c - d); st.push(c); }
          else if (a.startsWith('cast:')) { const to = a.slice(5); st.push(to === 'b' ? (v ? 1 : 0) : (to === 'x' || to === 'y') ? BigInt(Math.trunc(Number(v))) : (to === 'd' || to === 'f') ? Number(v) : to === 'i' ? (Number(v) | 0) : to === 'j' ? (Number(v) >>> 0) : Number(v)); }
          break;
        }
        case 'JMP': this.pc = a; break;
        case 'JZ': { const c = st.pop(); if (b ? !!c : !c) this.pc = a; break; }
        case 'CALL': {
          const args = st.splice(st.length - b, b);
          if (a < 0) { try { const r = this.prog.nativeMap.get(a)(this, ...args); if (r !== undefined) st.push(r); } catch (ex) { if (ex && ex.__needInput) { this.pc = svPc; st.push(...args); } throw ex; } }
          else this.pushFrame(this.prog.funcs[a], args); break;
        }
        case 'VCALL': { const args = st.splice(st.length - b, b), vp = this.memRead(args[0], 'j'); this.pushFrame(this.prog.funcs[this.memRead(vp + a * 4, 'i')], args); break; }
        case 'ICALL': { const fnId = st.pop(), args = st.splice(st.length - a, a); if (fnId < 0) { const r = this.prog.nativeMap.get(fnId)(this, ...args); if (r !== undefined) st.push(r); } else this.pushFrame(this.prog.funcs[fnId], args); break; }
        case 'RET': { const rv = a ? st.pop() : undefined; while (fr.scopes.length > 0) this.unwindScope(fr.scopes.pop()); this.fp = fr.prevFp; this.sp = fr.prevSp; this.pc = fr.retPc; this.frames.pop(); if (a) st.push(rv); break; }
        case 'SCOPE': { if (a === 0) fr.scopes.push([]); else if (a === 1) fr.scopes[fr.scopes.length - 1].push({ addr: st.pop(), dtor: b }); else if (a === 2) this.unwindScope(fr.scopes.pop()); else if (a === 3) while (fr.scopes.length > b) this.unwindScope(fr.scopes.pop()); break; }
        case 'EX': { if (a === 0) fr.catches.push({ handlers: b, scopeDepth: fr.scopes.length }); else if (a === 1) fr.catches.pop(); else if (a === 2) { this.exVal = st.pop(); this.exTid = b; throw { __cppEx: true }; } break; }
      }
    }

    evalBin(op, tid, l, r) {
      if (tid === 'x' || tid === 'y') {
        const bl = BigInt(l), br = BigInt(r);
        switch (op) { case '+': return bl + br; case '-': return bl - br; case '*': return bl * br; case '/': if (br === 0n) throw new RuntimeTrap('Division by zero', this.curLine()); return bl / br; case '%': return bl % br; case '&': return bl & br; case '|': return bl | br; case '^': return bl ^ br; case '<<': return bl << br; case '>>': return bl >> br; case '==': return bl === br ? 1 : 0; case '!=': return bl !== br ? 1 : 0; case '<': return bl < br ? 1 : 0; case '<=': return bl <= br ? 1 : 0; case '>': return bl > br ? 1 : 0; case '>=': return bl >= br ? 1 : 0; }
      }
      switch (op) {
        case '+': return tid === 'i' ? (l + r) | 0 : tid === 'j' ? (l + r) >>> 0 : l + r;
        case '-': return tid === 'i' ? (l - r) | 0 : tid === 'j' ? (l - r) >>> 0 : l - r;
        case '*': return tid === 'i' ? Math.imul(l, r) : tid === 'j' ? Math.imul(l, r) >>> 0 : l * r;
        case '/': if (r === 0 && isInt(tid)) throw new RuntimeTrap('Division by zero', this.curLine()); return isInt(tid) ? ((l / r) | 0) : l / r;
        case '%': if (r === 0) throw new RuntimeTrap('Modulo by zero', this.curLine()); return (l % r) | 0;
        case '&': return l & r; case '|': return l | r; case '^': return l ^ r; case '<<': return l << r; case '>>': return tid === 'j' ? l >>> r : l >> r;
        case '==': return l === r ? 1 : 0; case '!=': return l !== r ? 1 : 0; case '<': return l < r ? 1 : 0; case '<=': return l <= r ? 1 : 0; case '>': return l > r ? 1 : 0; case '>=': return l >= r ? 1 : 0; case '<=>': return l < r ? -1 : l > r ? 1 : 0;
      }
      return 0;
    }
  }

  if (typeof module !== 'undefined' && module.exports) module.exports = CppEngine;
  else root.CppEngine = CppEngine;
})(typeof globalThis !== 'undefined' ? globalThis : this);
