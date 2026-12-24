/*!
 * CppEngine.js - Single-File Extreme Low-Code C++20 / PPP3rd Compiler & VM
 * Pure JS (No WASM), 1-Pass Pratt-to-Bytecode, ArrayBuffer + UB Sanitizer
 */
(function (root) {
  'use strict';

  class CompileError extends Error {
    constructor(msg, tok) { super(msg); this.line = tok ? tok[2] : 1; this.col = tok ? tok[3] : 1; }
  }
  class RuntimeTrap extends Error {
    constructor(msg, line = 0) { super(msg); this.line = line; }
  }
  const alignUp = (v, a) => (v + a - 1) & ~(a - 1);

  // ============================================================================
  // 1. LEXER & PREPROCESSOR
  // ============================================================================
  const RX_TOK = /\s+|\/\/[^\n]*|\/\*[\s\S]*?\*\/|R"([^()\s\\]*)\([\s\S]*?\)\1"|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|0[xX][0-9a-fA-F']+[uUlL]*|0[bB][01']+[uUlL]*|\d[\d']*(?:\.[\d']*)?(?:[eE][+-]?\d+)?[fFlLuU]*|\.\.\.|->\*|<<=|>>=|<=>|::|->|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||[+\-*\/%^&|~!=<>]=?|[{}()[\].,;:?#]|[a-zA-Z_]\w*/y;

  function unescapeStr(s) {
    return s.replace(/\\(x[0-9a-fA-F]{1,2}|[0-7]{1,3}|[nrtvbfae\\'"0?])/g, (_, c) => {
      const m = { n: '\n', r: '\r', t: '\t', v: '\v', b: '\b', f: '\f', a: '\x07', e: '\x1b', '\\': '\\', "'": "'", '"': '"', '0': '\0', '?': '?' };
      if (m[c] !== undefined) return m[c];
      return String.fromCharCode(c[0] === 'x' ? parseInt(c.slice(1), 16) : parseInt(c, 8));
    });
  }

  function lexLine(text, lineNo) {
    const out = [];
    RX_TOK.lastIndex = 0;
    while (RX_TOK.lastIndex < text.length) {
      const start = RX_TOK.lastIndex;
      const m = RX_TOK.exec(text);
      if (!m) throw new CompileError(`Unexpected character '${text[start]}'`, ['', '', lineNo, start + 1]);
      const raw = m[0];
      if (/^\s|^\/\/|^\/\*/.test(raw)) continue;
      const col = start + 1;
      if (raw[0] === 'R' && raw[1] === '"') {
        const idx = raw.indexOf('(');
        out.push(['S', raw.slice(idx + 1, raw.length - idx), lineNo, col]);
      } else if (raw[0] === '"') out.push(['S', unescapeStr(raw.slice(1, -1)), lineNo, col]);
      else if (raw[0] === "'") out.push(['C', unescapeStr(raw.slice(1, -1)).charCodeAt(0) || 0, lineNo, col]);
      else if (/^\d/.test(raw) || (raw[0] === '.' && /\d/.test(raw[1] || ''))) out.push(['N', raw.replace(/'/g, ''), lineNo, col]);
      else if (/^[a-zA-Z_]/.test(raw)) out.push(['I', raw, lineNo, col]);
      else out.push(['O', raw, lineNo, col]);
    }
    return out;
  }

  function lex(src) {
    let clean = src.replace(/\\\r?\n/g, '').replace(/\/\*[\s\S]*?\*\//g, m => m.replace(/[^\n]/g, ' '));
    return clean.split(/\r?\n/).map((l, i) => ({ line: i + 1, raw: l, toks: lexLine(l, i + 1) }));
  }

  function evalPPExpr(toks, macros) {
    const exp = [];
    for (let i = 0; i < toks.length; i++) {
      const t = toks[i];
      if (t[0] === 'I' && t[1] === 'defined') {
        let nm = toks[i + 1]?.[1] === '(' ? (i += 3, toks[i - 1]?.[1]) : (i += 1, toks[i]?.[1]);
        exp.push(['N', macros.has(nm) ? '1' : '0']);
      } else if (t[0] === 'I') {
        const m = macros.get(t[1]);
        exp.push(...(m && !m.params ? m.body : [['N', '0']]));
      } else exp.push(t);
    }
    try { return !!Function(`"use strict";return(${exp.map(t => t[0] === 'N' ? (parseInt(t[1], 0) || 0) : t[1]).join(' ') || 0});`)(); }
    catch { return false; }
  }

  function expandMacros(toks, macros, seen = new Set()) {
    const out = [];
    for (let i = 0; i < toks.length; i++) {
      const t = toks[i];
      if (t[0] === 'I' && macros.has(t[1]) && !seen.has(t[1])) {
        const m = macros.get(t[1]);
        if (!m.params) {
          seen.add(t[1]);
          out.push(...expandMacros(m.body.map(b => [b[0], b[1], t[2], t[3]]), macros, seen));
          seen.delete(t[1]);
          continue;
        }
        if (toks[i + 1]?.[1] === '(') {
          let j = i + 2, d = 1, cur = [], args = [];
          while (j < toks.length && d > 0) {
            const x = toks[j++];
            if (x[1] === '(') { d++; cur.push(x); }
            else if (x[1] === ')') { if (--d > 0) cur.push(x); }
            else if (x[1] === ',' && d === 1) { args.push(cur); cur = []; }
            else cur.push(x);
          }
          if (cur.length || args.length) args.push(cur);
          const rep = [];
          for (let k = 0; k < m.body.length; k++) {
            const b = m.body[k];
            if (b[1] === '#' && m.body[k + 1]?.[0] === 'I') {
              const pi = m.params.indexOf(m.body[k + 1][1]);
              if (pi >= 0) { rep.push(['S', (args[pi] || []).map(a => a[1]).join(' '), t[2], t[3]]); k++; continue; }
            }
            const pi = b[0] === 'I' ? m.params.indexOf(b[1]) : -1;
            if (pi >= 0) rep.push(...(args[pi] || []));
            else rep.push([b[0], b[1], t[2], t[3]]);
          }
          const pasted = [];
          for (let k = 0; k < rep.length; k++) {
            if (rep[k + 1]?.[1] === '##' && rep[k + 2]) {
              pasted.push(...lexLine(String(rep[k][1]) + String(rep[k + 2][1]), t[2]));
              k += 2;
            } else pasted.push(rep[k]);
          }
          seen.add(t[1]);
          out.push(...expandMacros(pasted, macros, seen));
          seen.delete(t[1]);
          i = j - 1;
          continue;
        }
      }
      out.push(t);
    }
    return out;
  }

  const STD_HEADERS = new Set([
    'iostream', 'iomanip', 'sstream', 'fstream', 'format', 'print', 'vector', 'string', 'string_view',
    'array', 'span', 'deque', 'list', 'stack', 'queue', 'map', 'unordered_map', 'set', 'unordered_set',
    'utility', 'tuple', 'optional', 'variant', 'memory', 'functional', 'algorithm', 'ranges', 'numeric',
    'cmath', 'cstring', 'cctype', 'cassert', 'limits', 'stdexcept', 'random', 'chrono', 'cstdint', 'cstdlib'
  ]);

  function preprocess(src, opts = {}, included = new Set()) {
    const lines = lex(src);
    const macros = opts._macros || new Map();
    const files = opts.files || {};
    const mods = opts._mods || new Set();
    const cond = [];
    const tokens = [];
    const active = () => cond.every(c => c.take);

    for (const ln of lines) {
      const t = ln.toks;
      if (t[0]?.[1] === '#') {
        const dir = t[1]?.[1] || '', rest = t.slice(2);
        if (dir === 'ifdef' || dir === 'ifndef') {
          const take = dir === 'ifdef' ? macros.has(rest[0]?.[1]) : !macros.has(rest[0]?.[1]);
          cond.push({ take: active() && take, done: take });
        } else if (dir === 'if') {
          const take = evalPPExpr(rest, macros);
          cond.push({ take: active() && take, done: take });
        } else if (dir === 'elif') {
          const top = cond[cond.length - 1];
          if (!top) throw new CompileError('Unexpected #elif', t[1]);
          const pAct = cond.slice(0, -1).every(c => c.take);
          const take = !top.done && evalPPExpr(rest, macros);
          top.take = pAct && take; top.done = top.done || take;
        } else if (dir === 'else') {
          const top = cond[cond.length - 1];
          if (!top) throw new CompileError('Unexpected #else', t[1]);
          top.take = cond.slice(0, -1).every(c => c.take) && !top.done; top.done = true;
        } else if (dir === 'endif') {
          if (!cond.pop()) throw new CompileError('Unexpected #endif', t[1]);
        } else if (!active()) continue;
        else if (dir === 'define') {
          const name = rest[0]?.[1];
          if (!name) continue;
          const after = ln.raw.slice(ln.raw.indexOf(name) + name.length);
          if (after[0] === '(' && rest[1]?.[1] === '(') {
            let k = 2, params = [];
            while (k < rest.length && rest[k][1] !== ')') { if (rest[k][0] === 'I') params.push(rest[k][1]); k++; }
            macros.set(name, { params, body: rest.slice(k + 1) });
          } else macros.set(name, { params: null, body: rest.slice(1) });
        } else if (dir === 'undef') macros.delete(rest[0]?.[1]);
        else if (dir === 'include') {
          let h = rest[0]?.[0] === 'S' ? rest[0][1] : (rest[0]?.[1] === '<' ? rest.slice(1, rest.findIndex(x => x[1] === '>')).map(x => x[1]).join('') : '');
          if (h === 'PPP.h' || h === 'PPPheaders.h' || h === 'PPP_support.h') { mods.add('std'); mods.add('PPP'); }
          else if (STD_HEADERS.has(h)) { mods.add('std'); mods.add(h); }
          else if (files[h] && !included.has(h)) {
            included.add(h);
            const inc = preprocess(files[h], { ...opts, _macros: macros, _mods: mods }, included);
            tokens.push(...inc.tokens.slice(0, -1));
          }
        }
        continue;
      }
      if (!active()) continue;
      if (t[0]?.[1] === 'import' && t[1]?.[0] === 'I') {
        mods.add(t[1][1]);
        if (t[1][1] === 'PPP') mods.add('std');
        continue;
      }
      tokens.push(...expandMacros(t, macros));
    }
    if (cond.length) throw new CompileError('Unterminated #if', tokens[tokens.length - 1]);
    tokens.push(['E', '', lines.length + 1, 1]);
    return { tokens, mods };
  }

  // ============================================================================
  // 2. TYPE SYSTEM HELPERS (Mangled Keys)
  // ============================================================================
  const PRIM = { void: 'v', bool: 'b', char: 'c', schar: 'a', uchar: 'h', short: 's', ushort: 't', int: 'i', uint: 'j', llong: 'x', ullong: 'y', float: 'f', double: 'd', nullptr_t: 'n' };
  const PRIM_SIZE = { v: 0, b: 1, c: 1, a: 1, h: 1, s: 2, t: 2, i: 4, j: 4, x: 8, y: 8, f: 4, d: 8, n: 4 };
  const isRef = t => t[0] === 'R' || t[0] === 'O';
  const stripRef = t => isRef(t) ? t.slice(1) : t;
  const isConst = t => t[0] === 'K';
  const stripK = t => t[0] === 'K' ? t.slice(1) : t;
  const baseT = t => stripK(stripRef(t));
  const isPtr = t => baseT(t)[0] === 'P';
  const deref = t => { const b = baseT(t); return b[0] === 'P' ? b.slice(1) : b[0] === 'A' ? b.slice(b.indexOf('_') + 1) : ''; };
  const isArr = t => baseT(t)[0] === 'A';
  const arrLen = t => { const b = baseT(t); return parseInt(b.slice(1, b.indexOf('_')), 10); };
  const isFuncPtr = t => baseT(t)[0] === 'F' || (isPtr(t) && deref(t)[0] === 'F');
  const isInt = t => 'bcahstijxy'.includes(baseT(t));
  const isFloat = t => 'fd'.includes(baseT(t));
  const isNum = t => isInt(t) || isFloat(t);
  const isClass = t => baseT(t)[0] === 'C';
  const encodeFnSig = (ret, params) => `F${ret}_${params.join(',')}E`;

  function parseFnSig(fTid) {
    const s = fTid[0] === 'P' ? fTid.slice(1) : fTid;
    const us = s.indexOf('_'), ret = s.slice(1, us), body = s.slice(us + 1, -1);
    if (!body) return { ret, params: [] };
    const params = [];
    let cur = '', d = 0;
    for (const ch of body) {
      if (ch === '<' || ch === 'F') d++;
      else if (ch === '>' || ch === 'E') d--;
      if (ch === ',' && d === 0) { params.push(cur); cur = ''; }
      else cur += ch;
    }
    if (cur) params.push(cur);
    return { ret, params };
  }

  function formatType(t) {
    if (!t) return '?';
    if (t[0] === 'K') return 'const ' + formatType(t.slice(1));
    if (t[0] === 'R') return formatType(t.slice(1)) + '&';
    if (t[0] === 'O') return formatType(t.slice(1)) + '&&';
    if (t[0] === 'P') return formatType(t.slice(1)) + '*';
    if (t[0] === 'A') { const u = t.indexOf('_'); return `${formatType(t.slice(u + 1))}[${t.slice(1, u)}]`; }
    if (t[0] === 'C') return t.slice(1);
    const rev = Object.entries(PRIM).find(([, v]) => v === t);
    return rev ? rev[0] : t;
  }

  // ============================================================================
  // 3. PUBLIC CppEngine WRAPPER
  // ============================================================================
  class CppEngine {
    constructor(opts = {}) {
      this.opts = {
        pppChecked: opts.pppChecked !== undefined ? opts.pppChecked : true,
        memBytes: opts.memBytes || 2 * 1024 * 1024,
        maxSteps: opts.maxSteps || 500000
      };
    }

    compile(code, opts = {}) {
      const diags = [];
      try {
        const { tokens, mods } = preprocess(code, { files: opts.files || {} });
        const prog = new Compiler(tokens, mods, this.opts).compileTU();
        return { ok: true, diags, prog };
      } catch (e) {
        diags.push({ sev: 'error', line: e instanceof CompileError ? e.line : 1, col: e instanceof CompileError ? e.col : 1, msg: e.message });
        return { ok: false, diags, prog: null };
      }
    }

    *run(prog, opts = {}) {
      yield* new VM(prog, { ...this.opts, ...opts }).execute();
    }

    exec(code, stdin = '', opts = {}) {
      const c = this.compile(code, opts);
      if (!c.ok) return { ok: false, diags: c.diags, stdout: '', stderr: c.diags.map(d => `Line ${d.line}: ${d.msg}`).join('\n'), exitCode: 1 };
      const gen = this.run(c.prog, { stdin, batchStdin: true, vfs: opts.vfs });
      let last = null;
      while (true) {
        const step = gen.next();
        last = step.value;
        if (step.done || !last || last.status === 'done' || last.status === 'error') break;
        if (last.status === 'input') return { ok: false, waitingInput: true, stdout: last.stdout, stderr: last.stderr, exitCode: 1 };
      }
      return {
        ok: last?.status === 'done' && last.exitCode === 0,
        diags: [], stdout: last?.stdout || '', stderr: last?.stderr || '',
        exitCode: last?.exitCode ?? 0, ubWarnings: last?.snapshot?.ubWarnings || [],
        vfs: last?.snapshot?.vfs
      };
    }
  }

  // ============================================================================
  // 4. COMPILER (1-Pass Pratt-to-Bytecode + Template Instantiation + DSL)
  // ============================================================================
  class Compiler {
    constructor(tokens, mods, opts) {
      this.T = tokens; this.p = 0; this.mods = mods; this.opts = opts;
      this.bc = []; this.lineMap = [];
      this.funcs = []; this.nativeMap = new Map(); this.typeMeta = new Map();
      this.roStrs = new Map(); this.roBytes = []; this.staticBase = 0x001000; this.staticPtr = 0x001000;
      this.globalInits = []; this.tplDepth = 0; this.lambdaCount = 0;
      this.rootScope = this.newScope(null, 'global');
      this.scope = this.rootScope; this.curFn = null;
      this.loopStack = []; this.scopeDepth = 0; this.labels = new Map(); this.pendingGotos = [];
      this.initStdAndPPP();
    }

    newScope(parent, kind = 'block', ns = '') {
      return { parent, kind, ns, vars: new Map(), types: new Map(), funcs: new Map(), tpls: new Map(), namespaces: new Map(), concepts: new Map(), usings: [] };
    }
    peek(off = 0) { return this.T[this.p + off] || ['E', '', 1, 1]; }
    next() { return this.T[this.p++] || ['E', '', 1, 1]; }
    eat(val) { if (this.peek()[1] === val) { this.p++; return true; } return false; }
    expect(val, msg) {
      const t = this.peek();
      if (t[1] !== val) throw new CompileError(msg || `Expected '${val}', got '${t[1]}'`, t);
      this.p++; return t;
    }
    err(msg, tok) { throw new CompileError(msg, tok || this.peek()); }

    emit(op, a = 0, b = 0, line) {
      const idx = this.bc.length;
      this.bc.push([op, a, b]);
      this.lineMap[idx] = line || this.peek()[2] || 1;
      return idx;
    }
    patch(idx, target) { this.bc[idx][1] = target; }

    captureSegment(fn) {
      const savedBc = this.bc, savedLm = this.lineMap;
      this.bc = []; this.lineMap = [];
      const res = fn();
      const seg = { bc: this.bc, lm: this.lineMap, res };
      this.bc = savedBc; this.lineMap = savedLm;
      return seg;
    }
    appendSegment(seg) {
      const base = this.bc.length;
      for (let i = 0; i < seg.bc.length; i++) {
        const ins = [...seg.bc[i]];
        if (ins[0] === 'JMP' || ins[0] === 'JZ') ins[1] += base;
        this.bc.push(ins);
        this.lineMap.push(seg.lm[i]);
      }
    }

    sizeofT(t) {
      const b = baseT(t);
      if (PRIM_SIZE[b] !== undefined) return PRIM_SIZE[b];
      if (b[0] === 'P' || b[0] === 'F') return 4;
      if (b[0] === 'A') { const u = b.indexOf('_'); return parseInt(b.slice(1, u), 10) * this.sizeofT(b.slice(u + 1)); }
      return this.typeMeta.get(b)?.size || 4;
    }
    alignofT(t) {
      const b = baseT(t);
      if (PRIM_SIZE[b] !== undefined) return Math.max(1, PRIM_SIZE[b]);
      if (b[0] === 'P' || b[0] === 'F') return 4;
      if (b[0] === 'A') return this.alignofT(b.slice(b.indexOf('_') + 1));
      return this.typeMeta.get(b)?.align || 4;
    }

    internStr(str) {
      if (this.roStrs.has(str)) return this.roStrs.get(str);
      const addr = this.staticPtr;
      for (let i = 0; i < str.length; i++) this.roBytes.push(str.charCodeAt(i) & 0xff);
      this.roBytes.push(0);
      this.staticPtr = alignUp(this.staticPtr + str.length + 1, 4);
      while (this.roBytes.length < this.staticPtr - this.staticBase) this.roBytes.push(0);
      this.roStrs.set(str, addr);
      return addr;
    }
    allocStatic(size, align = 4) {
      this.staticPtr = alignUp(this.staticPtr, align);
      const addr = this.staticPtr;
      this.staticPtr += size;
      while (this.roBytes.length < this.staticPtr - this.staticBase) this.roBytes.push(0);
      return addr;
    }
    allocLocal(tid) {
      const sz = Math.max(4, this.sizeofT(tid)), al = Math.max(4, this.alignofT(tid));
      this.curFn.localsSize = alignUp(this.curFn.localsSize, al);
      const off = this.curFn.localsSize;
      this.curFn.localsSize += sz;
      return off;
    }

    lookupVar(name) {
      for (let s = this.scope; s; s = s.parent) {
        if (s.vars.has(name)) return s.vars.get(name);
        for (const u of s.usings) if (u.vars.has(name)) return u.vars.get(name);
      }
      return null;
    }
    lookupType(name) {
      if (name.includes('::')) { const r = this.resolveQualified(name.split('::')); if (r?.type) return r.type; }
      for (let s = this.scope; s; s = s.parent) {
        if (s.types.has(name)) return s.types.get(name);
        for (const u of s.usings) if (u.types.has(name)) return u.types.get(name);
      }
      return null;
    }
    lookupFuncs(name) {
      const out = [];
      for (let s = this.scope; s; s = s.parent) {
        if (s.funcs.has(name)) out.push(...s.funcs.get(name));
        for (const u of s.usings) if (u.funcs.has(name)) out.push(...u.funcs.get(name));
      }
      return out;
    }
    lookupTpl(name) {
      const clean = name.replace(/^(?:std|PPP)::/, '');
      for (let s = this.scope; s; s = s.parent) {
        if (s.tpls.has(clean)) return s.tpls.get(clean);
        for (const u of s.usings) if (u.tpls.has(clean)) return u.tpls.get(clean);
      }
      return [];
    }
    resolveQualified(parts) {
      let cur = null;
      const first = parts[0];
      if (!first) cur = this.rootScope;
      else {
        for (let s = this.scope; s; s = s.parent) {
          if (s.namespaces.has(first)) { cur = s.namespaces.get(first); break; }
          if (s.types.has(first)) { const tid = s.types.get(first); cur = { typeScope: this.typeMeta.get(baseT(tid)), tid }; break; }
          for (const u of s.usings) {
            if (u.namespaces.has(first)) { cur = u.namespaces.get(first); break; }
            if (u.types.has(first)) { const tid = u.types.get(first); cur = { typeScope: this.typeMeta.get(baseT(tid)), tid }; break; }
          }
          if (cur) break;
        }
      }
      if (!cur) return null;
      for (let i = 1; i < parts.length; i++) {
        const seg = parts[i];
        if (cur.typeScope) {
          const m = cur.typeScope;
          if (i === parts.length - 1) return { funcs: m.methods.get(seg) || [], var: m.fields.get(seg)?.isStatic ? m.fields.get(seg) : null, enumVal: m.enumVals?.get(seg), enumTid: cur.tid };
          return null;
        }
        if (cur.namespaces.has(seg)) { cur = cur.namespaces.get(seg); continue; }
        if (i === parts.length - 1) return { type: cur.types.get(seg), funcs: cur.funcs.get(seg) || [], var: cur.vars.get(seg), tpls: cur.tpls.get(seg) || [], concept: cur.concepts.get(seg) };
        if (cur.types.has(seg)) { const tid = cur.types.get(seg); cur = { typeScope: this.typeMeta.get(baseT(tid)), tid }; continue; }
        return null;
      }
      return { ns: cur };
    }

    isDerived(dTid, bTid) {
      const m = this.typeMeta.get(baseT(dTid)), target = baseT(bTid);
      if (!m) return false;
      return m.bases.some(b => baseT(b.tid) === target || this.isDerived(b.tid, target));
    }

    rankArg(arg, paramTid) {
      let aTid = arg.tid;
      if (isArr(aTid) && !isRef(paramTid)) aTid = 'P' + aTid.slice(aTid.indexOf('_') + 1);
      if (isRef(paramTid)) {
        const pIn = paramTid.slice(1), pB = stripK(pIn), aB = baseT(aTid);
        if (paramTid[0] === 'R') {
          if (!isConst(pIn) && (arg.cat !== 1 || isConst(stripRef(aTid)))) return 99;
          if (aB === pB) return 0;
          if (isClass(aB) && isClass(pB) && this.isDerived(aB, pB)) return 2;
          if (isConst(pIn)) return this.rankArg({ tid: aTid, cat: 0, isZero: arg.isZero }, pB);
          return 99;
        }
        if (paramTid[0] === 'O') {
          if (arg.cat === 1) return 99;
          if (aB === pB) return 0;
          if (isClass(aB) && isClass(pB) && this.isDerived(aB, pB)) return 2;
          return this.rankArg({ tid: aTid, cat: 0, isZero: arg.isZero }, pB);
        }
      }
      const aB = baseT(aTid), pB = baseT(paramTid);
      if (aB === pB || pB === 'z') return 0;
      if (isPtr(aB) && isPtr(pB)) {
        const ad = deref(aB), pd = deref(pB);
        if (stripK(ad) === stripK(pd)) return (isConst(ad) && !isConst(pd)) ? 99 : 0;
        if (stripK(pd) === 'v' && (!isConst(ad) || isConst(pd))) return 2;
        if (isClass(ad) && isClass(pd) && this.isDerived(ad, pd)) return 2;
        return 99;
      }
      if ((aB === 'n' || arg.isZero) && isPtr(pB)) return 2;
      if ('bcahst'.includes(aB) && pB === 'i') return 1;
      if (aB === 'f' && pB === 'd') return 1;
      if (isNum(aB) && isNum(pB)) return 2;
      if (isPtr(aB) && pB === 'b') return 2;
      if (isClass(pB)) {
        const meta = this.typeMeta.get(pB);
        if (meta && meta.ctors.some(cid => { const fn = this.funcs[cid]; return fn && fn.params.length === 1 && this.rankArg(arg, fn.params[0]) < 3; })) return 3;
      }
      return 99;
    }

    resolveOverload(cands, args, name = '') {
      let best = null, bestR = null, tie = false;
      for (const fn of cands) {
        if (fn.isDeleted) continue;
        const pCount = fn.params.length, minArgs = fn.minArgs ?? pCount;
        if ((!fn.variadic && args.length > pCount) || args.length < minArgs) continue;
        const ranks = []; let ok = true;
        for (let i = 0; i < args.length; i++) {
          const pt = i < pCount ? fn.params[i] : '...';
          const r = pt === '...' ? 4 : this.rankArg(args[i], pt);
          if (r >= 99) { ok = false; break; }
          ranks.push(r);
        }
        if (!ok) continue;
        if (!best) { best = fn; bestR = ranks; tie = false; continue; }
        let better = false, worse = false;
        for (let i = 0; i < ranks.length; i++) {
          if (ranks[i] < bestR[i]) better = true;
          else if (ranks[i] > bestR[i]) worse = true;
        }
        if (better && !worse) { best = fn; bestR = ranks; tie = false; }
        else if (!better && !worse) tie = true;
        else if (better && worse) tie = true;
      }
      if (!best) this.err(`No matching function for call to '${name}(${args.map(a => formatType(a.tid)).join(', ')})'`);
      if (tie) this.err(`Ambiguous call to '${name}'`);
      return best;
    }

    emitCallArgs(fn, segs) {
      for (let i = 0; i < segs.length; i++) {
        const seg = segs[i];
        const pt = i < fn.params.length ? fn.params[i] : '...';
        this.appendSegment(seg);
        const r = seg.res;
        if (pt === '...') {
          if (r.cat !== 0 && !isClass(r.tid)) this.emit('LOAD', baseT(r.tid));
          continue;
        }
        if (isRef(pt)) {
          const pBase = baseT(pt);
          if (r.cat !== 1) {
            if (pBase === 'Cstd::string' && isPtr(r.tid) && stripK(deref(r.tid)) === 'c') {
              const tmpOff = this.allocLocal(pBase);
              const strMeta = this.typeMeta.get(pBase);
              const cstrCtor = strMeta.ctors.find(id => this.funcs[id].params[0] === 'PKc');
              this.emit('LEA', 1, tmpOff);
              this.emit('STK', 2);
              this.emit('CALL', cstrCtor, 2);
              this.emit('LEA', 1, tmpOff);
            } else if (isClass(pBase) && !this.typeMeta.get(pBase)?.isNativeHandle) {
              // User struct temp address already on stack
            } else {
              const tmpOff = this.allocLocal(pBase);
              this.emitCast(r.tid, pBase);
              this.emit('LEA', 1, tmpOff);
              this.emit('STK', 2);
              this.emit('STORE', pBase);
            }
          }
        } else {
          if (r.cat !== 0 && (!isClass(r.tid) || this.typeMeta.get(baseT(r.tid))?.isNativeHandle)) {
            if (!isArr(r.tid)) this.emit('LOAD', baseT(r.tid));
          }
          if (baseT(pt) === 'Cstd::string' && isPtr(r.tid) && stripK(deref(r.tid)) === 'c') {
            const tmpOff = this.allocLocal('Cstd::string');
            const cstrCtor = this.typeMeta.get('Cstd::string').ctors.find(id => this.funcs[id].params[0] === 'PKc');
            this.emit('LEA', 1, tmpOff);
            this.emit('STK', 2);
            this.emit('CALL', cstrCtor, 2);
            this.emit('LEA', 1, tmpOff);
          } else {
            this.emitCast(r.tid, pt);
          }
        }
      }
      if (fn.defSpans && segs.length < fn.params.length) {
        const savedP = this.p;
        for (let i = segs.length; i < fn.params.length; i++) {
          const sp = fn.defSpans[i];
          if (!sp) break;
          this.p = sp[0];
          const dr = this.rval(this.expr(2));
          this.emitCast(dr.tid, fn.params[i]);
        }
        this.p = savedP;
      }
    }

    isTypeStart() {
      const t = this.peek();
      if (t[0] !== 'I') return false;
      const kw = t[1];
      if (['const', 'constexpr', 'consteval', 'static', 'inline', 'virtual', 'unsigned', 'signed',
           'long', 'short', 'void', 'bool', 'char', 'int', 'float', 'double', 'auto',
           'struct', 'class', 'union', 'enum', 'typename'].includes(kw)) return true;
      if (this.peek(1)[1] === '::') {
        const parts = [];
        let k = 0;
        while (this.peek(k)[0] === 'I' && this.peek(k + 1)[1] === '::') { parts.push(this.peek(k)[1]); k += 2; }
        if (this.peek(k)[0] === 'I') parts.push(this.peek(k)[1]);
        const r = this.resolveQualified(parts);
        return !!(r && r.type);
      }
      return !!this.lookupType(kw);
    }

    parseType(allowVoid = true) {
      let isK = false, isU = false, isS = false, lCnt = 0, isSh = false, base = '';
      while (true) {
        const w = this.peek()[1];
        if (w === 'const') { this.p++; isK = true; }
        else if (w === 'unsigned') { this.p++; isU = true; }
        else if (w === 'signed') { this.p++; isS = true; }
        else if (w === 'long') { this.p++; lCnt++; }
        else if (w === 'short') { this.p++; isSh = true; }
        else if (w === 'typename') this.p++;
        else break;
      }
      const t = this.peek();
      if (t[1] === 'int') { this.p++; base = isU ? (lCnt >= 2 ? 'y' : 'j') : (lCnt >= 2 ? 'x' : 'i'); }
      else if (t[1] === 'char') { this.p++; base = isU ? 'h' : (isS ? 'a' : 'c'); }
      else if (t[1] === 'double') { this.p++; base = 'd'; }
      else if (t[1] === 'float') { this.p++; base = 'f'; }
      else if (t[1] === 'bool') { this.p++; base = 'b'; }
      else if (t[1] === 'void') { this.p++; if (!allowVoid) this.err('void not allowed'); base = 'v'; }
      else if (t[1] === 'auto') { this.p++; base = 'z'; }
      else if (t[1] === 'decltype') {
        this.p++; this.expect('(');
        const seg = this.captureSegment(() => this.expr());
        this.expect(')');
        base = seg.res.tid;
      } else if (isU || isS || lCnt || isSh) {
        base = isSh ? (isU ? 't' : 's') : lCnt >= 2 ? (isU ? 'y' : 'x') : isU ? 'j' : 'i';
      } else {
        const parts = [];
        if (this.eat('::')) parts.push('');
        parts.push(this.expect('I')[1]);
        while (this.eat('::')) parts.push(this.expect('I')[1]);
        const full = parts.join('::');
        if (this.peek()[1] === '<') {
          base = this.instantiateClassTpl(full, this.parseTemplateArgs());
        } else {
          const r = this.lookupType(full);
          if (!r) this.err(`Unknown type '${full}'`);
          base = r;
        }
      }
      if (this.eat('const')) isK = true;
      let tid = (isK && !isConst(base)) ? 'K' + base : base;
      while (true) {
        if (this.eat('*')) { tid = 'P' + tid; if (this.eat('const')) tid = 'K' + tid; }
        else if (this.eat('&&')) tid = 'O' + tid;
        else if (this.eat('&')) tid = 'R' + tid;
        else break;
      }
      return tid;
    }

    parseTemplateArgs() {
      this.expect('<');
      const args = [];
      while (this.peek()[1] !== '>' && this.peek()[1] !== '>>') {
        if (this.isTypeStart()) args.push({ isType: true, tid: this.parseType() });
        else { const v = this.evalConstExpr(() => this.expr(2)); args.push({ isType: false, val: v.val, tid: v.tid }); }
        if (!this.eat(',')) break;
      }
      if (this.peek()[1] === '>>') this.T[this.p] = ['O', '>', this.peek()[2], this.peek()[3]];
      else this.expect('>');
      return args;
    }

    snapshotState() { return { bcLen: this.bc.length, funcsLen: this.funcs.length, staticPtr: this.staticPtr, roLen: this.roBytes.length }; }
    restoreState(s) { this.bc.length = s.bcLen; this.lineMap.length = s.bcLen; this.funcs.length = s.funcsLen; this.staticPtr = s.staticPtr; this.roBytes.length = s.roLen; }

    evalConstExpr(fnParse) {
      const snap = this.snapshotState(), startPc = this.bc.length, oldFn = this.curFn;
      this.curFn = { id: -1, localsSize: 0 };
      const r = this.rval(fnParse());
      this.emit('RET', 1, 0);
      const miniBc = this.bc.slice(startPc);
      this.curFn = oldFn; this.restoreState(snap);
      if (r.ce) return { val: r.val, tid: r.tid };
      const vm = new VM({ bc: miniBc, lineMap: [], funcs: this.funcs, nativeMap: this.nativeMap, typeMeta: this.typeMeta, roBytes: this.roBytes, staticBase: this.staticBase }, this.opts);
      return { val: vm.runMini(0), tid: r.tid };
    }

    compileTU() {
      while (this.peek()[0] !== 'E') this.compileTopDecl();
      const mainCands = this.rootScope.funcs.get('main');
      if (!mainCands?.length) this.err("Undefined reference to 'main'");
      const mainFn = mainCands[0];

      const initFn = this.regFunc('__init', '__init', [], 'v', false);
      initFn.pc = this.bc.length;
      this.curFn = initFn;
      for (const g of this.globalInits) {
        this.p = g.span[0];
        this.emit('LEA', 0, g.addr);
        const r = this.rval(this.expr(2));
        this.emitCast(r.tid, g.tid);
        this.emit('STORE', g.tid);
        this.emit('STK', 1);
      }
      this.emit('RET', 0, 0);
      this.curFn = null;

      return {
        bc: this.bc, lineMap: this.lineMap, funcs: this.funcs, nativeMap: this.nativeMap,
        typeMeta: this.typeMeta, roBytes: this.roBytes, staticBase: this.staticBase,
        staticEnd: this.staticPtr, initFn, mainFn, _streamAddrs: this.streamInitAddrs
      };
    }

    compileTopDecl() {
      if (this.eat(';')) return;
      const w = this.peek()[1];
      if (w === 'using') { this.parseUsing(); return; }
      if (w === 'namespace') { this.parseNamespace(); return; }
      if (w === 'template') { this.parseTemplateDecl(); return; }
      if (w === 'concept') { this.parseConceptDecl(); return; }
      if (w === 'static_assert') { this.parseStaticAssert(); return; }
      if (['struct', 'class', 'union'].includes(w) && ['{', ':', ';'].includes(this.peek(2)[1])) { this.parseClassDecl(); return; }
      if (w === 'enum') { this.parseEnumDecl(); return; }
      this.parseDeclOrFunc(true);
    }

    parseUsing() {
      this.expect('using');
      if (this.eat('namespace')) {
        const ns = this.resolveQualified([this.expect('I')[1]]);
        if (ns?.ns) this.scope.usings.push(ns.ns);
        this.expect(';'); return;
      }
      const alias = this.expect('I')[1];
      this.expect('=');
      const tid = this.parseType();
      this.expect(';');
      this.scope.types.set(alias, tid);
    }

    parseNamespace() {
      this.expect('namespace');
      const name = this.expect('I')[1];
      this.expect('{');
      let ns = this.scope.namespaces.get(name);
      if (!ns) { ns = this.newScope(this.scope, 'ns', name); this.scope.namespaces.set(name, ns); }
      const prev = this.scope; this.scope = ns;
      while (!this.eat('}') && this.peek()[0] !== 'E') this.compileTopDecl();
      this.scope = prev;
    }

    parseEnumDecl() {
      this.expect('enum');
      const isClass = this.eat('class') || this.eat('struct');
      const name = this.expect('I')[1];
      const tid = 'C' + (this.scope.ns ? this.scope.ns + '::' : '') + name;
      const meta = { kind: 'enum', name, size: 4, align: 4, fields: new Map(), bases: [], vtable: [], ctors: [], dtor: 0, methods: new Map(), convOps: new Map(), enumVals: new Map() };
      this.typeMeta.set(tid, meta); this.scope.types.set(name, tid);
      if (this.eat('{')) {
        let nv = 0;
        while (!this.eat('}') && this.peek()[0] !== 'E') {
          const id = this.expect('I')[1];
          if (this.eat('=')) nv = Number(this.evalConstExpr(() => this.expr(2)).val);
          meta.enumVals.set(id, nv);
          if (!isClass) this.scope.vars.set(id, { mode: -1, tid: 'i', ce: true, ceVal: nv });
          nv++; this.eat(',');
        }
      }
      this.eat(';');
    }

    parseClassDecl(tplSpecArgs = null, tplNameOverride = null) {
      const kind = this.next()[1], name = tplNameOverride || this.expect('I')[1];
      const tid = 'C' + (this.scope.ns ? this.scope.ns + '::' : '') + name;
      if (this.eat(';')) {
        if (!this.typeMeta.has(tid)) {
          this.typeMeta.set(tid, { kind, name, size: 0, align: 1, fields: new Map(), fieldList: [], bases: [], vtable: [], ctors: [], dtor: 0, methods: new Map(), convOps: new Map() });
          this.scope.types.set(name, tid);
        }
        return tid;
      }
      const meta = { kind, name, size: 0, align: 1, fields: new Map(), fieldList: [], bases: [], vtable: [], ctors: [], dtor: 0, methods: new Map(), convOps: new Map() };
      this.typeMeta.set(tid, meta); this.scope.types.set(name, tid);

      let hasVtable = false;
      if (this.eat(':')) {
        do {
          let access = kind === 'class' ? 'private' : 'public';
          if (['public', 'protected', 'private'].includes(this.peek()[1])) access = this.next()[1];
          const bTid = this.parseType(), bm = this.typeMeta.get(baseT(bTid));
          if (!bm) this.err(`Incomplete base class '${formatType(bTid)}'`);
          const off = alignUp(meta.size, bm.align);
          meta.bases.push({ tid: bTid, off, access });
          if (bm.vtable.length) { hasVtable = true; if (!meta.vtable.length) meta.vtable = [...bm.vtable]; }
          for (const [fn, fi] of bm.fields) meta.fields.set(fn, { ...fi, off: fi.off + off });
          for (const [mn, ml] of bm.methods) { if (!meta.methods.has(mn)) meta.methods.set(mn, []); meta.methods.get(mn).push(...ml); }
          meta.size = off + bm.size; meta.align = Math.max(meta.align, bm.align);
        } while (this.eat(','));
      }

      this.expect('{');
      const clsScope = this.newScope(this.scope, 'class', name);
      clsScope.types.set(name, tid);
      const prevScope = this.scope; this.scope = clsScope;
      let access = kind === 'class' ? 'private' : 'public';
      const pendingMethods = [];

      while (this.peek()[1] !== '}' && this.peek()[0] !== 'E') {
        if (this.eat(';')) continue;
        if (['public', 'private', 'protected'].includes(this.peek()[1]) && this.peek(1)[1] === ':') { access = this.next()[1]; this.next(); continue; }
        if (this.eat('friend')) { while (!this.eat(';') && this.peek()[0] !== 'E') this.p++; continue; }

        let isVirt = false, isStat = false;
        while (true) {
          const w = this.peek()[1];
          if (w === 'virtual') { this.p++; isVirt = true; hasVtable = true; }
          else if (w === 'static') { this.p++; isStat = true; }
          else if (['explicit', 'inline', 'constexpr'].includes(w)) this.p++;
          else break;
        }

        if (this.peek()[1] === '~' && this.peek(1)[1] === name) {
          this.p += 2; this.expect('('); this.expect(')');
          while (['override', 'noexcept'].includes(this.peek()[1])) this.p++;
          const bodySpan = this.skipOrReadBody();
          const dtorFn = this.regFunc(`~${name}`, `${tid}Dtor`, [], 'v', false);
          dtorFn.clsTid = tid; dtorFn.isDtor = true; meta.dtor = dtorFn.id;
          if (bodySpan) pendingMethods.push({ fn: dtorFn, span: bodySpan, isDtor: true });
          continue;
        }

        if (this.peek()[1] === name && this.peek(1)[1] === '(') {
          this.p++;
          const params = this.parseParamList();
          let initListSpan = null;
          if (this.peek()[1] === ':') {
            const st = this.p + 1;
            while (this.peek()[1] !== '{' && this.peek()[1] !== ';' && this.peek()[0] !== 'E') this.p++;
            initListSpan = [st, this.p];
          }
          let isDel = false, isDef = false;
          if (this.eat('=')) { if (this.eat('delete')) isDel = true; else if (this.eat('default')) isDef = true; this.expect(';'); }
          const bodySpan = (isDel || isDef) ? null : this.skipOrReadBody();
          const ctorFn = this.regFunc(name, `${tid}Ctor_${params.map(p => p.tid).join('_')}`, params.map(p => p.tid), 'v', false);
          ctorFn.paramNames = params.map(p => p.name); ctorFn.minArgs = params.filter(p => !p.defSpan).length;
          ctorFn.defSpans = params.map(p => p.defSpan); ctorFn.clsTid = tid; ctorFn.isCtor = true; ctorFn.isDeleted = isDel;
          meta.ctors.push(ctorFn.id);
          if (bodySpan || isDef) pendingMethods.push({ fn: ctorFn, span: bodySpan, initListSpan, isCtor: true });
          continue;
        }

        const mTid = this.parseType();
        let mName = this.peek()[1] === 'operator' ? this.parseOperatorName() : this.expect('I')[1];

        if (this.peek()[1] === '(') {
          const params = this.parseParamList();
          const isConstM = this.eat('const');
          while (['override', 'final', 'noexcept'].includes(this.peek()[1])) this.p++;
          let isPure = false, isDel = false;
          if (this.eat('=')) { if (this.eat('0')) isPure = true; else if (this.eat('delete')) isDel = true; else this.eat('default'); this.expect(';'); }
          const bodySpan = (isPure || isDel) ? null : this.skipOrReadBody();
          const fn = this.regFunc(mName, `${tid}::${mName}_${params.map(p => p.tid).join('_')}`, params.map(p => p.tid), mTid, false);
          fn.paramNames = params.map(p => p.name); fn.minArgs = params.filter(p => !p.defSpan).length;
          fn.defSpans = params.map(p => p.defSpan); fn.clsTid = tid; fn.isMethod = true; fn.isConstMethod = isConstM; fn.isDeleted = isDel;
          if (!meta.methods.has(mName)) meta.methods.set(mName, []);
          meta.methods.get(mName).push(fn);

          if (isVirt || meta.bases.some(b => this.typeMeta.get(baseT(b.tid))?.methods.get(mName)?.some(x => x.vIdx >= 0))) {
            hasVtable = true;
            let vIdx = meta.vtable.findIndex(vid => this.funcs[vid]?.name === mName);
            if (vIdx < 0) { vIdx = meta.vtable.length; meta.vtable.push(fn.id); } else meta.vtable[vIdx] = fn.id;
            fn.vIdx = vIdx;
          }
          if (bodySpan) pendingMethods.push({ fn, span: bodySpan });
        } else {
          do {
            if (!mName) mName = this.expect('I')[1];
            let fTid = mTid;
            if (this.eat('[')) { const n = Number(this.evalConstExpr(() => this.expr()).val); this.expect(']'); fTid = `A${n}_${fTid}`; }
            let initSpan = null;
            if (this.eat('=') || this.peek()[1] === '{') {
              const isBr = this.peek()[1] === '{';
              if (!isBr) { const st = this.p; while (this.peek()[1] !== ',' && this.peek()[1] !== ';' && this.peek()[0] !== 'E') this.p++; initSpan = [st, this.p]; }
              else { const st = this.p + 1; this.skipBalanced('{', '}'); initSpan = [st, this.p - 1]; }
            }
            if (isStat) {
              meta.fields.set(mName, { off: 0, tid: fTid, access, isStatic: true, staticAddr: this.allocStatic(this.sizeofT(fTid), this.alignofT(fTid)) });
            } else {
              if (hasVtable && meta.size === 0 && !meta.bases.length) { meta.size = 4; meta.align = 4; }
              const fSz = this.sizeofT(fTid), fAl = this.alignofT(fTid);
              const off = kind !== 'union' ? alignUp(meta.size, fAl) : 0;
              meta.size = kind !== 'union' ? off + fSz : Math.max(meta.size, fSz);
              meta.align = Math.max(meta.align, fAl);
              const fObj = { name: mName, off, tid: fTid, access, initSpan };
              meta.fields.set(mName, fObj); meta.fieldList.push(fObj);
            }
            mName = '';
          } while (this.eat(','));
          this.expect(';');
        }
      }
      this.expect('}'); this.eat(';');

      if (hasVtable && meta.size === 0) { meta.size = 4; meta.align = 4; }
      meta.size = Math.max(1, alignUp(meta.size, meta.align));
      if (meta.vtable.length) {
        meta.vtableAddr = this.allocStatic(meta.vtable.length * 4, 4);
        for (let i = 0; i < meta.vtable.length; i++) {
          const id = meta.vtable[i], off = (meta.vtableAddr - this.staticBase) + i * 4;
          this.roBytes[off] = id & 0xff; this.roBytes[off + 1] = (id >> 8) & 0xff; this.roBytes[off + 2] = (id >> 16) & 0xff; this.roBytes[off + 3] = (id >> 24) & 0xff;
        }
      }
      if (!meta.ctors.length) {
        const defCtor = this.regFunc(name, `${tid}Ctor_def`, [], 'v', false);
        defCtor.clsTid = tid; defCtor.isCtor = true; meta.ctors.push(defCtor.id);
        pendingMethods.push({ fn: defCtor, span: null, isCtor: true });
      }
      const endPos = this.p;
      for (const pm of pendingMethods) this.compileMethodBody(pm, tid, meta);
      this.p = endPos; this.scope = prevScope;
      return tid;
    }

    compileMethodBody(pm, clsTid, meta) {
      const fn = pm.fn; fn.pc = this.bc.length;
      const prevFn = this.curFn, prevScope = this.scope;
      this.curFn = fn; this.scope = this.newScope(prevScope, 'fn');
      const thisOff = this.allocLocal('P' + clsTid);
      this.scope.vars.set('this', { mode: 1, off: thisOff, tid: 'P' + clsTid });
      for (const [fname, fobj] of meta.fields) {
        this.scope.vars.set(fname, fobj.isStatic ? { mode: 0, off: fobj.staticAddr, tid: fobj.tid } : { mode: 2, off: fobj.off, tid: fobj.tid, thisOff });
      }
      if (fn.paramNames) {
        for (let i = 0; i < fn.params.length; i++) {
          const pt = fn.params[i], off = this.allocLocal(isRef(pt) ? 'j' : pt);
          this.scope.vars.set(fn.paramNames[i] || `__p${i}`, { mode: 1, off, tid: pt, isRefVar: isRef(pt) });
        }
      }
      if (pm.isCtor) {
        if (meta.vtableAddr) {
          this.emit('LEA', 1, thisOff); this.emit('LOAD', 'j');
          this.emit('LIT', meta.vtableAddr, 'j'); this.emit('STORE', 'j'); this.emit('STK', 1);
        }
        const inited = new Set();
        if (pm.initListSpan) {
          this.p = pm.initListSpan[0];
          while (this.p < pm.initListSpan[1]) {
            const mName = this.expect('I')[1], isBr = this.peek()[1] === '{'; this.next();
            const fObj = meta.fields.get(mName);
            if (fObj) {
              inited.add(mName);
              this.emit('LEA', 1, thisOff); this.emit('LOAD', 'j');
              if (fObj.off) this.emit('LEA', 2, fObj.off);
              const arg = this.rval(this.expr(2));
              this.emitCast(arg.tid, fObj.tid);
              this.emit('STORE', fObj.tid); this.emit('STK', 1);
            } else {
              const bMeta = meta.bases.find(b => this.typeMeta.get(baseT(b.tid))?.name === mName);
              if (bMeta) {
                const segs = [];
                while (this.peek()[1] !== ')' && this.peek()[1] !== '}' && this.peek()[0] !== 'E') { segs.push(this.captureSegment(() => this.expr(2))); if (!this.eat(',')) break; }
                const bm = this.typeMeta.get(baseT(bMeta.tid));
                const ctorFn = this.resolveOverload(bm.ctors.map(id => this.funcs[id]), segs.map(s => s.res), mName);
                this.emit('LEA', 1, thisOff); this.emit('LOAD', 'j');
                if (bMeta.off) this.emit('LEA', 2, bMeta.off);
                this.emitCallArgs(ctorFn, segs);
                this.emit('CALL', ctorFn.id, Math.max(segs.length, ctorFn.params.length) + 1);
              }
            }
            this.expect(isBr ? '}' : ')'); this.eat(',');
          }
        }
        for (const fObj of meta.fieldList) {
          if (!inited.has(fObj.name) && fObj.initSpan) {
            this.p = fObj.initSpan[0];
            this.emit('LEA', 1, thisOff); this.emit('LOAD', 'j');
            if (fObj.off) this.emit('LEA', 2, fObj.off);
            const r = this.rval(this.expr());
            this.emitCast(r.tid, fObj.tid); this.emit('STORE', fObj.tid); this.emit('STK', 1);
          }
        }
      }
      if (pm.span) { this.p = pm.span[0]; this.compileBlock(false); }
      if (pm.isDtor) {
        for (let i = meta.fieldList.length - 1; i >= 0; i--) {
          const f = meta.fieldList[i], fm = this.typeMeta.get(baseT(f.tid));
          if (fm && fm.dtor) {
            this.emit('LEA', 1, thisOff); this.emit('LOAD', 'j');
            if (f.off) this.emit('LEA', 2, f.off);
            this.emit('CALL', fm.dtor, 1);
          }
        }
      }
      this.emit('RET', 0, 0);
      this.curFn = prevFn; this.scope = prevScope;
    }

    skipOrReadBody() { if (this.eat(';')) return null; const st = this.p; this.expect('{'); this.skipBalanced('{', '}'); return [st, this.p]; }
    skipBalanced(o, c) { let d = 1; while (this.peek()[0] !== 'E' && d > 0) { const w = this.next()[1]; if (w === o) d++; else if (w === c) d--; } }
    parseOperatorName() { this.expect('operator'); const t = this.next(); if (t[1] === '(' && this.peek()[1] === ')') { this.next(); return 'operator()'; } if (t[1] === '[' && this.peek()[1] === ']') { this.next(); return 'operator[]'; } return 'operator' + t[1]; }

    parseParamList() {
      this.expect('(');
      const params = [];
      while (this.peek()[1] !== ')' && this.peek()[0] !== 'E') {
        if (this.eat('...')) { params.push({ tid: '...', name: '', variadic: true }); break; }
        const tid = this.parseType();
        if (tid === 'v' && this.peek()[1] === ')') break;
        const name = this.peek()[0] === 'I' ? this.next()[1] : '';
        if (this.eat('[')) this.skipBalanced('[', ']');
        let defSpan = null;
        if (this.eat('=')) {
          const st = this.p; let d = 0;
          while (this.peek()[0] !== 'E' && (d > 0 || (this.peek()[1] !== ',' && this.peek()[1] !== ')'))) {
            const w = this.next()[1];
            if (w === '(' || w === '{' || w === '<') d++; else if (w === ')' || w === '}' || w === '>') d--;
          }
          defSpan = [st, this.p];
        }
        params.push({ tid, name, defSpan });
        if (!this.eat(',')) break;
      }
      this.expect(')');
      return params;
    }

    regFunc(name, mangled, params, ret, isNative, nativeFn = null) {
      const id = isNative ? -(this.funcs.length + this.nativeMap.size + 1) : this.funcs.length;
      const fn = { id, name, mangled, pc: 0, params, ret, localsSize: 0, isNative, fn: nativeFn, minArgs: params.length, variadic: false };
      if (isNative) this.nativeMap.set(id, nativeFn); else this.funcs.push(fn);
      return fn;
    }

    parseDeclOrFunc(isGlobal) {
      let isStatic = false, isConstExpr = false;
      while (true) {
        const w = this.peek()[1];
        if (w === 'static') { this.p++; isStatic = true; }
        else if (w === 'constexpr' || w === 'consteval') { this.p++; isConstExpr = true; }
        else if (w === 'inline') this.p++;
        else break;
      }
      const baseTid = this.parseType();

      if (this.peek()[1] === '[' && baseT(baseTid) === 'z') {
        this.next();
        const names = [];
        while (!this.eat(']')) { names.push(this.expect('I')[1]); this.eat(','); }
        this.expect('=');
        const r = this.expr();
        const meta = this.typeMeta.get(baseT(r.tid));
        if (!meta) this.err('Structured binding requires tuple/pair/struct type');
        const tmpOff = this.allocLocal(r.tid);
        this.emit('LEA', 1, tmpOff); this.emit('STK', 2); this.emit('STORE', r.cat === 0 ? r.tid : 'j'); this.emit('STK', 1);
        let idx = 0;
        for (const [, f] of meta.fields) {
          if (idx >= names.length) break;
          const vOff = this.allocLocal(f.tid);
          this.emit('LEA', 1, vOff); this.emit('LEA', 1, tmpOff);
          if (r.cat !== 0) this.emit('LOAD', 'j');
          if (f.off) this.emit('LEA', 2, f.off);
          this.emit('LOAD', f.tid); this.emit('STORE', f.tid); this.emit('STK', 1);
          this.scope.vars.set(names[idx++], { mode: 1, off: vOff, tid: f.tid });
        }
        this.expect(';'); return;
      }

      if (this.peek()[1] === '(' && this.peek(1)[1] === '*') {
        this.p += 2; const fpName = this.expect('I')[1]; this.expect(')');
        const params = this.parseParamList(), fpTid = 'P' + encodeFnSig(baseTid, params.map(p => p.tid));
        const off = isGlobal ? this.allocStatic(4, 4) : this.allocLocal(fpTid);
        this.scope.vars.set(fpName, { mode: isGlobal ? 0 : 1, off, tid: fpTid });
        if (this.eat('=')) {
          if (isGlobal) { const st = this.p; while (this.peek()[1] !== ';' && this.peek()[0] !== 'E') this.p++; this.globalInits.push({ span: [st, this.p], addr: off, tid: fpTid }); }
          else { this.emit('LEA', 1, off); this.rval(this.expr()); this.emit('STORE', fpTid); this.emit('STK', 1); }
        }
        this.expect(';'); return;
      }

      let name = this.peek()[1] === 'operator' ? this.parseOperatorName() : this.expect('I')[1];

      if (this.peek()[1] === '(' && isGlobal) {
        const params = this.parseParamList();
        let retTid = this.eat('->') ? this.parseType() : baseTid;
        const bodySpan = this.skipOrReadBody();
        const pTids = params.filter(p => !p.variadic).map(p => p.tid);
        const mangled = `${name}_${pTids.join('_')}`;
        if (!this.scope.funcs.has(name)) this.scope.funcs.set(name, []);
        let fn = this.scope.funcs.get(name).find(f => f.mangled === mangled);
        if (!fn) {
          fn = this.regFunc(name, mangled, pTids, retTid, false);
          fn.paramNames = params.map(p => p.name); fn.minArgs = params.filter(p => !p.variadic && !p.defSpan).length;
          fn.defSpans = params.map(p => p.defSpan); fn.variadic = params.some(p => p.variadic); fn.isConstExpr = isConstExpr;
          this.scope.funcs.get(name).push(fn);
        }
        if (bodySpan) { const endPos = this.p; this.compileFunctionBody(fn, bodySpan); this.p = endPos; }
        return;
      }

      do {
        if (!name) name = this.expect('I')[1];
        let vTid = baseTid, dims = [];
        while (this.eat('[')) { if (this.eat(']')) dims.push(-1); else { dims.push(Number(this.evalConstExpr(() => this.expr()).val)); this.expect(']'); } }
        for (let i = dims.length - 1; i >= 0; i--) vTid = `A${dims[i]}_${vTid}`;

        const hasEq = this.eat('='), hasBrace = !hasEq && this.peek()[1] === '{', hasParen = !hasEq && !hasBrace && this.peek()[1] === '(';
        if (isArr(vTid) && arrLen(vTid) < 0 && (hasEq || hasBrace)) {
          if (this.peek()[1] === '{') {
            const snap = this.p; this.next(); let cnt = 0;
            while (this.peek()[1] !== '}' && this.peek()[0] !== 'E') { cnt++; let d = 0; while (this.peek()[0] !== 'E' && (d > 0 || (this.peek()[1] !== ',' && this.peek()[1] !== '}'))) { const w = this.next()[1]; if (w === '{' || w === '(') d++; else if (w === '}' || w === ')') d--; } this.eat(','); }
            this.p = snap; vTid = `A${cnt}_${vTid.slice(vTid.indexOf('_') + 1)}`;
          } else if (this.peek()[0] === 'S') vTid = `A${this.peek()[1].length + 1}_c`;
        }
        if (isRef(vTid) && !hasEq && !hasBrace && !hasParen) this.err(`Reference variable '${name}' requires an initializer`);

        const slotTid = isRef(vTid) ? 'j' : vTid, mode = (isGlobal || isStatic) ? 0 : 1;
        let off = 0;
        if (hasEq || hasBrace || hasParen) {
          if (isGlobal) {
            off = this.allocStatic(this.sizeofT(slotTid), this.alignofT(slotTid));
            if (isConstExpr) {
              const cv = this.evalConstExpr(() => this.expr(2));
              this.scope.vars.set(name, { mode, off, tid: vTid, ce: true, ceVal: cv.val });
              this.writeStaticConst(off, slotTid, cv.val);
            } else {
              const st = this.p;
              while (this.peek()[1] !== ',' && this.peek()[1] !== ';' && this.peek()[0] !== 'E') {
                if (this.peek()[1] === '{') { this.next(); this.skipBalanced('{', '}'); }
                else if (this.peek()[1] === '(') { this.next(); this.skipBalanced('(', ')'); } else this.p++;
              }
              this.globalInits.push({ span: [st, this.p], addr: off, tid: vTid });
              this.scope.vars.set(name, { mode, off, tid: vTid });
            }
          } else {
            if (isArr(vTid) && (this.peek()[1] === '{' || this.peek()[0] === 'S')) {
              off = this.allocLocal(vTid); this.initLocalArray(off, vTid);
            } else if ((hasParen || hasBrace || (hasEq && this.peek()[1] === '{')) && isClass(vTid)) {
              off = this.allocLocal(vTid); this.initLocalClassCtor(off, vTid, hasParen ? '(' : '{');
            } else {
              const isBr = this.peek()[1] === '{';
              if (isBr || hasParen) this.next();
              const r = this.expr(2);
              if (isBr) this.expect('}'); else if (hasParen) this.expect(')');
              if (baseT(vTid) === 'z') vTid = (isConst(vTid) ? 'K' : '') + (isRef(vTid) ? vTid[0] : '') + baseT(r.tid);
              const realSlot = isRef(vTid) ? 'j' : vTid;
              off = this.allocLocal(realSlot);
              if (isRef(vTid)) {
                if (vTid[0] === 'R' && !isConst(vTid.slice(1)) && (r.cat !== 1 || isConst(stripRef(r.tid)))) this.err(`Non-const lvalue ref '${formatType(vTid)}' cannot bind to temporary or const`);
                if (r.cat === 1) { this.emit('LEA', 1, off); this.emit('STK', 2); this.emit('STORE', 'j'); this.emit('STK', 1); }
                else {
                  const tmpOff = this.allocLocal(r.tid);
                  this.emit('LEA', 1, tmpOff); this.emit('STK', 2); this.emit('STORE', r.tid); this.emit('STK', 1);
                  this.emit('LEA', 1, off); this.emit('LEA', 1, tmpOff); this.emit('STORE', 'j'); this.emit('STK', 1);
                }
              } else if (isClass(vTid) && baseT(r.tid) !== baseT(vTid)) {
                const rv = this.rval(r), meta = this.typeMeta.get(baseT(vTid));
                const ctor = this.resolveOverload(meta.ctors.map(id => this.funcs[id]), [{ tid: rv.tid, cat: 0 }], meta.name);
                this.emit('LEA', 1, off); this.emit('STK', 2); this.emit('CALL', ctor.id, 2);
              } else {
                const rv = this.rval(r);
                this.emitCast(rv.tid, vTid);
                this.emit('LEA', 1, off); this.emit('STK', 2); this.emit('STORE', vTid); this.emit('STK', 1);
              }
              this.scope.vars.set(name, { mode: 1, off, tid: vTid, isRefVar: isRef(vTid), ce: isConstExpr && r.ce, ceVal: r.val });
              const m = this.typeMeta.get(baseT(vTid));
              if (m?.dtor && !isRef(vTid)) { this.emit('LEA', 1, off); this.emit('SCOPE', 1, m.dtor); }
              name = ''; continue;
            }
            this.scope.vars.set(name, { mode: 1, off, tid: vTid, isRefVar: isRef(vTid), ce: isConstExpr });
            const m = this.typeMeta.get(baseT(vTid));
            if (m?.dtor && !isRef(vTid)) { this.emit('LEA', 1, off); this.emit('SCOPE', 1, m.dtor); }
          }
        } else {
          off = mode === 0 ? this.allocStatic(this.sizeofT(slotTid), this.alignofT(slotTid)) : this.allocLocal(slotTid);
          this.scope.vars.set(name, { mode, off, tid: vTid });
          const m = this.typeMeta.get(baseT(vTid));
          if (m && mode === 1) {
            if (m.ctors.length) {
              const defCtor = this.resolveOverload(m.ctors.map(id => this.funcs[id]), [], m.name);
              this.emit('LEA', 1, off); this.emit('CALL', defCtor.id, 1);
            }
            if (m.dtor) { this.emit('LEA', 1, off); this.emit('SCOPE', 1, m.dtor); }
          }
        }
        name = '';
      } while (this.eat(','));
      this.expect(';');
    }

    initLocalArray(off, tid) {
      const elemTid = tid.slice(tid.indexOf('_') + 1), elemSz = this.sizeofT(elemTid), n = arrLen(tid);
      if (this.peek()[0] === 'S') {
        const s = this.next()[1];
        for (let i = 0; i < n; i++) { this.emit('LEA', 1, off + i); this.emit('LIT', i < s.length ? s.charCodeAt(i) : 0, 'c'); this.emit('STORE', 'c'); this.emit('STK', 1); }
        return;
      }
      this.expect('{');
      let i = 0;
      while (!this.eat('}') && this.peek()[0] !== 'E') {
        if (i >= n) this.err('Too many initializers for array');
        if (isArr(elemTid) && this.peek()[1] === '{') this.initLocalArray(off + i * elemSz, elemTid);
        else { this.emit('LEA', 1, off + i * elemSz); const r = this.rval(this.expr(2)); this.emitCast(r.tid, elemTid); this.emit('STORE', elemTid); this.emit('STK', 1); }
        i++; this.eat(',');
      }
      for (; i < n; i++) { this.emit('LEA', 1, off + i * elemSz); this.emit('LIT', 0, elemTid); this.emit('STORE', elemTid); this.emit('STK', 1); }
    }

    initLocalClassCtor(off, tid, openTok) {
      const closeTok = openTok === '{' ? '}' : ')';
      this.expect(openTok);
      const meta = this.typeMeta.get(baseT(tid));
      if (openTok === '{' && meta.initListCtor) {
        const segs = [];
        while (this.peek()[1] !== closeTok && this.peek()[0] !== 'E') { segs.push(this.captureSegment(() => this.rval(this.expr(2)))); if (!this.eat(',')) break; }
        this.expect(closeTok);
        this.emit('LEA', 1, off);
        const strCtor = meta.elemTid === 'Cstd::string' ? this.typeMeta.get('Cstd::string').ctors.find(id => this.funcs[id].params[0] === 'PKc') : null;
        for (const s of segs) {
          this.appendSegment(s);
          if (strCtor && isPtr(s.res.tid) && stripK(deref(s.res.tid)) === 'c') {
            const tOff = this.allocLocal('Cstd::string');
            this.emit('LEA', 1, tOff); this.emit('STK', 2); this.emit('CALL', strCtor, 2);
            this.emit('LEA', 1, tOff); this.emit('LOAD', 'j');
          } else if (meta.elemTid) this.emitCast(s.res.tid, meta.elemTid);
        }
        this.emit('CALL', meta.initListCtor.id, segs.length + 1);
        return;
      }
      const segs = [];
      while (this.peek()[1] !== closeTok && this.peek()[0] !== 'E') { segs.push(this.captureSegment(() => this.expr(2))); if (!this.eat(',')) break; }
      this.expect(closeTok);
      if (openTok === '{' && !meta.isNativeHandle && meta.fieldList.length && segs.length <= meta.fieldList.length && meta.ctors.length <= 1) {
        for (let i = 0; i < segs.length; i++) {
          const f = meta.fieldList[i];
          this.emit('LEA', 1, off + f.off); this.appendSegment(segs[i]);
          const rv = this.rval(segs[i].res); this.emitCast(rv.tid, f.tid);
          this.emit('STORE', f.tid); this.emit('STK', 1);
        }
        return;
      }
      const ctor = this.resolveOverload(meta.ctors.map(id => this.funcs[id]), segs.map(s => s.res), meta.name);
      this.emit('LEA', 1, off);
      this.emitCallArgs(ctor, segs);
      this.emit('CALL', ctor.id, Math.max(segs.length, ctor.params.length) + 1);
    }

    writeStaticConst(addr, tid, val) {
      const off = addr - this.staticBase, buf = new ArrayBuffer(8), dv = new DataView(buf), sz = this.sizeofT(tid);
      if (tid === 'd') dv.setFloat64(0, Number(val), true);
      else if (tid === 'f') dv.setFloat32(0, Number(val), true);
      else if (tid === 'x') dv.setBigInt64(0, BigInt(val), true);
      else if (tid === 'y') dv.setBigUint64(0, BigInt(val), true);
      else if (sz === 1) dv.setInt8(0, Number(val));
      else if (sz === 2) dv.setInt16(0, Number(val), true);
      else dv.setInt32(0, Number(val), true);
      const u8 = new Uint8Array(buf);
      for (let i = 0; i < sz; i++) this.roBytes[off + i] = u8[i];
    }

    compileFunctionBody(fn, span) {
      fn.pc = this.bc.length;
      const prevFn = this.curFn, prevScope = this.scope;
      this.curFn = fn; this.scope = this.newScope(prevScope, 'fn');
      this.labels.clear(); this.pendingGotos = [];
      for (let i = 0; i < fn.params.length; i++) {
        const pt = fn.params[i], off = this.allocLocal(isRef(pt) ? 'j' : pt);
        this.scope.vars.set(fn.paramNames[i] || `__p${i}`, { mode: 1, off, tid: pt, isRefVar: isRef(pt) });
      }
      this.p = span[0];
      this.compileBlock(false);
      for (const g of this.pendingGotos) { const lbl = this.labels.get(g.name); if (!lbl) this.err(`Undeclared label '${g.name}'`); this.patch(g.jmpPc, lbl.pc); }
      if (fn.name === 'main' && fn.ret === 'i') { this.emit('LIT', 0, 'i'); this.emit('RET', 1, 0); }
      else this.emit('RET', 0, 0);
      this.curFn = prevFn; this.scope = prevScope;
    }

    compileBlock(newLex = true) {
      this.expect('{');
      const prev = this.scope;
      if (newLex) { this.scope = this.newScope(prev, 'block'); this.scopeDepth++; this.emit('SCOPE', 0, 0); }
      while (!this.eat('}') && this.peek()[0] !== 'E') this.compileStmt();
      if (newLex) { this.emit('SCOPE', 2, 0); this.scopeDepth--; this.scope = prev; }
    }

    emitToBool(res) {
      const r = this.rval(res);
      if (isClass(r.tid)) {
        const m = this.typeMeta.get(baseT(r.tid));
        if (m?.boolConv) { this.emit('CALL', m.boolConv.id, 1); return; }
      }
    }

    compileStmt() {
      const t = this.peek();
      if (this.eat(';')) return;
      if (t[1] === '{') { this.compileBlock(true); return; }
      if (t[0] === 'I' && this.peek(1)[1] === ':') { this.p += 2; this.labels.set(t[1], { pc: this.bc.length, depth: this.scopeDepth }); this.compileStmt(); return; }
      if (t[1] === 'using') { this.parseUsing(); return; }
      if (t[1] === 'static_assert') { this.parseStaticAssert(); return; }

      if (this.eat('if')) {
        const isConstIf = this.eat('constexpr');
        this.expect('(');
        this.scope = this.newScope(this.scope, 'if'); this.scopeDepth++; this.emit('SCOPE', 0, 0);
        if (this.isTypeStart()) this.parseDeclOrFunc(false);
        if (isConstIf) {
          const cv = this.evalConstExpr(() => this.expr()); this.expect(')');
          if (cv.val) { this.compileStmt(); if (this.eat('else')) this.skipStmt(); }
          else { this.skipStmt(); if (this.eat('else')) this.compileStmt(); }
        } else {
          this.emitToBool(this.expr()); this.expect(')');
          const jz = this.emit('JZ', 0, 0);
          this.compileStmt();
          if (this.eat('else')) { const jmp = this.emit('JMP', 0, 0); this.patch(jz, this.bc.length); this.compileStmt(); this.patch(jmp, this.bc.length); }
          else this.patch(jz, this.bc.length);
        }
        this.emit('SCOPE', 2, 0); this.scopeDepth--; this.scope = this.scope.parent;
        return;
      }

      if (this.eat('while')) {
        this.expect('('); const top = this.bc.length;
        this.emitToBool(this.expr()); this.expect(')');
        const jz = this.emit('JZ', 0, 0);
        const lp = { breakJumps: [], contTarget: top, contJumps: [], depth: this.scopeDepth };
        this.loopStack.push(lp); this.compileStmt(); this.emit('JMP', top);
        const endPc = this.bc.length; this.patch(jz, endPc);
        for (const b of lp.breakJumps) this.patch(b, endPc);
        this.loopStack.pop(); return;
      }

      if (this.eat('do')) {
        const top = this.bc.length, lp = { breakJumps: [], contTarget: -1, contJumps: [], depth: this.scopeDepth };
        this.loopStack.push(lp); this.compileStmt();
        const cPc = this.bc.length; for (const c of lp.contJumps) this.patch(c, cPc);
        this.expect('while'); this.expect('('); this.emitToBool(this.expr()); this.expect(')'); this.expect(';');
        this.emit('JZ', top, 1);
        const endPc = this.bc.length; for (const b of lp.breakJumps) this.patch(b, endPc);
        this.loopStack.pop(); return;
      }

      if (this.eat('for')) {
        this.expect('(');
        this.scope = this.newScope(this.scope, 'for'); this.scopeDepth++; this.emit('SCOPE', 0, 0);
        if (this.isRangeFor()) { this.compileRangeFor(); this.emit('SCOPE', 2, 0); this.scopeDepth--; this.scope = this.scope.parent; return; }
        if (!this.eat(';')) { if (this.isTypeStart()) this.parseDeclOrFunc(false); else { this.expr(); this.emit('STK', 1); this.expect(';'); } }
        const condPc = this.bc.length; let jz = -1;
        if (!this.eat(';')) { this.emitToBool(this.expr()); jz = this.emit('JZ', 0, 0); this.expect(';'); }
        const stepSpan = this.peek()[1] === ')' ? null : [this.p, 0];
        if (stepSpan) { let d = 0; while (this.peek()[0] !== 'E' && (d > 0 || this.peek()[1] !== ')')) { const w = this.next()[1]; if (w === '(') d++; else if (w === ')') d--; } stepSpan[1] = this.p; }
        this.expect(')');
        const lp = { breakJumps: [], contTarget: -1, contJumps: [], depth: this.scopeDepth };
        this.loopStack.push(lp); this.compileStmt();
        const stepPc = this.bc.length; for (const c of lp.contJumps) this.patch(c, stepPc);
        if (stepSpan) { const sv = this.p; this.p = stepSpan[0]; this.expr(); this.emit('STK', 1); this.p = sv; }
        this.emit('JMP', condPc);
        const endPc = this.bc.length; if (jz >= 0) this.patch(jz, endPc);
        for (const b of lp.breakJumps) this.patch(b, endPc);
        this.loopStack.pop(); this.emit('SCOPE', 2, 0); this.scopeDepth--; this.scope = this.scope.parent;
        return;
      }

      if (this.eat('switch')) {
        this.expect('('); const cond = this.rval(this.expr()); this.expect(')'); this.expect('{');
        const tmpOff = this.allocLocal(cond.tid);
        this.emit('LEA', 1, tmpOff); this.emit('STK', 2); this.emit('STORE', cond.tid); this.emit('STK', 1);
        const disp = this.emit('JMP', 0, 0), cases = []; let defPc = -1;
        const lp = { breakJumps: [], contTarget: -1, contJumps: [], depth: this.scopeDepth, isSwitch: true };
        this.loopStack.push(lp);
        while (!this.eat('}') && this.peek()[0] !== 'E') {
          if (this.eat('case')) { const cv = this.evalConstExpr(() => this.expr()); this.expect(':'); cases.push({ val: cv.val, pc: this.bc.length }); }
          else if (this.eat('default')) { this.expect(':'); defPc = this.bc.length; }
          else this.compileStmt();
        }
        const afterJmp = this.emit('JMP', 0, 0);
        this.patch(disp, this.bc.length);
        for (const c of cases) { this.emit('LEA', 1, tmpOff); this.emit('LOAD', cond.tid); this.emit('LIT', c.val, cond.tid); this.emit('BIN', '==', cond.tid); this.emit('JZ', c.pc, 1); }
        this.emit('JMP', defPc >= 0 ? defPc : this.bc.length);
        const endPc = this.bc.length; this.patch(afterJmp, endPc);
        for (const b of lp.breakJumps) this.patch(b, endPc);
        this.loopStack.pop(); return;
      }

      if (this.eat('break')) { const lp = this.loopStack[this.loopStack.length - 1]; if (!lp) this.err('break not in loop'); this.emit('SCOPE', 3, lp.depth); lp.breakJumps.push(this.emit('JMP', 0, 0)); this.expect(';'); return; }
      if (this.eat('continue')) { const lp = [...this.loopStack].reverse().find(l => !l.isSwitch); if (!lp) this.err('continue not in loop'); this.emit('SCOPE', 3, lp.depth); if (lp.contTarget >= 0) this.emit('JMP', lp.contTarget); else lp.contJumps.push(this.emit('JMP', 0, 0)); this.expect(';'); return; }
      if (this.eat('goto')) { this.pendingGotos.push({ name: this.expect('I')[1], jmpPc: this.emit('JMP', 0, 0) }); this.expect(';'); return; }

      if (this.eat('return')) {
        if (this.eat(';')) { if (this.curFn.ret !== 'v' && this.curFn.name !== 'main') this.err(`Non-void function must return a value`); this.emit('RET', 0, 0); }
        else {
          const r = this.expr();
          if (isRef(this.curFn.ret)) { if (r.cat !== 1) this.err('Returning reference to temporary'); }
          else { const rv = this.rval(r); if (this.curFn.ret !== 'z') this.emitCast(rv.tid, this.curFn.ret); else this.curFn.ret = rv.tid; }
          this.expect(';'); this.emit('RET', 1, 0);
        }
        return;
      }

      if (this.eat('try')) {
        const tryPc = this.emit('EX', 0, 0);
        this.compileBlock(true);
        this.emit('EX', 1, 0);
        const endJmps = [this.emit('JMP', 0, 0)], handlers = [];
        while (this.eat('catch')) {
          this.expect('(');
          const prev = this.scope; this.scope = this.newScope(prev, 'catch'); this.scopeDepth++; this.emit('SCOPE', 0, 0);
          if (!this.eat('...')) {
            const cTid = this.parseType(), vName = this.peek()[0] === 'I' ? this.next()[1] : '';
            const off = this.allocLocal(isRef(cTid) ? 'j' : cTid);
            handlers.push({ tid: baseT(cTid), pc: this.bc.length, off });
            if (vName) this.scope.vars.set(vName, { mode: 1, off, tid: cTid, isRefVar: isRef(cTid) });
          } else handlers.push({ tid: '...', pc: this.bc.length, off: -1 });
          this.expect(')'); this.compileBlock(false);
          this.emit('SCOPE', 2, 0); this.scopeDepth--; this.scope = prev;
          endJmps.push(this.emit('JMP', 0, 0));
        }
        this.patch(tryPc, handlers);
        const endPc = this.bc.length; for (const j of endJmps) this.patch(j, endPc);
        return;
      }

      if (this.isTypeStart()) { this.parseDeclOrFunc(false); return; }
      this.expr(); this.emit('STK', 1); this.expect(';');
    }

    skipStmt() { if (this.peek()[1] === '{') { this.next(); this.skipBalanced('{', '}'); } else while (!this.eat(';') && this.peek()[0] !== 'E') this.p++; }

    isRangeFor() {
      const snap = this.p; let d = 0, found = false;
      while (this.peek()[0] !== 'E') {
        const w = this.next()[1];
        if (w === '(' || w === '{' || w === '[') d++;
        else if (w === ')' || w === '}' || w === ']') { if (d === 0) break; d--; }
        else if (w === ';' && d === 0) break;
        else if (w === ':' && d === 0) { found = true; break; }
      }
      this.p = snap; return found;
    }

    compileRangeFor() {
      const declTid = this.parseType(), vName = this.expect('I')[1]; this.expect(':');
      const rng = this.expr(); this.expect(')');
      if (isArr(rng.tid)) {
        const n = arrLen(rng.tid), elemTid = rng.tid.slice(rng.tid.indexOf('_') + 1), elemSz = this.sizeofT(elemTid);
        const baseOff = this.allocLocal('j'), idxOff = this.allocLocal('i');
        this.emit('LEA', 1, baseOff); this.emit('STK', 2); this.emit('STORE', 'j'); this.emit('STK', 1);
        this.emit('LEA', 1, idxOff); this.emit('LIT', 0, 'i'); this.emit('STORE', 'i'); this.emit('STK', 1);
        const realTid = baseT(declTid) === 'z' ? (isConst(declTid) ? 'K' : '') + (isRef(declTid) ? declTid[0] : '') + elemTid : declTid;
        const vOff = this.allocLocal(isRef(realTid) ? 'j' : realTid);
        this.scope.vars.set(vName, { mode: 1, off: vOff, tid: realTid, isRefVar: isRef(realTid) });
        const top = this.bc.length;
        this.emit('LEA', 1, idxOff); this.emit('LOAD', 'i'); this.emit('LIT', n, 'i'); this.emit('BIN', '<', 'i');
        const jz = this.emit('JZ', 0, 0);
        this.emit('LEA', 1, vOff); this.emit('LEA', 1, baseOff); this.emit('LOAD', 'j');
        this.emit('LEA', 1, idxOff); this.emit('LOAD', 'i'); this.emit('LIT', elemSz, 'i'); this.emit('BIN', '*', 'i'); this.emit('BIN', '+', 'j');
        if (!isRef(realTid)) this.emit('LOAD', elemTid);
        this.emit('STORE', isRef(realTid) ? 'j' : realTid); this.emit('STK', 1);
        const lp = { breakJumps: [], contTarget: -1, contJumps: [], depth: this.scopeDepth };
        this.loopStack.push(lp); this.compileStmt();
        const sPc = this.bc.length; for (const c of lp.contJumps) this.patch(c, sPc);
        this.emit('LEA', 1, idxOff); this.emit('UN', 'pre++', 'i'); this.emit('STK', 1); this.emit('JMP', top);
        const endPc = this.bc.length; this.patch(jz, endPc); for (const b of lp.breakJumps) this.patch(b, endPc);
        this.loopStack.pop(); return;
      }

      const meta = this.typeMeta.get(baseT(rng.tid));
      if (!meta?.methods.has('begin')) this.err(`Type '${formatType(rng.tid)}' has no begin/end`);
      const rngOff = this.allocLocal('j');
      this.emit('LEA', 1, rngOff); this.emit('STK', 2); this.emit('STORE', 'j'); this.emit('STK', 1);
      const bFn = meta.methods.get('begin')[0], eFn = meta.methods.get('end')[0];
      const itTid = bFn.ret, itMeta = this.typeMeta.get(baseT(itTid));
      const itOff = this.allocLocal(itTid), endOff = this.allocLocal(itTid);
      this.emit('LEA', 1, itOff); this.emit('LEA', 1, rngOff); this.emit('LOAD', 'j'); this.emit('CALL', bFn.id, 1); this.emit('STORE', itTid); this.emit('STK', 1);
      this.emit('LEA', 1, endOff); this.emit('LEA', 1, rngOff); this.emit('LOAD', 'j'); this.emit('CALL', eFn.id, 1); this.emit('STORE', itTid); this.emit('STK', 1);

      const derefFn = itMeta.methods.get('operator*')[0], elemTid = stripRef(derefFn.ret);
      const realTid = baseT(declTid) === 'z' ? (isConst(declTid) ? 'K' : '') + (isRef(declTid) ? declTid[0] : '') + elemTid : declTid;
      const vOff = this.allocLocal(isRef(realTid) ? 'j' : realTid);
      this.scope.vars.set(vName, { mode: 1, off: vOff, tid: realTid, isRefVar: isRef(realTid) });
      const neqFn = itMeta.methods.get('operator!=')[0], incFn = itMeta.methods.get('operator++')[0];

      const top = this.bc.length;
      this.emit('LEA', 1, itOff); this.emit('LEA', 1, endOff); this.emit('CALL', neqFn.id, 2);
      const jz = this.emit('JZ', 0, 0);
      this.emit('LEA', 1, vOff); this.emit('LEA', 1, itOff); this.emit('CALL', derefFn.id, 1);
      if (!isRef(realTid) && isRef(derefFn.ret) && (!isClass(elemTid) || this.typeMeta.get(baseT(elemTid))?.isNativeHandle)) this.emit('LOAD', elemTid);
      this.emit('STORE', isRef(realTid) ? 'j' : realTid); this.emit('STK', 1);
      const lp = { breakJumps: [], contTarget: -1, contJumps: [], depth: this.scopeDepth };
      this.loopStack.push(lp); this.compileStmt();
      const sPc = this.bc.length; for (const c of lp.contJumps) this.patch(c, sPc);
      this.emit('LEA', 1, itOff); this.emit('CALL', incFn.id, 1); this.emit('STK', 1); this.emit('JMP', top);
      const endPc = this.bc.length; this.patch(jz, endPc); for (const b of lp.breakJumps) this.patch(b, endPc);
      this.loopStack.pop();
    }

    parseTemplateDecl() {
      this.expect('template'); this.expect('<');
      const tparams = [];
      while (this.peek()[1] !== '>' && this.peek()[1] !== '>>') {
        if (this.eat('typename') || this.eat('class')) {
          const isPack = this.eat('...'); tparams.push({ isType: true, name: this.expect('I')[1], isPack });
        } else if (this.peek()[0] === 'I' && this.peek(1)[0] === 'I') {
          tparams.push({ isType: true, concept: this.next()[1], name: this.expect('I')[1] });
        } else {
          tparams.push({ isType: false, tid: this.parseType(), name: this.expect('I')[1] });
        }
        if (!this.eat(',')) break;
      }
      if (this.peek()[1] === '>>') this.T[this.p] = ['O', '>', this.peek()[2], this.peek()[3]]; else this.expect('>');
      if (this.eat('requires')) while (this.peek()[1] !== '{' && !this.isTypeStart()) this.p++;

      if (['class', 'struct'].includes(this.peek()[1])) {
        const name = this.peek(1)[1], start = this.p; this.p += 2;
        if (this.peek()[1] === ':') while (this.peek()[1] !== '{') this.p++;
        if (this.eat('{')) this.skipBalanced('{', '}'); this.eat(';');
        if (!this.scope.tpls.has(name)) this.scope.tpls.set(name, []);
        this.scope.tpls.get(name).push({ kind: 'class', tparams, span: [start, this.p], scope: this.scope, instCache: new Map() });
      } else {
        const start = this.p; let k = this.p;
        while (this.T[k] && this.T[k][1] !== '(' && this.T[k][1] !== ';') k++;
        const fnName = this.T[k - 1][1]; this.p = k;
        this.parseParamList(); if (this.eat('->')) this.parseType(); this.skipOrReadBody();
        if (!this.scope.tpls.has(fnName)) this.scope.tpls.set(fnName, []);
        this.scope.tpls.get(fnName).push({ kind: 'fn', tparams, span: [start, this.p], scope: this.scope, instCache: new Map() });
      }
    }

    instantiateClassTpl(name, targs) {
      const clean = name.replace(/^(?:std|PPP)::/, '');
      const key = `C${clean}<${targs.map(a => a.isType ? a.tid : a.val).join(',')}>`;
      if (this.typeMeta.has(key)) return key;
      const factory = this.stlTemplates?.get(clean);
      if (factory) return factory(targs, key);
      const tpl = this.lookupTpl(clean).find(t => t.kind === 'class' && t.tparams.length === targs.length);
      if (!tpl) this.err(`No class template '${name}'`);
      if (++this.tplDepth > 64) this.err('Template recursion limit');
      const savedP = this.p, savedScope = this.scope;
      this.scope = this.newScope(tpl.scope, 'tpl');
      for (let i = 0; i < tpl.tparams.length; i++) {
        if (tpl.tparams[i].isType) this.scope.types.set(tpl.tparams[i].name, targs[i].tid);
        else this.scope.vars.set(tpl.tparams[i].name, { mode: -1, tid: tpl.tparams[i].tid, ce: true, ceVal: targs[i].val });
      }
      this.p = tpl.span[0];
      const instTid = this.parseClassDecl(targs, `${clean}<${targs.map(a => a.isType ? a.tid : a.val).join(',')}>`);
      this.p = savedP; this.scope = savedScope; this.tplDepth--;
      return instTid;
    }

    instantiateFnTpl(name, explicitTargs, callArgs) {
      const clean = name.replace(/^(?:std|PPP)::/, '');
      if (this.stlFnTemplates?.has(clean)) return this.stlFnTemplates.get(clean)(explicitTargs, callArgs);
      const tpls = this.lookupTpl(clean);
      for (const tpl of tpls) {
        if (tpl.kind !== 'fn') continue;
        if (++this.tplDepth > 64) this.err('Template recursion limit');
        const savedP = this.p, savedScope = this.scope;
        try {
          this.scope = this.newScope(tpl.scope, 'tplfn');
          for (let i = 0; i < tpl.tparams.length; i++) {
            const tp = tpl.tparams[i];
            if (i < explicitTargs.length) {
              if (tp.isType) this.scope.types.set(tp.name, explicitTargs[i].tid);
              else this.scope.vars.set(tp.name, { mode: -1, tid: tp.tid, ce: true, ceVal: explicitTargs[i].val });
            } else if (tp.isType && callArgs[i]) this.scope.types.set(tp.name, baseT(callArgs[i].tid));
          }
          const cKey = tpl.tparams.map(tp => this.scope.types.get(tp.name) || this.scope.vars.get(tp.name)?.ceVal).join(',');
          if (tpl.instCache.has(cKey)) { this.tplDepth--; this.p = savedP; this.scope = savedScope; return tpl.instCache.get(cKey); }
          this.p = tpl.span[0];
          const retTid = this.parseType(); this.expect('I');
          const params = this.parseParamList(), fRet = this.eat('->') ? this.parseType() : retTid, bSpan = this.skipOrReadBody();
          const fn = this.regFunc(clean, `${clean}<${cKey}>`, params.map(p => p.tid), fRet, false);
          fn.paramNames = params.map(p => p.name); fn.minArgs = params.filter(p => !p.defSpan).length; fn.defSpans = params.map(p => p.defSpan);
          tpl.instCache.set(cKey, fn);
          if (bSpan) this.compileFunctionBody(fn, bSpan);
          this.tplDepth--; this.p = savedP; this.scope = savedScope;
          return fn;
        } catch (e) {
          this.tplDepth--; this.p = savedP; this.scope = savedScope;
          if (tpl === tpls[tpls.length - 1]) throw e;
        }
      }
      this.err(`No matching template function '${name}'`);
    }

    parseConceptDecl() {
      this.expect('concept'); const name = this.expect('I')[1]; this.expect('=');
      const st = this.p; while (!this.eat(';') && this.peek()[0] !== 'E') this.p++;
      this.scope.concepts.set(name, { span: [st, this.p - 1] });
    }
    parseStaticAssert() {
      this.expect('static_assert'); this.expect('(');
      const cv = this.evalConstExpr(() => this.expr(2));
      let msg = 'static_assert failed'; if (this.eat(',')) msg = this.expect('S')[1];
      this.expect(')'); this.expect(';');
      if (!cv.val) this.err(`static_assert failed: ${msg}`);
    }

    // ---- Expressions ----
    rval(res) {
      if (res.cat !== 0) {
        if (isArr(res.tid)) return { tid: 'P' + res.tid.slice(res.tid.indexOf('_') + 1), cat: 0 };
        if (isClass(res.tid) && !this.typeMeta.get(baseT(res.tid))?.isNativeHandle) return { tid: stripRef(res.tid), cat: 0 };
        this.emit('LOAD', stripRef(res.tid));
        return { tid: baseT(res.tid), cat: 0, ce: res.ce, val: res.val };
      }
      return res;
    }

    emitCast(fromTid, toTid) {
      const f = baseT(fromTid), t = baseT(toTid);
      if (f === t || t === 'v' || t === 'z' || (isPtr(f) && isPtr(t))) return;
      if (isNum(f) && isNum(t)) this.emit('UN', `cast:${t}`, f);
    }

    expr(minBp = 0) {
      let left = this.prefix();
      while (true) {
        const opTok = this.peek(), op = opTok[1];
        if (opTok[0] === 'E') break;

        if (minBp <= 19) {
          if (op === '++' || op === '--') {
            this.p++;
            if (left.cat !== 1) this.err('Expression is not assignable');
            if (isConst(stripRef(left.tid))) this.err('Cannot modify const');
            this.emit('UN', `post${op}`, baseT(left.tid));
            left = { tid: baseT(left.tid), cat: 0 }; continue;
          }
          if (op === '[') {
            this.p++;
            if (isClass(left.tid)) {
              const meta = this.typeMeta.get(baseT(left.tid)), ops = meta?.methods.get('operator[]');
              if (ops) {
                const seg = this.captureSegment(() => this.expr()); this.expect(']');
                const fn = this.resolveOverload(ops, [seg.res], 'operator[]');
                this.emitCallArgs(fn, [seg]);
                this.emit('CALL', fn.id, 2);
                left = { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 }; continue;
              }
            }
            if (!isArr(left.tid) && left.cat === 1) this.emit('LOAD', 'j');
            this.rval(this.expr()); this.expect(']');
            const elemTid = deref(left.tid);
            if (!elemTid) this.err('Subscripted value is not array/pointer');
            const elemSz = this.sizeofT(elemTid);
            if (elemSz !== 1) { this.emit('LIT', elemSz, 'i'); this.emit('BIN', '*', 'i'); }
            this.emit('BIN', '+', 'j');
            left = { tid: elemTid, cat: 1 }; continue;
          }
          if (op === '.' || op === '->') {
            this.p++;
            if (op === '->') {
              if (isClass(left.tid)) {
                const arrow = this.typeMeta.get(baseT(left.tid))?.methods.get('operator->')?.[0];
                if (arrow) { this.emit('CALL', arrow.id, 1); left = { tid: arrow.ret, cat: 0 }; }
              } else if (left.cat === 1) this.emit('LOAD', 'j');
            }
            const mName = this.peek()[1] === 'operator' ? this.parseOperatorName() : this.expect('I')[1];
            const clsTid = op === '->' ? deref(left.tid) : left.tid;
            const meta = this.typeMeta.get(baseT(clsTid));
            if (!meta) this.err(`Member base '${formatType(clsTid)}' is not a class`);
            if (this.peek()[1] === '(') {
              this.next();
              const segs = [];
              if (this.peek()[1] !== ')') do { segs.push(this.captureSegment(() => this.expr(2))); } while (this.eat(','));
              this.expect(')');
              const cands = meta.methods.get(mName);
              if (!cands) this.err(`No member named '${mName}' in '${meta.name}'`);
              const fn = this.resolveOverload(cands, segs.map(s => s.res), `${meta.name}::${mName}`);
              this.emitCallArgs(fn, segs);
              const argc = Math.max(segs.length, fn.params.length) + 1;
              if (fn.vIdx >= 0) this.emit('VCALL', fn.vIdx, argc); else this.emit('CALL', fn.id, argc);
              left = { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 };
            } else {
              const f = meta.fields.get(mName);
              if (!f) this.err(`No member '${mName}' in '${meta.name}'`);
              if (f.isStatic) { this.emit('STK', 1); this.emit('LEA', 0, f.staticAddr); }
              else if (f.off !== 0) this.emit('LEA', 2, f.off);
              left = { tid: f.tid, cat: 1 };
            }
            continue;
          }
          if (op === '(') {
            this.p++;
            const segs = [];
            if (this.peek()[1] !== ')') do { segs.push(this.captureSegment(() => this.expr(2))); } while (this.eat(','));
            this.expect(')');
            if (isClass(left.tid)) {
              const meta = this.typeMeta.get(baseT(left.tid));
              const fn = this.resolveOverload(meta.methods.get('operator()') || [], segs.map(s => s.res), 'operator()');
              this.emitCallArgs(fn, segs);
              this.emit('CALL', fn.id, Math.max(segs.length, fn.params.length) + 1);
              left = { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 };
            } else if (isFuncPtr(left.tid)) {
              const sig = parseFnSig(left.tid), fnPtrOff = this.allocLocal('j');
              if (left.cat === 1) this.emit('LOAD', 'j');
              this.emit('LEA', 1, fnPtrOff); this.emit('STK', 2); this.emit('STORE', 'j'); this.emit('STK', 1);
              for (const s of segs) { this.appendSegment(s); if (s.res.cat !== 0) this.emit('LOAD', baseT(s.res.tid)); }
              this.emit('LEA', 1, fnPtrOff); this.emit('LOAD', 'j'); this.emit('ICALL', segs.length);
              left = { tid: stripRef(sig.ret), cat: isRef(sig.ret) ? 1 : 0 };
            } else this.err(`Object '${formatType(left.tid)}' is not callable`);
            continue;
          }
        }

        const bp = INFIX_BP[op];
        if (!bp || bp[0] < minBp) break;
        this.p++;

        if (op === '?') {
          this.emitToBool(left);
          const jz = this.emit('JZ', 0, 0), tRes = this.expr(0); this.expect(':');
          const jmp = this.emit('JMP', 0, 0); this.patch(jz, this.bc.length);
          const fRes = this.expr(bp[1]); this.patch(jmp, this.bc.length);
          left = { tid: tRes.tid, cat: (tRes.cat === 1 && fRes.cat === 1 && baseT(tRes.tid) === baseT(fRes.tid)) ? 1 : 0 };
          continue;
        }
        if (op === ',') { this.emit('STK', 1); left = this.expr(bp[1]); continue; }
        if (op === '&&' || op === '||') {
          this.emitToBool(left); this.emit('STK', 0);
          const j = this.emit('JZ', 0, op === '||' ? 1 : 0);
          this.emit('STK', 1); this.emitToBool(this.expr(bp[1])); this.emit('UN', 'cast:b', 'i');
          this.patch(j, this.bc.length); left = { tid: 'b', cat: 0 }; continue;
        }

        if (op === '=' || (op.endsWith('=') && !['==', '!=', '<=', '>='].includes(op))) {
          if (left.cat !== 1) this.err('Expression is not assignable');
          if (isConst(stripRef(left.tid))) this.err('Cannot assign to const');
          if (op === '=') {
            const seg = this.captureSegment(() => this.expr(bp[1]));
            if (isClass(left.tid)) {
              const opEq = this.typeMeta.get(baseT(left.tid))?.methods.get('operator=');
              if (opEq?.length) {
                const fn = this.resolveOverload(opEq, [seg.res], 'operator=');
                this.emitCallArgs(fn, [seg]); this.emit('CALL', fn.id, 2);
                left = { tid: stripRef(fn.ret), cat: 1 }; continue;
              }
            }
            this.appendSegment(seg);
            const rv = this.rval(seg.res);
            this.emitCast(rv.tid, left.tid); this.emit('STORE', baseT(left.tid));
            left = { tid: baseT(left.tid), cat: 1 }; continue;
          } else {
            const binOp = op.slice(0, -1);
            if (isClass(left.tid)) {
              const cands = this.typeMeta.get(baseT(left.tid))?.methods.get('operator' + op);
              if (cands) {
                const seg = this.captureSegment(() => this.expr(bp[1]));
                const fn = this.resolveOverload(cands, [seg.res], 'operator' + op);
                this.emitCallArgs(fn, [seg]); this.emit('CALL', fn.id, 2);
                left = { tid: stripRef(fn.ret), cat: 1 }; continue;
              }
            }
            this.emit('STK', 0); this.emit('LOAD', baseT(left.tid));
            const rhs = this.rval(this.expr(bp[1]));
            const resTid = this.emitBinOp(binOp, { tid: baseT(left.tid), cat: 0 }, rhs);
            this.emitCast(resTid, left.tid); this.emit('STORE', baseT(left.tid));
            left = { tid: baseT(left.tid), cat: 1 }; continue;
          }
        }

        if (isClass(left.tid)) {
          const meta = this.typeMeta.get(baseT(left.tid));
          const mCands = meta?.methods.get('operator' + op) || [], fCands = this.lookupFuncs('operator' + op);
          if (mCands.length || fCands.length) {
            const seg = this.captureSegment(() => this.expr(bp[1]));
            let matchedMember = null;
            for (const m of mCands) { try { matchedMember = this.resolveOverload([m], [seg.res]); break; } catch {} }
            if (matchedMember) {
              const fn = this.resolveOverload(mCands, [seg.res], 'operator' + op);
              this.emitCallArgs(fn, [seg]); this.emit('CALL', fn.id, 2);
              left = { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 }; continue;
            }
            if (fCands.length) {
              const fn = this.resolveOverload(fCands, [left, seg.res], 'operator' + op);
              this.emitCallArgs(fn, [{ bc: [], lm: [], res: left }, seg]);
              this.emit('CALL', fn.id, 2);
              left = { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 }; continue;
            }
          }
        }

        const lv = this.rval(left);
        const rv = this.rval(this.expr(bp[1]));
        left = { tid: this.emitBinOp(op, lv, rv), cat: 0 };
      }
      return left;
    }

    emitBinOp(op, lv, rv) {
      if (isPtr(lv.tid) && isInt(rv.tid) && (op === '+' || op === '-')) {
        const st = this.sizeofT(deref(lv.tid));
        if (st !== 1) { this.emit('LIT', st, 'i'); this.emit('BIN', '*', 'i'); }
        this.emit('BIN', op, 'j'); return lv.tid;
      }
      if (isPtr(lv.tid) && isPtr(rv.tid) && op === '-') {
        this.emit('BIN', '-', 'i');
        const st = this.sizeofT(deref(lv.tid));
        if (st > 1) { this.emit('LIT', st, 'i'); this.emit('BIN', '/', 'i'); }
        return 'i';
      }
      const cTid = this.commonType(lv.tid, rv.tid);
      if (baseT(rv.tid) !== cTid) this.emitCast(rv.tid, cTid);
      if (baseT(lv.tid) !== cTid) { this.emit('STK', 2); this.emitCast(lv.tid, cTid); this.emit('STK', 2); }
      this.emit('BIN', op, cTid);
      return ['==', '!=', '<', '<=', '>', '>='].includes(op) ? 'b' : op === '<=>' ? 'i' : cTid;
    }

    commonType(a, b) {
      a = baseT(a); b = baseT(b);
      if (a === b) return a;
      if (a === 'd' || b === 'd') return 'd';
      if (a === 'f' || b === 'f') return 'f';
      if (a === 'y' || b === 'y') return 'y';
      if (a === 'x' || b === 'x') return 'x';
      if (a === 'j' || b === 'j') return 'j';
      return 'i';
    }

    prefix() {
      const t = this.peek();
      if (t[1] === '++' || t[1] === '--') {
        this.p++; const r = this.expr(17);
        if (r.cat !== 1) this.err('Expression is not assignable');
        if (isClass(r.tid)) {
          const fn = this.typeMeta.get(baseT(r.tid))?.methods.get('operator' + t[1])?.[0];
          if (fn) { this.emit('CALL', fn.id, 1); return { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 }; }
        }
        this.emit('UN', `pre${t[1]}`, baseT(r.tid));
        return { tid: baseT(r.tid), cat: 1 };
      }
      if (t[1] === '*') {
        this.p++; const r = this.expr(17);
        if (isClass(r.tid)) {
          const dFn = this.typeMeta.get(baseT(r.tid))?.methods.get('operator*')?.[0];
          if (dFn) { this.emit('CALL', dFn.id, 1); return { tid: stripRef(dFn.ret), cat: isRef(dFn.ret) ? 1 : 0 }; }
        }
        const rv = this.rval(r);
        if (!isPtr(rv.tid)) this.err(`Indirection requires pointer operand`);
        return { tid: deref(rv.tid), cat: 1 };
      }
      if (t[1] === '&') {
        this.p++; const r = this.expr(17);
        if (r.cat !== 1) this.err('Cannot take address of rvalue');
        return { tid: 'P' + baseT(r.tid), cat: 0 };
      }
      if (['-', '+', '!', '~'].includes(t[1])) {
        this.p++;
        if (t[1] === '!') { this.emitToBool(this.expr(17)); this.emit('UN', '!', 'b'); return { tid: 'b', cat: 0 }; }
        const rv = this.rval(this.expr(17));
        if (t[1] === '+') return rv;
        this.emit('UN', t[1], rv.tid);
        return { tid: rv.tid, cat: 0 };
      }
      if (t[1] === 'sizeof' || t[1] === 'alignof') {
        const isSz = t[1] === 'sizeof'; this.p++; let tid;
        if (this.peek()[1] === '(' && this.isTypeAhead()) { this.next(); tid = this.parseType(); this.expect(')'); }
        else { const snap = this.snapshotState(); tid = this.expr(17).tid; this.restoreState(snap); }
        const val = isSz ? this.sizeofT(tid) : this.alignofT(tid);
        this.emit('LIT', val, 'j');
        return { tid: 'j', cat: 0, ce: true, val };
      }
      if (['static_cast', 'reinterpret_cast', 'const_cast', 'dynamic_cast'].includes(t[1])) {
        this.p++; this.expect('<'); const toTid = this.parseType();
        if (this.peek()[1] === '>>') this.T[this.p] = ['O', '>', t[2], t[3]]; else this.expect('>');
        this.expect('('); const r = this.rval(this.expr()); this.expect(')');
        this.emitCast(r.tid, toTid);
        return { tid: toTid, cat: isRef(toTid) ? 1 : 0 };
      }
      if (t[1] === 'new') {
        this.p++; const tid = this.parseType();
        if (this.eat('[')) {
          this.rval(this.expr()); this.expect(']');
          const sz = this.sizeofT(tid); if (sz !== 1) { this.emit('LIT', sz, 'j'); this.emit('BIN', '*', 'j'); }
          this.emit('CALL', this.nativeIds.newArr, 1);
          return { tid: 'P' + tid, cat: 0 };
        }
        const ptrOff = this.allocLocal('j');
        this.emit('LIT', this.sizeofT(tid), 'j'); this.emit('CALL', this.nativeIds.newObj, 1);
        this.emit('LEA', 1, ptrOff); this.emit('STK', 2); this.emit('STORE', 'j'); this.emit('STK', 1);
        const meta = this.typeMeta.get(baseT(tid));
        if (this.eat('(') || this.eat('{')) {
          const close = this.T[this.p - 1][1] === '{' ? '}' : ')';
          const segs = [];
          while (this.peek()[1] !== close && this.peek()[0] !== 'E') { segs.push(this.captureSegment(() => this.expr(2))); if (!this.eat(',')) break; }
          this.expect(close);
          if (meta?.ctors.length) {
            const ctor = this.resolveOverload(meta.ctors.map(id => this.funcs[id]), segs.map(s => s.res), meta.name);
            this.emit('LEA', 1, ptrOff); this.emit('LOAD', 'j');
            this.emitCallArgs(ctor, segs);
            this.emit('CALL', ctor.id, Math.max(segs.length, ctor.params.length) + 1);
          } else if (segs.length === 1) {
            this.emit('LEA', 1, ptrOff); this.emit('LOAD', 'j');
            this.appendSegment(segs[0]); this.rval(segs[0].res);
            this.emit('STORE', tid); this.emit('STK', 1);
          }
        }
        this.emit('LEA', 1, ptrOff); this.emit('LOAD', 'j');
        return { tid: 'P' + tid, cat: 0 };
      }
      if (t[1] === 'delete') {
        this.p++; const isArrDel = this.eat('['); if (isArrDel) this.expect(']');
        const r = this.rval(this.expr(17)), meta = this.typeMeta.get(baseT(deref(r.tid)));
        if (meta?.dtor && !isArrDel) { this.emit('STK', 0); this.emit('CALL', meta.dtor, 1); }
        this.emit('CALL', isArrDel ? this.nativeIds.delArr : this.nativeIds.delObj, 1);
        return { tid: 'v', cat: 0 };
      }
      if (t[1] === 'throw') {
        this.p++;
        if (this.peek()[1] === ';') this.emit('EX', 2, '');
        else { const r = this.rval(this.expr(1)); this.emit('EX', 2, baseT(r.tid)); }
        return { tid: 'v', cat: 0 };
      }
      return this.primary();
    }

    isTypeAhead() { const s = this.p; this.p++; const r = this.isTypeStart(); this.p = s; return r; }

    primary() {
      const t = this.peek();
      if (t[1] === '(') {
        if (this.isTypeAhead()) {
          this.next(); const toTid = this.parseType(); this.expect(')');
          const r = this.rval(this.expr(17)); this.emitCast(r.tid, toTid);
          return { tid: toTid, cat: 0 };
        }
        this.next(); const r = this.expr(); this.expect(')'); return r;
      }
      if (t[1] === '[') return this.compileLambda();
      if (t[0] === 'N') {
        this.p++; const raw = t[1].toLowerCase();
        if (raw.includes('.') || raw.includes('e') || (raw.endsWith('f') && !raw.startsWith('0x'))) {
          const tid = raw.endsWith('f') ? 'f' : 'd', v = parseFloat(raw);
          this.emit('LIT', v, tid); return { tid, cat: 0, ce: true, val: v };
        }
        const isU = raw.includes('u'), isLL = raw.includes('ll'), clean = raw.replace(/[ulf]+$/, '');
        const tid = isLL ? (isU ? 'y' : 'x') : (isU ? 'j' : 'i');
        const v = isLL ? BigInt(clean) : parseInt(clean, 0);
        this.emit('LIT', v, tid); return { tid, cat: 0, ce: true, val: v, isZero: v === 0 || v === 0n };
      }
      if (t[0] === 'C') { this.p++; this.emit('LIT', t[1], 'c'); return { tid: 'c', cat: 0, ce: true, val: t[1] }; }
      if (t[0] === 'S') {
        let full = ''; while (this.peek()[0] === 'S') full += this.next()[1];
        const addr = this.internStr(full); this.emit('LIT', addr, 'PKc'); return { tid: 'PKc', cat: 0 };
      }
      if (t[1] === 'true' || t[1] === 'false') { this.p++; const v = t[1] === 'true' ? 1 : 0; this.emit('LIT', v, 'b'); return { tid: 'b', cat: 0, ce: true, val: v }; }
      if (t[1] === 'nullptr') { this.p++; this.emit('LIT', 0, 'n'); return { tid: 'n', cat: 0, ce: true, val: 0, isZero: true }; }

      if (t[0] === 'I' || t[1] === '::') {
        const parts = []; if (this.eat('::')) parts.push('');
        parts.push(this.expect('I')[1]);
        while (this.eat('::')) parts.push(this.expect('I')[1]);
        const fullName = parts.join('::'), cleanName = fullName.replace(/^(?:std|PPP)::/, '');

        if (cleanName === 'move' && this.peek()[1] === '(') {
          this.next(); const r = this.expr(); this.expect(')');
          return { tid: baseT(r.tid), cat: 2 };
        }

        let tplArgs = null;
        if (this.peek()[1] === '<' && (this.lookupTpl(fullName).length || this.stlTemplates?.has(cleanName) || this.stlFnTemplates?.has(cleanName))) {
          tplArgs = this.parseTemplateArgs();
          if (this.stlTemplates?.has(cleanName) || this.lookupTpl(fullName).some(x => x.kind === 'class')) {
            return this.compileTempConstruct(this.instantiateClassTpl(cleanName, tplArgs));
          }
        }

        if (this.peek()[1] === '(') {
          const asType = this.lookupType(fullName);
          if (asType && isClass(asType)) return this.compileTempConstruct(asType);
          this.next();
          const segs = [];
          if (this.peek()[1] !== ')') do { segs.push(this.captureSegment(() => this.expr(2))); } while (this.eat(','));
          this.expect(')');

          const v = parts.length === 1 ? this.lookupVar(fullName) : null;
          if (v && (isFuncPtr(v.tid) || isClass(v.tid))) {
            if (isFuncPtr(v.tid)) {
              const sig = parseFnSig(v.tid);
              for (const s of segs) { this.appendSegment(s); if (s.res.cat !== 0) this.emit('LOAD', baseT(s.res.tid)); }
              this.emit('LEA', v.mode, v.off); this.emit('LOAD', 'j'); this.emit('ICALL', segs.length);
              return { tid: stripRef(sig.ret), cat: isRef(sig.ret) ? 1 : 0 };
            }
            const meta = this.typeMeta.get(baseT(v.tid));
            const fn = this.resolveOverload(meta.methods.get('operator()') || [], segs.map(s => s.res), 'operator()');
            this.emit('LEA', v.mode, v.off); if (v.isRefVar) this.emit('LOAD', 'j');
            this.emitCallArgs(fn, segs);
            this.emit('CALL', fn.id, Math.max(segs.length, fn.params.length) + 1);
            return { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 };
          }

          const cands = parts.length > 1 ? (this.resolveQualified(parts)?.funcs || []) : this.lookupFuncs(fullName);
          if (tplArgs || this.stlFnTemplates?.has(cleanName) || this.lookupTpl(fullName).length) {
            if (!tplArgs && cands.length) {
              try {
                const fn = this.resolveOverload(cands, segs.map(s => s.res), fullName);
                this.emitCallArgs(fn, segs); this.emit('CALL', fn.id, Math.max(segs.length, fn.params.length));
                return { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 };
              } catch {}
            }
            const fn = this.instantiateFnTpl(cleanName, tplArgs || [], segs.map(s => s.res));
            this.emitCallArgs(fn, segs); this.emit('CALL', fn.id, Math.max(segs.length, fn.params.length));
            return { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 };
          }
          if (!cands.length) this.err(`Use of undeclared identifier '${fullName}'`);
          const fn = this.resolveOverload(cands, segs.map(s => s.res), fullName);
          this.emitCallArgs(fn, segs);
          this.emit('CALL', fn.id, Math.max(segs.length, fn.params.length));
          return { tid: stripRef(fn.ret), cat: isRef(fn.ret) ? 1 : 0 };
        }

        const asType = this.lookupType(fullName);
        if (asType && this.peek()[1] === '{') return this.compileTempConstruct(asType);

        if (parts.length > 1) {
          const qr = this.resolveQualified(parts);
          if (qr?.enumVal !== undefined) { this.emit('LIT', qr.enumVal, qr.enumTid); return { tid: qr.enumTid, cat: 0, ce: true, val: qr.enumVal }; }
          if (qr?.var) {
            if (qr.var.ce) { this.emit('LIT', qr.var.ceVal, qr.var.tid); return { tid: qr.var.tid, cat: 0, ce: true, val: qr.var.ceVal }; }
            this.emit('LEA', qr.var.mode ?? 0, qr.var.off ?? qr.var.staticAddr);
            if (qr.var.isRefVar) this.emit('LOAD', 'j');
            return { tid: stripRef(qr.var.tid), cat: 1 };
          }
          if (qr?.funcs?.length) {
            const sig = 'P' + encodeFnSig(qr.funcs[0].ret, qr.funcs[0].params);
            this.emit('LIT', qr.funcs[0].id, sig); return { tid: sig, cat: 0 };
          }
          this.err(`Use of undeclared identifier '${fullName}'`);
        }

        const v = this.lookupVar(fullName);
        if (v) {
          if (v.ce && v.mode === -1) { this.emit('LIT', v.ceVal, v.tid); return { tid: v.tid, cat: 0, ce: true, val: v.ceVal }; }
          if (v.mode === 2) { this.emit('LEA', 1, v.thisOff); this.emit('LOAD', 'j'); if (v.off) this.emit('LEA', 2, v.off); }
          else this.emit('LEA', v.mode, v.off);
          if (v.isRefVar) this.emit('LOAD', 'j');
          return { tid: stripRef(v.tid), cat: 1, ce: v.ce, val: v.ceVal };
        }
        const fns = this.lookupFuncs(fullName);
        if (fns.length) { const sig = 'P' + encodeFnSig(fns[0].ret, fns[0].params); this.emit('LIT', fns[0].id, sig); return { tid: sig, cat: 0 }; }
        this.err(`Use of undeclared identifier '${fullName}'`);
      }
      this.err(`Expected expression, got '${t[1]}'`);
    }

    compileTempConstruct(tid) {
      const open = this.next()[1], close = open === '{' ? '}' : ')', meta = this.typeMeta.get(baseT(tid)), tmpOff = this.allocLocal(tid);
      const segs = [];
      while (this.peek()[1] !== close && this.peek()[0] !== 'E') { segs.push(this.captureSegment(() => this.expr(2))); if (!this.eat(',')) break; }
      this.expect(close);
      this.emit('LEA', 1, tmpOff);
      if (open === '{' && meta?.initListCtor) {
        for (const s of segs) { this.appendSegment(s); this.rval(s.res); }
        this.emit('CALL', meta.initListCtor.id, segs.length + 1);
      } else if (meta?.ctors.length) {
        const ctor = this.resolveOverload(meta.ctors.map(id => this.funcs[id]), segs.map(s => s.res), meta.name);
        this.emitCallArgs(ctor, segs);
        this.emit('CALL', ctor.id, Math.max(segs.length, ctor.params.length) + 1);
      }
      this.emit('LEA', 1, tmpOff);
      if (meta?.dtor) { this.emit('STK', 0); this.emit('SCOPE', 1, meta.dtor); }
      return { tid: baseT(tid), cat: 0 };
    }

    compileLambda() {
      this.expect('[');
      let defCap = ''; const caps = [];
      while (!this.eat(']') && this.peek()[0] !== 'E') {
        if (this.eat('=')) defCap = '=';
        else if (this.eat('&')) { if (this.peek()[0] === 'I') caps.push({ name: this.next()[1], byRef: true }); else defCap = '&'; }
        else if (this.peek()[0] === 'I') caps.push({ name: this.next()[1], byRef: false });
        this.eat(',');
      }
      const params = this.peek()[1] === '(' ? this.parseParamList() : [];
      this.eat('mutable');
      let retTid = this.eat('->') ? this.parseType() : 'z';
      const bodyStart = this.p; this.expect('{'); this.skipBalanced('{', '}');
      const bodySpan = [bodyStart, this.p];

      const lname = `__Lambda_${this.lambdaCount++}`, lTid = 'C' + lname;
      const meta = { kind: 'struct', name: lname, size: 0, align: 4, fields: new Map(), fieldList: [], bases: [], vtable: [], ctors: [], dtor: 0, methods: new Map(), convOps: new Map() };
      this.typeMeta.set(lTid, meta);
      if (defCap) {
        for (let s = this.scope; s && !['global', 'ns'].includes(s.kind); s = s.parent) {
          for (const [vn] of s.vars) if (!caps.some(c => c.name === vn)) caps.push({ name: vn, byRef: defCap === '&' });
        }
      }
      const tmpOff = this.allocLocal(lTid);
      for (const c of caps) {
        const v = this.lookupVar(c.name); if (!v) continue;
        const fTid = c.byRef ? 'R' + stripRef(v.tid) : stripRef(v.tid), fSz = c.byRef ? 4 : this.sizeofT(fTid);
        const fOff = alignUp(meta.size, 4); meta.size = fOff + fSz;
        meta.fields.set(c.name, { name: c.name, off: fOff, tid: fTid, isRefVar: c.byRef });
        this.emit('LEA', 1, tmpOff + fOff); this.emit('LEA', v.mode, v.off);
        if (v.isRefVar) this.emit('LOAD', 'j');
        if (!c.byRef) { this.emit('LOAD', baseT(v.tid)); this.emit('STORE', baseT(v.tid)); } else this.emit('STORE', 'j');
        this.emit('STK', 1);
      }
      meta.size = Math.max(4, alignUp(meta.size, 4));
      const fn = this.regFunc('operator()', `${lTid}::opCall`, params.map(p => p.tid), retTid, false);
      fn.paramNames = params.map(p => p.name); fn.minArgs = params.length; fn.clsTid = lTid; fn.isMethod = true;
      meta.methods.set('operator()', [fn]);
      const savedP = this.p; this.compileMethodBody({ fn, span: bodySpan }, lTid, meta); this.p = savedP;
      this.emit('LEA', 1, tmpOff);
      return { tid: lTid, cat: 0 };
    }

    // ---- STL / PPP3rd Registry ----
    initStdAndPPP() {
      this.stlTemplates = new Map();
      this.stlFnTemplates = new Map();
      this.nativeIds = {};
      const regNative = (name, mangled, params, ret, fn) => this.regFunc(name, mangled, params, ret, true, fn);
      this.nativeIds.newObj = regNative('__new', '__new', ['j'], 'Pv', (vm, sz) => vm.heapAlloc(sz, false)).id;
      this.nativeIds.newArr = regNative('__newArr', '__newArr', ['j'], 'Pv', (vm, sz) => vm.heapAlloc(sz, true)).id;
      this.nativeIds.delObj = regNative('__del', '__del', ['Pv'], 'v', (vm, p) => vm.heapFree(p, false)).id;
      this.nativeIds.delArr = regNative('__delArr', '__delArr', ['Pv'], 'v', (vm, p) => vm.heapFree(p, true)).id;

      const stdNs = this.newScope(this.rootScope, 'ns', 'std');
      const pppNs = this.newScope(this.rootScope, 'ns', 'PPP');
      const rangesNs = this.newScope(stdNs, 'ns', 'ranges');
      stdNs.namespaces.set('ranges', rangesNs);
      this.rootScope.namespaces.set('std', stdNs);
      this.rootScope.namespaces.set('PPP', pppNs);

      const addMethod = (meta, name, params, ret, fn) => {
        const f = regNative(name, `${meta.name}::${name}_${params.join('_')}`, params, ret, fn);
        f.params = params; f.minArgs = params.length;
        if (!meta.methods.has(name)) meta.methods.set(name, []);
        meta.methods.get(name).push(f); return f;
      };
      const addNsFn = (ns, name, params, ret, fn, minArgs) => {
        const f = regNative(name, `${ns.ns}::${name}_${params.join('_')}`, params, ret, fn);
        if (minArgs !== undefined) f.minArgs = minArgs;
        if (!ns.funcs.has(name)) ns.funcs.set(name, []);
        ns.funcs.get(name).push(f); return f;
      };
      const addClass = (ns, name, isNativeHandle = true) => {
        const tid = `C${ns.ns ? ns.ns + '::' : ''}${name}`;
        const meta = { kind: 'class', name, size: 4, align: 4, fields: new Map(), fieldList: [], bases: [], vtable: [], ctors: [], dtor: 0, methods: new Map(), convOps: new Map(), isNativeHandle };
        this.typeMeta.set(tid, meta); ns.types.set(name, tid);
        return { tid, meta };
      };

      // std::string & string_view
      const { tid: strTid, meta: strMeta } = addClass(stdNs, 'string');
      stdNs.types.set('Checked_string', strTid); stdNs.types.set('string_view', strTid); pppNs.types.set('Checked_string', strTid);
      const getStr = (vm, addr) => vm.handles.get(vm.memRead(addr, 'j')) ?? '';
      const setStr = (vm, addr, val) => {
        let id = vm.memRead(addr, 'j');
        if (!id || !vm.handles.has(id)) { id = vm.allocHandle(val); vm.memWrite(addr, 'j', id); } else vm.handles.set(id, val);
      };
      strMeta.ctors.push(addMethod(strMeta, 'string', [], 'v', (vm, s) => setStr(vm, s, '')).id);
      strMeta.ctors.push(addMethod(strMeta, 'string', ['PKc'], 'v', (vm, s, p) => setStr(vm, s, vm.readCStr(p))).id);
      addMethod(strMeta, 'operator=', ['PKc'], 'R' + strTid, (vm, s, p) => { setStr(vm, s, vm.readCStr(p)); return s; });
      addMethod(strMeta, 'operator=', ['KR' + strTid], 'R' + strTid, (vm, s, r) => { setStr(vm, s, getStr(vm, r)); return s; });
      addMethod(strMeta, 'size', [], 'j', (vm, s) => getStr(vm, s).length);
      addMethod(strMeta, 'length', [], 'j', (vm, s) => getStr(vm, s).length);
      addMethod(strMeta, 'empty', [], 'b', (vm, s) => getStr(vm, s).length === 0 ? 1 : 0);
      addMethod(strMeta, 'clear', [], 'v', (vm, s) => setStr(vm, s, ''));
      addMethod(strMeta, 'push_back', ['c'], 'v', (vm, s, c) => setStr(vm, s, getStr(vm, s) + String.fromCharCode(c & 0xff)));
      addMethod(strMeta, 'pop_back', [], 'v', (vm, s) => setStr(vm, s, getStr(vm, s).slice(0, -1)));
      addMethod(strMeta, 'substr', ['j', 'j'], strTid, (vm, s, pos, len) => vm.allocHandle(getStr(vm, s).substr(pos, len))).minArgs = 1;
      addMethod(strMeta, 'find', ['KR' + strTid, 'j'], 'j', (vm, s, sub, pos = 0) => { const r = getStr(vm, s).indexOf(getStr(vm, sub), pos); return r < 0 ? 0xffffffff : r; }).minArgs = 1;
      addMethod(strMeta, 'c_str', [], 'PKc', (vm, s) => vm.allocTempCStr(getStr(vm, s)));
      addMethod(strMeta, 'operator[]', ['j'], 'c', (vm, s, i) => {
        const st = getStr(vm, s);
        if (this.opts.pppChecked && (i < 0 || i >= st.length)) vm.throwNative('Cstd::out_of_range', 'string index out of range');
        return st.charCodeAt(i) || 0;
      });
      addMethod(strMeta, 'at', ['j'], 'c', (vm, s, i) => { const st = getStr(vm, s); if (i < 0 || i >= st.length) vm.throwNative('Cstd::out_of_range', 'string::at'); return st.charCodeAt(i); });
      addMethod(strMeta, 'operator+', ['KR' + strTid], strTid, (vm, s, r) => vm.allocHandle(getStr(vm, s) + getStr(vm, r)));
      addMethod(strMeta, 'operator+', ['PKc'], strTid, (vm, s, p) => vm.allocHandle(getStr(vm, s) + vm.readCStr(p)));
      addMethod(strMeta, 'operator+=', ['KR' + strTid], 'R' + strTid, (vm, s, r) => { setStr(vm, s, getStr(vm, s) + getStr(vm, r)); return s; });
      addMethod(strMeta, 'operator+=', ['c'], 'R' + strTid, (vm, s, c) => { setStr(vm, s, getStr(vm, s) + String.fromCharCode(c)); return s; });
      addMethod(strMeta, 'operator==', ['KR' + strTid], 'b', (vm, s, r) => getStr(vm, s) === getStr(vm, r) ? 1 : 0);
      addMethod(strMeta, 'operator!=', ['KR' + strTid], 'b', (vm, s, r) => getStr(vm, s) !== getStr(vm, r) ? 1 : 0);
      addMethod(strMeta, 'operator<', ['KR' + strTid], 'b', (vm, s, r) => getStr(vm, s) < getStr(vm, r) ? 1 : 0);
      addMethod(strMeta, 'operator>', ['KR' + strTid], 'b', (vm, s, r) => getStr(vm, s) > getStr(vm, r) ? 1 : 0);
      addNsFn(stdNs, 'to_string', ['i'], strTid, (vm, n) => vm.allocHandle(String(n)));
      addNsFn(stdNs, 'to_string', ['d'], strTid, (vm, n) => vm.allocHandle(String(n)));
      addNsFn(stdNs, 'stoi', ['KR' + strTid], 'i', (vm, s) => { const n = parseInt(getStr(vm, s), 10); if (isNaN(n)) vm.throwNative('Cstd::invalid_argument', 'stoi'); return n; });
      addNsFn(stdNs, 'stod', ['KR' + strTid], 'd', (vm, s) => { const n = parseFloat(getStr(vm, s)); if (isNaN(n)) vm.throwNative('Cstd::invalid_argument', 'stod'); return n; });

      // Streams (ostream, istream with on-demand yield, stringstream, fstream)
      const { tid: osTid, meta: osMeta } = addClass(stdNs, 'ostream');
      const { tid: isTid, meta: isMeta } = addClass(stdNs, 'istream');
      const { tid: ossTid, meta: ossMeta } = addClass(stdNs, 'ostringstream');
      const { tid: issTid, meta: issMeta } = addClass(stdNs, 'istringstream');
      const { tid: ofsTid, meta: ofsMeta } = addClass(stdNs, 'ofstream');
      const { tid: ifsTid, meta: ifsMeta } = addClass(stdNs, 'ifstream');
      ossMeta.bases.push({ tid: osTid, off: 0 }); ofsMeta.bases.push({ tid: osTid, off: 0 });
      issMeta.bases.push({ tid: isTid, off: 0 }); ifsMeta.bases.push({ tid: isTid, off: 0 });

      const fmtOut = (st, v) => (typeof v === 'number' && !Number.isInteger(v)) ? (st.fixed ? v.toFixed(st.prec) : Number(v.toPrecision(st.prec)).toString()) : String(v);
      const writeSt = (vm, self, txt) => {
        const st = vm.handles.get(vm.memRead(self, 'j'));
        const out = st.width > txt.length ? (st.left ? txt.padEnd(st.width, st.fill) : txt.padStart(st.width, st.fill)) : txt;
        st.width = 0;
        if (st.kind === 'cout') vm.stdout += out;
        else if (st.kind === 'cerr') vm.stderr += out;
        else if (st.kind === 'file') vm.vfs[st.fname] = (vm.vfs[st.fname] || '') + out;
        else st.buf += out;
        return self;
      };
      for (const pt of ['i', 'j', 'x', 'y', 'd', 'f', 'b', 'c', 'PKc', 'KR' + strTid, 'Pv']) {
        addMethod(osMeta, 'operator<<', [pt], 'R' + osTid, (vm, self, v) => {
          const st = vm.handles.get(vm.memRead(self, 'j'));
          const s = pt === 'PKc' ? vm.readCStr(v) : pt === 'c' ? String.fromCharCode(v & 0xff)
            : pt === 'b' ? (st.boolalpha ? (v ? 'true' : 'false') : (v ? '1' : '0'))
            : pt === 'KR' + strTid ? getStr(vm, v) : pt === 'Pv' ? '0x' + (v >>> 0).toString(16) : fmtOut(st, v);
          return writeSt(vm, self, s);
        });
      }
      const { tid: manipTid } = addClass(stdNs, '__manip');
      addMethod(osMeta, 'operator<<', [manipTid], 'R' + osTid, (vm, self, mh) => { vm.handles.get(mh)(vm, self, vm.handles.get(vm.memRead(self, 'j'))); return self; });
      const endlAddr = this.allocStatic(4, 4), coutAddr = this.allocStatic(4, 4), cerrAddr = this.allocStatic(4, 4), cinAddr = this.allocStatic(4, 4);
      stdNs.vars.set('endl', { mode: 0, off: endlAddr, tid: manipTid });
      stdNs.vars.set('cout', { mode: 0, off: coutAddr, tid: osTid });
      stdNs.vars.set('cerr', { mode: 0, off: cerrAddr, tid: osTid });
      stdNs.vars.set('cin', { mode: 0, off: cinAddr, tid: isTid });
      this.streamInitAddrs = { endlAddr, coutAddr, cerrAddr, cinAddr };

      const ensureInput = (vm, st) => {
        if (st.kind === 'cin' && !st.eof && st.pos >= st.buf.length && !vm.stdinClosed) throw { __needInput: true };
      };
      const readTok = (vm, st) => {
        while (true) {
          while (st.pos < st.buf.length && /\s/.test(st.buf[st.pos])) st.pos++;
          if (st.pos < st.buf.length) break;
          ensureInput(vm, st);
          st.eof = true; st.fail = true; return null;
        }
        const s = st.pos; while (st.pos < st.buf.length && !/\s/.test(st.buf[st.pos])) st.pos++;
        return st.buf.slice(s, st.pos);
      };
      for (const pt of ['Ri', 'Rd', 'Rf', 'Rc', 'R' + strTid]) {
        addMethod(isMeta, 'operator>>', [pt], 'R' + isTid, (vm, self, dst) => {
          const st = vm.handles.get(vm.memRead(self, 'j'));
          if (st.fail) return self;
          if (pt === 'Rc') {
            while (st.pos < st.buf.length && /\s/.test(st.buf[st.pos])) st.pos++;
            if (st.pos >= st.buf.length) {
              ensureInput(vm, st);
              st.eof = true; st.fail = true; return self;
            }
            vm.memWrite(dst, 'c', st.buf.charCodeAt(st.pos++)); return self;
          }
          const sv = st.pos, tok = readTok(vm, st);
          if (tok === null) return self;
          if (pt === 'R' + strTid) { setStr(vm, dst, tok); return self; }
          const n = pt === 'Ri' ? parseInt(tok, 10) : parseFloat(tok);
          if (Number.isNaN(n)) { st.pos = sv; st.fail = true; return self; }
          vm.memWrite(dst, pt.slice(1), n); return self;
        });
      }
      addMethod(isMeta, 'putback', ['c'], 'R' + isTid, (vm, s, ch) => { const st = vm.handles.get(vm.memRead(s, 'j')); st.buf = st.buf.slice(0, st.pos) + String.fromCharCode(ch & 0xff) + st.buf.slice(st.pos); st.fail = false; st.eof = false; return s; });
      addMethod(isMeta, 'get', ['Rc'], 'R' + isTid, (vm, s, d) => {
        const st = vm.handles.get(vm.memRead(s, 'j'));
        if (st.pos >= st.buf.length) { ensureInput(vm, st); st.eof = true; st.fail = true; return s; }
        vm.memWrite(d, 'c', st.buf.charCodeAt(st.pos++)); return s;
      });
      addMethod(isMeta, 'clear', [], 'v', (vm, s) => { const st = vm.handles.get(vm.memRead(s, 'j')); st.fail = false; st.eof = false; });
      addMethod(isMeta, 'fail', [], 'b', (vm, s) => vm.handles.get(vm.memRead(s, 'j')).fail ? 1 : 0);
      addMethod(isMeta, 'eof', [], 'b', (vm, s) => vm.handles.get(vm.memRead(s, 'j')).eof ? 1 : 0);
      addMethod(isMeta, 'good', [], 'b', (vm, s) => { const st = vm.handles.get(vm.memRead(s, 'j')); return (!st.fail && !st.eof) ? 1 : 0; });
      isMeta.boolConv = addMethod(isMeta, '__bool', [], 'b', (vm, s) => vm.handles.get(vm.memRead(s, 'j')).fail ? 0 : 1);
      ossMeta.ctors.push(addMethod(ossMeta, 'ostringstream', [], 'v', (vm, s) => vm.memWrite(s, 'j', vm.allocHandle({ kind: 'str', buf: '', width: 0, prec: 6, fixed: false, fill: ' ' }))).id);
      addMethod(ossMeta, 'str', [], strTid, (vm, s) => vm.allocHandle(vm.handles.get(vm.memRead(s, 'j')).buf));
      issMeta.ctors.push(addMethod(issMeta, 'istringstream', ['KR' + strTid], 'v', (vm, s, a) => vm.memWrite(s, 'j', vm.allocHandle({ kind: 'str', buf: getStr(vm, a), pos: 0, fail: false, eof: false }))).id);
      ofsMeta.ctors.push(addMethod(ofsMeta, 'ofstream', ['KR' + strTid], 'v', (vm, s, a) => { const fn = getStr(vm, a); vm.vfs[fn] = ''; vm.memWrite(s, 'j', vm.allocHandle({ kind: 'file', fname: fn, width: 0, prec: 6, fixed: false, fill: ' ' })); }).id);
      ifsMeta.ctors.push(addMethod(ifsMeta, 'ifstream', ['KR' + strTid], 'v', (vm, s, a) => { const fn = getStr(vm, a), has = fn in vm.vfs; vm.memWrite(s, 'j', vm.allocHandle({ kind: 'file', fname: fn, buf: vm.vfs[fn] || '', pos: 0, fail: !has, eof: false })); }).id);
      ifsMeta.boolConv = isMeta.boolConv; ofsMeta.boolConv = addMethod(ofsMeta, '__bool', [], 'b', () => 1);
      addNsFn(stdNs, 'getline', ['R' + isTid, 'R' + strTid], 'R' + isTid, (vm, isa, sa) => {
        const st = vm.handles.get(vm.memRead(isa, 'j'));
        if (st.pos >= st.buf.length) { ensureInput(vm, st); st.eof = true; st.fail = true; return isa; }
        let nl = st.buf.indexOf('\n', st.pos); if (nl < 0) nl = st.buf.length;
        setStr(vm, sa, st.buf.slice(st.pos, nl)); st.pos = nl < st.buf.length ? nl + 1 : st.buf.length; return isa;
      });

      // std::format, print, println
      const fmtHelper = (vm, fmtP, args) => {
        const fmt = typeof fmtP === 'number' ? vm.readCStr(fmtP) : fmtP; let idx = 0;
        return fmt.replace(/\{([^}]*)\}/g, (_, sp) => {
          const val = args[idx++]; if (!sp) return String(val ?? '');
          const m = sp.match(/:(?:(.)?([<>^]))?(\d+)?(?:\.(\d+))?([dfsxX])?/);
          if (!m) return String(val ?? '');
          const [, fill = ' ', align = '>', w, prec, tp] = m;
          let s = tp === 'x' ? Number(val).toString(16) : tp === 'X' ? Number(val).toString(16).toUpperCase() : prec !== undefined ? Number(val).toFixed(parseInt(prec, 10)) : String(val);
          if (w) { const wn = parseInt(w, 10); s = align === '<' ? s.padEnd(wn, fill) : s.padStart(wn, fill); }
          return s;
        });
      };
      addNsFn(stdNs, 'format', ['PKc'], strTid, (vm, f, ...r) => vm.allocHandle(fmtHelper(vm, f, r)), 1).variadic = true;
      addNsFn(stdNs, 'print', ['PKc'], 'v', (vm, f, ...r) => { vm.stdout += fmtHelper(vm, f, r); }, 1).variadic = true;
      addNsFn(stdNs, 'println', ['PKc'], 'v', (vm, f, ...r) => { vm.stdout += fmtHelper(vm, f, r) + '\n'; }, 1).variadic = true;

      // Exceptions & PPP core
      const { tid: exTid, meta: exMeta } = addClass(stdNs, 'exception');
      exMeta.ctors.push(addMethod(exMeta, 'exception', [], 'v', (vm, s) => setStr(vm, s, 'std::exception')).id);
      addMethod(exMeta, 'what', [], 'PKc', (vm, s) => vm.allocTempCStr(getStr(vm, s)));
      for (const en of ['runtime_error', 'out_of_range', 'invalid_argument', 'logic_error', 'bad_alloc']) {
        const { meta: em } = addClass(stdNs, en);
        em.bases.push({ tid: exTid, off: 0 });
        em.ctors.push(addMethod(em, en, ['PKc'], 'v', (vm, s, p) => setStr(vm, s, vm.readCStr(p))).id);
        em.ctors.push(addMethod(em, en, ['KR' + strTid], 'v', (vm, s, a) => setStr(vm, s, getStr(vm, a))).id);
        addMethod(em, 'what', [], 'PKc', (vm, s) => vm.allocTempCStr(getStr(vm, s)));
      }
      const errFn = (vm, msg) => vm.throwNative('Cstd::runtime_error', typeof msg === 'number' ? vm.readCStr(msg) : getStr(vm, msg));
      for (const ns of [pppNs, stdNs, this.rootScope]) {
        addNsFn(ns, 'error', ['PKc'], 'v', (vm, p) => errFn(vm, p));
        addNsFn(ns, 'error', ['KR' + strTid], 'v', (vm, s) => errFn(vm, getStr(vm, s)));
        addNsFn(ns, 'simple_error', ['KR' + strTid], 'v', (vm, s) => errFn(vm, getStr(vm, s)));
        addNsFn(ns, 'expect', ['b', 'PKc'], 'v', (vm, c, p) => { if (!c) vm.throwNative('Cstd::runtime_error', vm.readCStr(p)); });
        addNsFn(ns, 'random_int', ['i', 'i'], 'i', (vm, lo, hi) => Math.floor(Math.random() * (hi - lo + 1)) + lo);
      }
      this.stlFnTemplates.set('narrow', (targs, args) => {
        const toTid = targs[0].tid, fromTid = baseT(args[0]?.tid || 'd');
        return regNative('narrow', `narrow_${toTid}_${fromTid}`, [fromTid], toTid, (vm, val) => {
          const n = Number(val), out = toTid === 'i' ? (n | 0) : toTid === 'c' ? ((n << 24) >> 24) : toTid === 'j' ? (n >>> 0) : n;
          if (Number(out) !== n) vm.throwNative('Cstd::runtime_error', 'narrowing_error');
          return out;
        });
      });
      this.stlFnTemplates.set('swap', (_, args) => {
        const t = baseT(args[0]?.tid || 'i'), sz = this.sizeofT(t);
        return regNative('swap', `swap_${t}`, ['R' + t, 'R' + t], 'v', (vm, a, b) => {
          const tmp = vm.heapAlloc(sz, false);
          vm.memcpy(tmp, a, sz); vm.memcpy(a, b, sz); vm.memcpy(b, tmp, sz); vm.heapFree(tmp, false);
        });
      });

      // Sequence Factory: vector, Checked_vector, deque, array, span, list
      const makeSeqFactory = (tplName, isCheckedDef = false) => {
        this.stlTemplates.set(tplName, (targs, key) => {
          const elemTid = targs[0].tid, elemSz = Math.max(1, this.sizeofT(elemTid));
          const meta = { kind: 'class', name: key, size: 4, align: 4, fields: new Map(), fieldList: [], bases: [], vtable: [], ctors: [], dtor: 0, methods: new Map(), convOps: new Map(), isNativeHandle: true, elemTid };
          this.typeMeta.set(key, meta);
          const { tid: itTid, meta: itMeta } = addClass(stdNs, `__it_${key}`);
          itMeta.elemTid = elemTid; itMeta.elemSz = elemSz;
          addMethod(itMeta, 'operator*', [], 'R' + elemTid, (vm, s) => vm.memRead(s, 'j'));
          addMethod(itMeta, 'operator++', [], 'R' + itTid, (vm, s) => { vm.memWrite(s, 'j', vm.memRead(s, 'j') + elemSz); return s; });
          addMethod(itMeta, 'operator--', [], 'R' + itTid, (vm, s) => { vm.memWrite(s, 'j', vm.memRead(s, 'j') - elemSz); return s; });
          addMethod(itMeta, 'operator+', ['i'], itTid, (vm, s, n) => vm.memRead(s, 'j') + n * elemSz);
          addMethod(itMeta, 'operator-', ['i'], itTid, (vm, s, n) => vm.memRead(s, 'j') - n * elemSz);
          addMethod(itMeta, 'operator-', ['KR' + itTid], 'i', (vm, s, o) => ((vm.memRead(s, 'j') - vm.memRead(o, 'j')) / elemSz) | 0);
          addMethod(itMeta, 'operator==', ['KR' + itTid], 'b', (vm, s, o) => vm.memRead(s, 'j') === vm.memRead(o, 'j') ? 1 : 0);
          addMethod(itMeta, 'operator!=', ['KR' + itTid], 'b', (vm, s, o) => vm.memRead(s, 'j') !== vm.memRead(o, 'j') ? 1 : 0);
          addMethod(itMeta, 'operator<', ['KR' + itTid], 'b', (vm, s, o) => vm.memRead(s, 'j') < vm.memRead(o, 'j') ? 1 : 0);

          const getV = (vm, s) => vm.handles.get(vm.memRead(s, 'j'));
          const ensure = (vm, v, need) => {
            if (need <= v.cap) return;
            const nCap = Math.max(8, v.cap * 2, need), nPtr = vm.heapAlloc(nCap * elemSz, true);
            if (v.ptr && v.sz) { vm.memcpy(nPtr, v.ptr, v.sz * elemSz); vm.heapFree(v.ptr, true); }
            v.ptr = nPtr; v.cap = nCap;
          };
          const initN = targs[1] && !targs[1].isType ? Number(targs[1].val) : 0;
          meta.ctors.push(addMethod(meta, tplName, [], 'v', (vm, s) => {
            const ptr = initN ? vm.heapAlloc(initN * elemSz, true) : 0;
            vm.memWrite(s, 'j', vm.allocHandle({ ptr, sz: initN, cap: initN, elemTid, elemSz }));
          }).id);
          meta.ctors.push(addMethod(meta, tplName, ['j'], 'v', (vm, s, n) => {
            vm.memWrite(s, 'j', vm.allocHandle({ ptr: n ? vm.heapAlloc(n * elemSz, true) : 0, sz: n, cap: n, elemTid, elemSz }));
          }).id);
          meta.ctors.push(addMethod(meta, tplName, ['j', 'KR' + elemTid], 'v', (vm, s, n, valA) => {
            const ptr = n ? vm.heapAlloc(n * elemSz, true) : 0;
            for (let i = 0; i < n; i++) {
              if (isClass(elemTid) && !this.typeMeta.get(baseT(elemTid))?.isNativeHandle) vm.memcpy(ptr + i * elemSz, valA, elemSz);
              else vm.memWrite(ptr + i * elemSz, elemTid, vm.memRead(valA, elemTid));
            }
            vm.memWrite(s, 'j', vm.allocHandle({ ptr, sz: n, cap: n, elemTid, elemSz }));
          }).id);
          meta.initListCtor = regNative(tplName + '_init', key + '_init', [], 'v', (vm, s, ...vals) => {
            const n = vals.length, ptr = n ? vm.heapAlloc(n * elemSz, true) : 0;
            for (let i = 0; i < n; i++) vm.memWrite(ptr + i * elemSz, elemTid, vals[i]);
            vm.memWrite(s, 'j', vm.allocHandle({ ptr, sz: n, cap: n, elemTid, elemSz }));
          });
          addMethod(meta, 'push_back', ['KR' + elemTid], 'v', (vm, s, valA) => {
            const v = getV(vm, s); ensure(vm, v, v.sz + 1);
            const dst = v.ptr + v.sz * elemSz;
            if (isClass(elemTid) && !this.typeMeta.get(baseT(elemTid))?.isNativeHandle) vm.memcpy(dst, valA, elemSz);
            else vm.memWrite(dst, elemTid, vm.memRead(valA, elemTid));
            v.sz++;
          });
          addMethod(meta, 'pop_back', [], 'v', (vm, s) => { const v = getV(vm, s); if (v.sz > 0) v.sz--; });
          addMethod(meta, 'size', [], 'j', (vm, s) => getV(vm, s).sz);
          addMethod(meta, 'empty', [], 'b', (vm, s) => getV(vm, s).sz === 0 ? 1 : 0);
          addMethod(meta, 'clear', [], 'v', (vm, s) => { getV(vm, s).sz = 0; });
          addMethod(meta, 'begin', [], itTid, (vm, s) => getV(vm, s).ptr);
          addMethod(meta, 'end', [], itTid, (vm, s) => { const v = getV(vm, s); return v.ptr + v.sz * elemSz; });
          addMethod(meta, 'operator[]', ['j'], 'R' + elemTid, (vm, s, idx) => {
            const v = getV(vm, s);
            if ((isCheckedDef || this.opts.pppChecked) && (idx < 0 || idx >= v.sz)) vm.throwNative('Cstd::out_of_range', `index ${idx} out of range (${v.sz})`);
            return v.ptr + idx * elemSz;
          });
          addMethod(meta, 'at', ['j'], 'R' + elemTid, (vm, s, idx) => {
            const v = getV(vm, s); if (idx < 0 || idx >= v.sz) vm.throwNative('Cstd::out_of_range', 'at out_of_range');
            return v.ptr + idx * elemSz;
          });
          addMethod(meta, 'back', [], 'R' + elemTid, (vm, s) => { const v = getV(vm, s); return v.ptr + (v.sz - 1) * elemSz; });
          addMethod(meta, 'front', [], 'R' + elemTid, (vm, s) => getV(vm, s).ptr);
          return key;
        });
      };
      for (const nm of ['vector', 'deque', 'array', 'list']) makeSeqFactory(nm, false);
      for (const nm of ['Checked_vector', 'span', 'Checked_span']) makeSeqFactory(nm, true);

      // Associative Factory: map, unordered_map, set, unordered_set
      for (const mName of ['map', 'unordered_map', 'set', 'unordered_set']) {
        this.stlTemplates.set(mName, (targs, key) => {
          const kTid = targs[0].tid, vTid = targs[1]?.tid || kTid, isSet = mName.includes('set');
          const meta = { kind: 'class', name: key, size: 4, align: 4, fields: new Map(), fieldList: [], bases: [], vtable: [], ctors: [], dtor: 0, methods: new Map(), convOps: new Map(), isNativeHandle: true };
          this.typeMeta.set(key, meta);
          const getM = (vm, s) => vm.handles.get(vm.memRead(s, 'j'));
          const kVal = (vm, a) => kTid === strTid ? getStr(vm, a) : vm.memRead(a, kTid);
          meta.ctors.push(addMethod(meta, mName, [], 'v', (vm, s) => vm.memWrite(s, 'j', vm.allocHandle(new Map()))).id);
          addMethod(meta, 'size', [], 'j', (vm, s) => getM(vm, s).size);
          addMethod(meta, 'empty', [], 'b', (vm, s) => getM(vm, s).size === 0 ? 1 : 0);
          addMethod(meta, 'clear', [], 'v', (vm, s) => getM(vm, s).clear());
          addMethod(meta, 'count', ['KR' + kTid], 'j', (vm, s, k) => getM(vm, s).has(kVal(vm, k)) ? 1 : 0);
          addMethod(meta, 'contains', ['KR' + kTid], 'b', (vm, s, k) => getM(vm, s).has(kVal(vm, k)) ? 1 : 0);
          addMethod(meta, 'erase', ['KR' + kTid], 'j', (vm, s, k) => getM(vm, s).delete(kVal(vm, k)) ? 1 : 0);
          if (isSet) addMethod(meta, 'insert', ['KR' + kTid], 'v', (vm, s, k) => getM(vm, s).set(kVal(vm, k), 1));
          else addMethod(meta, 'operator[]', ['KR' + kTid], 'R' + vTid, (vm, s, k) => {
            const m = getM(vm, s), kv = kVal(vm, k);
            if (!m.has(kv)) m.set(kv, vm.heapAlloc(Math.max(4, this.sizeofT(vTid)), false));
            return m.get(kv);
          });
          return key;
        });
      }

      // Adapters & optional
      for (const aName of ['stack', 'queue', 'priority_queue']) {
        this.stlTemplates.set(aName, (targs, key) => {
          const t = targs[0].tid;
          const meta = { kind: 'class', name: key, size: 4, align: 4, fields: new Map(), fieldList: [], bases: [], vtable: [], ctors: [], dtor: 0, methods: new Map(), convOps: new Map(), isNativeHandle: true };
          this.typeMeta.set(key, meta);
          const getA = (vm, s) => vm.handles.get(vm.memRead(s, 'j'));
          meta.ctors.push(addMethod(meta, aName, [], 'v', (vm, s) => vm.memWrite(s, 'j', vm.allocHandle([]))).id);
          addMethod(meta, 'push', ['KR' + t], 'v', (vm, s, a) => { const arr = getA(vm, s); arr.push(vm.memRead(a, t)); if (aName === 'priority_queue') arr.sort((x, y) => x - y); });
          addMethod(meta, 'pop', [], 'v', (vm, s) => { const arr = getA(vm, s); aName === 'queue' ? arr.shift() : arr.pop(); });
          addMethod(meta, aName === 'queue' ? 'front' : 'top', [], t, (vm, s) => { const arr = getA(vm, s); return aName === 'queue' ? arr[0] : arr[arr.length - 1]; });
          addMethod(meta, 'size', [], 'j', (vm, s) => getA(vm, s).length);
          addMethod(meta, 'empty', [], 'b', (vm, s) => getA(vm, s).length === 0 ? 1 : 0);
          return key;
        });
      }
      this.stlTemplates.set('optional', (targs, key) => {
        const t = targs[0].tid;
        const meta = { kind: 'class', name: key, size: 4, align: 4, fields: new Map(), fieldList: [], bases: [], vtable: [], ctors: [], dtor: 0, methods: new Map(), convOps: new Map(), isNativeHandle: true };
        this.typeMeta.set(key, meta);
        meta.ctors.push(addMethod(meta, 'optional', [], 'v', (vm, s) => vm.memWrite(s, 'j', vm.allocHandle({ has: false, val: 0 }))).id);
        meta.ctors.push(addMethod(meta, 'optional', ['KR' + t], 'v', (vm, s, v) => vm.memWrite(s, 'j', vm.allocHandle({ has: true, val: vm.memRead(v, t) }))).id);
        addMethod(meta, 'has_value', [], 'b', (vm, s) => vm.handles.get(vm.memRead(s, 'j')).has ? 1 : 0);
        addMethod(meta, 'value', [], t, (vm, s) => { const o = vm.handles.get(vm.memRead(s, 'j')); if (!o.has) vm.throwNative('Cstd::runtime_error', 'bad_optional_access'); return o.val; });
        addMethod(meta, 'operator*', [], t, (vm, s) => vm.handles.get(vm.memRead(s, 'j')).val);
        meta.boolConv = addMethod(meta, '__bool', [], 'b', (vm, s) => vm.handles.get(vm.memRead(s, 'j')).has ? 1 : 0);
        return key;
      });

      // pair, unique_ptr, shared_ptr
      this.stlTemplates.set('pair', (targs, key) => {
        const aT = targs[0].tid, bT = targs[1].tid, aSz = Math.max(4, this.sizeofT(aT)), bSz = Math.max(4, this.sizeofT(bT));
        const meta = { kind: 'struct', name: key, size: aSz + bSz, align: 4, fields: new Map(), fieldList: [], bases: [], vtable: [], ctors: [], dtor: 0, methods: new Map(), convOps: new Map() };
        meta.fields.set('first', { name: 'first', off: 0, tid: aT }); meta.fields.set('second', { name: 'second', off: aSz, tid: bT });
        this.typeMeta.set(key, meta);
        meta.ctors.push(addMethod(meta, 'pair', ['KR' + aT, 'KR' + bT], 'v', (vm, s, a, b) => { vm.memWrite(s, aT, vm.memRead(a, aT)); vm.memWrite(s + aSz, bT, vm.memRead(b, bT)); }).id);
        return key;
      });
      this.stlTemplates.set('unique_ptr', (targs, key) => {
        const t = targs[0].tid, pT = 'P' + t;
        const meta = { kind: 'class', name: key, size: 4, align: 4, fields: new Map(), fieldList: [], bases: [], vtable: [], ctors: [], dtor: 0, methods: new Map(), convOps: new Map(), isNativeHandle: true };
        this.typeMeta.set(key, meta);
        meta.ctors.push(addMethod(meta, 'unique_ptr', [], 'v', (vm, s) => vm.memWrite(s, 'j', 0)).id);
        meta.ctors.push(addMethod(meta, 'unique_ptr', [pT], 'v', (vm, s, p) => vm.memWrite(s, 'j', p)).id);
        meta.dtor = addMethod(meta, '~unique_ptr', [], 'v', (vm, s) => { const p = vm.memRead(s, 'j'); if (p) vm.heapFree(p, false); }).id;
        addMethod(meta, 'get', [], pT, (vm, s) => vm.memRead(s, 'j'));
        addMethod(meta, 'operator*', [], 'R' + t, (vm, s) => vm.memRead(s, 'j'));
        addMethod(meta, 'operator->', [], pT, (vm, s) => vm.memRead(s, 'j'));
        return key;
      });
      this.stlTemplates.set('shared_ptr', (targs, key) => {
        const t = targs[0].tid, pT = 'P' + t;
        const meta = { kind: 'class', name: key, size: 4, align: 4, fields: new Map(), fieldList: [], bases: [], vtable: [], ctors: [], dtor: 0, methods: new Map(), convOps: new Map(), isNativeHandle: true };
        this.typeMeta.set(key, meta);
        meta.ctors.push(addMethod(meta, 'shared_ptr', [], 'v', (vm, s) => vm.memWrite(s, 'j', vm.allocHandle({ ptr: 0, rc: 0 }))).id);
        meta.ctors.push(addMethod(meta, 'shared_ptr', [pT], 'v', (vm, s, p) => vm.memWrite(s, 'j', vm.allocHandle({ ptr: p, rc: 1 }))).id);
        meta.ctors.push(addMethod(meta, 'shared_ptr', ['KR' + key], 'v', (vm, s, o) => {
          const id = vm.memRead(o, 'j'), cb = vm.handles.get(id); if (cb) cb.rc++; vm.memWrite(s, 'j', id);
        }).id);
        meta.dtor = addMethod(meta, '~shared_ptr', [], 'v', (vm, s) => {
          const cb = vm.handles.get(vm.memRead(s, 'j'));
          if (cb && --cb.rc === 0 && cb.ptr) vm.heapFree(cb.ptr, false);
        }).id;
        addMethod(meta, 'use_count', [], 'i', (vm, s) => vm.handles.get(vm.memRead(s, 'j'))?.rc || 0);
        addMethod(meta, 'get', [], pT, (vm, s) => vm.handles.get(vm.memRead(s, 'j'))?.ptr || 0);
        addMethod(meta, 'operator*', [], 'R' + t, (vm, s) => vm.handles.get(vm.memRead(s, 'j')).ptr);
        addMethod(meta, 'operator->', [], pT, (vm, s) => vm.handles.get(vm.memRead(s, 'j')).ptr);
        return key;
      });
      for (const mk of ['make_unique', 'make_shared']) {
        this.stlFnTemplates.set(mk, (targs, args) => {
          const t = targs[0].tid, smart = mk === 'make_unique' ? 'unique_ptr' : 'shared_ptr';
          const sTid = this.instantiateClassTpl(smart, [{ isType: true, tid: t }]);
          return regNative(mk, `${mk}_${t}`, args.map(a => a.tid), sTid, (vm, ...vals) => {
            const p = vm.heapAlloc(Math.max(4, this.sizeofT(t)), false);
            if (vals.length === 1) vm.memWrite(p, t, vals[0]);
            return smart === 'unique_ptr' ? p : vm.allocHandle({ ptr: p, rc: 1 });
          });
        });
      }

      // <random> (FIXED ctor minArgs bug!)
      for (const eng of ['default_random_engine', 'mt19937']) {
        const { meta: em } = addClass(stdNs, eng);
        const ctorFn = addMethod(em, eng, ['j'], 'v', (vm, s, seed = 5489) => vm.memWrite(s, 'j', seed));
        ctorFn.minArgs = 0;
        em.ctors.push(ctorFn.id);
        addMethod(em, 'operator()', [], 'j', (vm, s) => {
          let x = vm.memRead(s, 'j') || 1;
          x ^= x << 13; x ^= x >>> 17; x ^= x << 5;
          vm.memWrite(s, 'j', x >>> 0); return x >>> 0;
        });
      }
      this.stlTemplates.set('uniform_int_distribution', (targs, key) => {
        const t = targs[0]?.tid || 'i', meta = { kind: 'class', name: key, size: 4, align: 4, fields: new Map(), fieldList: [], bases: [], vtable: [], ctors: [], dtor: 0, methods: new Map(), convOps: new Map(), isNativeHandle: true };
        this.typeMeta.set(key, meta);
        const cf = addMethod(meta, 'uniform_int_distribution', [t, t], 'v', (vm, s, lo = 0, hi = 100) => vm.memWrite(s, 'j', vm.allocHandle({ lo, hi })));
        cf.minArgs = 0; meta.ctors.push(cf.id);
        addMethod(meta, 'operator()', ['z'], t, (vm, s) => { const d = vm.handles.get(vm.memRead(s, 'j')); return Math.floor(Math.random() * (d.hi - d.lo + 1)) + d.lo; });
        return key;
      });

      // <algorithm>, <ranges>, <numeric>
      const regAlgo = (ns) => {
        const iterMeta = (itTid) => this.typeMeta.get(baseT(itTid)) || { elemTid: 'i', elemSz: 4 };
        this.stlFnTemplates.set('sort', (_, args) => {
          const im = iterMeta(args[0]?.tid || ''), eT = im.elemTid, sz = im.elemSz;
          return regNative('sort', 'sort_' + eT, args.length === 3 ? [args[0].tid, args[1].tid, args[2].tid] : [args[0].tid, args[1].tid], 'v', (vm, b, e, cmp = 0) => {
            const arr = [];
            for (let p = b; p < e; p += sz) arr.push(vm.memRead(p, eT));
            if (cmp) arr.sort((x, y) => vm.callSync(cmp, [x, y]) ? -1 : 1);
            else arr.sort((x, y) => x < y ? -1 : x > y ? 1 : 0);
            for (let i = 0; i < arr.length; i++) vm.memWrite(b + i * sz, eT, arr[i]);
          });
        });
        addNsFn(ns, 'sort', ['z', 'z'], 'v', (vm, b, e) => {
          const arr = []; for (let p = b; p < e; p += 4) arr.push(vm.memRead(p, 'i'));
          arr.sort((x, y) => x - y);
          for (let i = 0; i < arr.length; i++) vm.memWrite(b + i * 4, 'i', arr[i]);
        });
        addNsFn(ns, 'reverse', ['z', 'z'], 'v', (vm, b, e) => {
          const n = ((e - b) / 4) | 0;
          for (let i = 0; i < (n >> 1); i++) { const p1 = b + i * 4, p2 = b + (n - 1 - i) * 4, t = vm.memRead(p1, 'i'); vm.memWrite(p1, 'i', vm.memRead(p2, 'i')); vm.memWrite(p2, 'i', t); }
        });
        addNsFn(ns, 'find', ['z', 'z', 'i'], 'z', (vm, b, e, val) => { for (let p = b; p < e; p += 4) if (vm.memRead(p, 'i') === val) return p; return e; });
        addNsFn(ns, 'accumulate', ['z', 'z', 'i'], 'i', (vm, b, e, init) => { let a = init; for (let p = b; p < e; p += 4) a += vm.memRead(p, 'i'); return a; });
        addNsFn(ns, 'min', ['i', 'i'], 'i', (vm, a, b) => a < b ? a : b);
        addNsFn(ns, 'max', ['i', 'i'], 'i', (vm, a, b) => a > b ? a : b);
        addNsFn(ns, 'min', ['d', 'd'], 'd', (vm, a, b) => a < b ? a : b);
        addNsFn(ns, 'max', ['d', 'd'], 'd', (vm, a, b) => a > b ? a : b);
      };
      regAlgo(stdNs); regAlgo(rangesNs);

      for (const mFn of ['sqrt', 'sin', 'cos', 'tan', 'abs', 'floor', 'ceil', 'round', 'log', 'log10', 'exp']) addNsFn(stdNs, mFn, ['d'], 'd', (vm, x) => Math[mFn](x));
      addNsFn(stdNs, 'pow', ['d', 'd'], 'd', (vm, a, b) => Math.pow(a, b));
      addNsFn(stdNs, 'abs', ['i'], 'i', (vm, x) => Math.abs(x) | 0);
      addNsFn(stdNs, 'round_to', ['d', 'i'], 'd', (vm, v, n) => Number(v.toFixed(n)));

      const mkManip = (name, params, fn) => addNsFn(stdNs, name, params, manipTid, (vm, ...a) => vm.allocHandle((v, s, st) => fn(st, ...a)));
      mkManip('setw', ['i'], (st, w) => { st.width = w; });
      mkManip('setprecision', ['i'], (st, p) => { st.prec = p; });
      const fixedAddr = this.allocStatic(4, 4), leftAddr = this.allocStatic(4, 4), rightAddr = this.allocStatic(4, 4), boolAlphaAddr = this.allocStatic(4, 4);
      stdNs.vars.set('fixed', { mode: 0, off: fixedAddr, tid: manipTid });
      stdNs.vars.set('left', { mode: 0, off: leftAddr, tid: manipTid });
      stdNs.vars.set('right', { mode: 0, off: rightAddr, tid: manipTid });
      stdNs.vars.set('boolalpha', { mode: 0, off: boolAlphaAddr, tid: manipTid });
      Object.assign(this.streamInitAddrs, { fixedAddr, leftAddr, rightAddr, boolAlphaAddr });

      if (this.mods.has('std')) this.rootScope.usings.push(stdNs);
      if (this.mods.has('PPP')) this.rootScope.usings.push(pppNs);
    }
  }

  const INFIX_BP = {
    ',': [1, 2], '=': [3, 2], '+=': [3, 2], '-=': [3, 2], '*=': [3, 2], '/=': [3, 2], '%=': [3, 2],
    '<<=': [3, 2], '>>=': [3, 2], '&=': [3, 2], '^=': [3, 2], '|=': [3, 2], '?': [4, 3],
    '||': [5, 6], '&&': [7, 8], '|': [9, 10], '^': [11, 12], '&': [13, 14],
    '==': [15, 16], '!=': [15, 16], '<': [17, 18], '<=': [17, 18], '>': [17, 18], '>=': [17, 18], '<=>': [17, 18],
    '<<': [19, 20], '>>': [19, 20], '+': [21, 22], '-': [21, 22], '*': [23, 24], '/': [23, 24], '%': [23, 24]
  };

  // ============================================================================
  // 5. POLYMORPHIC GENERATOR VM + SHADOW MEMORY + ON-DEMAND CIN
  // ============================================================================
  class VM {
    constructor(prog, opts) {
      this.prog = prog; this.opts = opts;
      this.mem = new ArrayBuffer(opts.memBytes || 2 * 1024 * 1024);
      this.dv = new DataView(this.mem); this.u8 = new Uint8Array(this.mem);
      this.shadow = new Uint8Array(this.mem.byteLength);
      this.allocs = new Map(); this.handles = new Map(); this.nextHandle = 1;
      this.ubWarnings = []; this.vfs = opts.vfs ? { ...opts.vfs } : {};
      this.heapPtr = 0x040000; this.heapEnd = 0x13FFFF;
      this.stackBase = 0x140000; this.fp = this.stackBase; this.sp = this.stackBase;
      this.tempCstrPtr = 0x000100;

      for (let i = 0; i < prog.roBytes.length; i++) {
        this.u8[prog.staticBase + i] = prog.roBytes[i];
        this.shadow[prog.staticBase + i] = 1;
      }
      this.stdout = ''; this.stderr = '';
      this.stdinBuf = opts.stdin || '';
      this.stdinClosed = !!opts.batchStdin;
      this.opStack = []; this.frames = []; this.exVal = null; this.exTid = '';
      this.steps = 0; this.pc = 0;
      this.initRuntimeStreams();
    }

    initRuntimeStreams() {
      const a = this.prog._streamAddrs || {};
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

    heapAlloc(size, isArray) {
      size = Math.max(4, alignUp(size, 4));
      if (this.heapPtr + size >= this.heapEnd) this.throwNative('Cstd::bad_alloc', 'Heap exhausted');
      const ptr = this.heapPtr; this.heapPtr += size;
      this.allocs.set(ptr, { size, isArray, freed: false });
      this.u8.fill(0, ptr, ptr + size); this.shadow.fill(1, ptr, ptr + size);
      return ptr;
    }

    heapFree(ptr, isArray) {
      if (!ptr) return;
      const a = this.allocs.get(ptr);
      if (!a) { this.ubWarnings.push(`Invalid delete on unallocated 0x${ptr.toString(16)}`); return; }
      if (a.freed) { this.ubWarnings.push(`Double free at 0x${ptr.toString(16)}`); throw new RuntimeTrap('Double free detected', this.curLine()); }
      if (a.isArray !== isArray) this.ubWarnings.push(`Mismatched delete / delete[] at 0x${ptr.toString(16)}`);
      a.freed = true; this.shadow.fill(2, ptr, ptr + a.size);
    }

    checkAddr(addr) {
      if (addr === 0) throw new RuntimeTrap('Null pointer dereference', this.curLine());
      if (addr < 0 || addr >= this.mem.byteLength) throw new RuntimeTrap(`Segfault at 0x${addr.toString(16)}`, this.curLine());
      if (this.shadow[addr] === 2) {
        this.ubWarnings.push(`Use-after-free at 0x${addr.toString(16)}`);
        throw new RuntimeTrap('Use-after-free detected', this.curLine());
      }
    }

    memRead(addr, tid) {
      this.checkAddr(addr);
      const t = baseT(tid);
      if (t === 'b' || t === 'h') return this.dv.getUint8(addr);
      if (t === 'c' || t === 'a') return this.dv.getInt8(addr);
      if (t === 's') return this.dv.getInt16(addr, true);
      if (t === 't') return this.dv.getUint16(addr, true);
      if (t === 'i') return this.dv.getInt32(addr, true);
      if (t === 'x') return this.dv.getBigInt64(addr, true);
      if (t === 'y') return this.dv.getBigUint64(addr, true);
      if (t === 'f') return this.dv.getFloat32(addr, true);
      if (t === 'd') return this.dv.getFloat64(addr, true);
      return this.dv.getUint32(addr, true);
    }

    memWrite(addr, tid, val) {
      this.checkAddr(addr);
      const t = baseT(tid);
      if (t === 'b') this.dv.setUint8(addr, val ? 1 : 0);
      else if (t === 'h') this.dv.setUint8(addr, Number(val));
      else if (t === 'c' || t === 'a') this.dv.setInt8(addr, Number(val));
      else if (t === 's') this.dv.setInt16(addr, Number(val), true);
      else if (t === 't') this.dv.setUint16(addr, Number(val), true);
      else if (t === 'i') this.dv.setInt32(addr, Number(val), true);
      else if (t === 'x') this.dv.setBigInt64(addr, BigInt(val), true);
      else if (t === 'y') this.dv.setBigUint64(addr, BigInt(val), true);
      else if (t === 'f') this.dv.setFloat32(addr, Number(val), true);
      else if (t === 'd') this.dv.setFloat64(addr, Number(val), true);
      else this.dv.setUint32(addr, Number(val) >>> 0, true);
      this.shadow[addr] = 1;
    }

    memcpy(dst, src, size) {
      this.checkAddr(dst); this.checkAddr(src);
      this.u8.copyWithin(dst, src, src + size);
      this.shadow.fill(1, dst, dst + size);
    }
    readCStr(addr) { if (!addr) return ''; let s = ''; while (this.u8[addr] !== 0 && addr < this.mem.byteLength) s += String.fromCharCode(this.u8[addr++]); return s; }
    allocTempCStr(s) {
      const a = this.tempCstrPtr;
      for (let i = 0; i < s.length; i++) this.u8[a + i] = s.charCodeAt(i) & 0xff;
      this.u8[a + s.length] = 0; this.shadow.fill(1, a, a + s.length + 1);
      return a;
    }
    curLine() { return this.prog.lineMap[this.pc] || 0; }

    throwNative(tid, msg) {
      const h = this.allocHandle(msg), addr = this.heapAlloc(4, false);
      this.memWrite(addr, 'j', h); this.exVal = addr; this.exTid = tid;
      throw { __cppEx: true };
    }

    callSync(fnId, args) {
      if (fnId < 0) return this.prog.nativeMap.get(fnId)(this, ...args);
      const fn = this.prog.funcs[fnId], baseDepth = this.frames.length, savedPc = this.pc;
      this.pushFrame(fn, args);
      while (this.frames.length > baseDepth) this.stepOne();
      this.pc = savedPc;
      return fn.ret !== 'v' ? this.opStack.pop() : undefined;
    }

    sizeofT(t) {
      const b = baseT(t);
      if (PRIM_SIZE[b] !== undefined) return PRIM_SIZE[b];
      if (b[0] === 'P' || b[0] === 'F') return 4;
      return this.prog.typeMeta.get(b)?.size || 4;
    }

    pushFrame(fn, args) {
      const prevFp = this.fp, prevSp = this.sp;
      this.fp = this.sp; this.sp = alignUp(this.fp + fn.localsSize + 64, 8);
      this.shadow.fill(1, this.fp, this.sp);
      let off = 0, sIdx = 0;
      if (fn.isMethod || fn.isCtor || fn.isDtor) { this.memWrite(this.fp, 'j', args[0]); off = 4; sIdx = 1; }
      for (let i = 0; i < fn.params.length; i++) {
        const pt = fn.params[i], slotTid = isRef(pt) ? 'j' : pt;
        const sz = Math.max(4, this.sizeofT(slotTid));
        off = alignUp(off, Math.max(4, sz));
        if (isClass(slotTid) && !this.prog.typeMeta.get(baseT(slotTid))?.isNativeHandle) this.memcpy(this.fp + off, args[sIdx + i], sz);
        else this.memWrite(this.fp + off, slotTid, args[sIdx + i]);
        off += sz;
      }
      this.frames.push({ fn, retPc: this.pc, prevFp, prevSp, scopes: [[]], catches: [] });
      this.pc = fn.pc;
    }

    runMini(startPc) {
      this.pc = startPc;
      this.frames.push({ fn: { localsSize: 0 }, retPc: -1, prevFp: this.fp, prevSp: this.sp, scopes: [[]], catches: [] });
      while (this.frames.length > 0) this.stepOne();
      return this.opStack.pop();
    }

    *execute() {
      const { initFn, mainFn } = this.prog;
      try {
        if (initFn) {
          this.pushFrame(initFn, []);
          while (this.frames.length > 0) {
            if (++this.steps > this.opts.maxSteps) throw new RuntimeTrap('Step limit exceeded', this.curLine());
            this.stepOne();
          }
        }
        this.pc = -1; this.pushFrame(mainFn, []);
        let lastLine = -1;
        while (this.frames.length > 0) {
          if (++this.steps > this.opts.maxSteps) throw new RuntimeTrap('Step limit exceeded', this.curLine());
          const prevOut = this.stdout;
          try { this.stepOne(); }
          catch (ex) {
            if (ex && ex.__needInput) {
              const inp = yield {
                status: 'input', line: this.curLine(), stdout: this.stdout, stderr: this.stderr,
                snapshot: { callStack: this.frames.map(f => f.fn.name), ubWarnings: this.ubWarnings, vfs: this.vfs }
              };
              const cinHandle = this.handles.get(this.memRead(this.prog._streamAddrs.cinAddr, 'j'));
              if (inp === null || inp === undefined) this.stdinClosed = true;
              else cinHandle.buf += String(inp) + '\n';
              continue;
            }
            if (ex && ex.__cppEx) this.handleException();
            else throw ex;
          }
          const ln = this.curLine();
          if (ln !== lastLine || this.stdout !== prevOut) {
            lastLine = ln;
            yield { status: 'step', line: ln, stdout: this.stdout, stderr: this.stderr, snapshot: { callStack: this.frames.map(f => f.fn.name), ubWarnings: this.ubWarnings, vfs: this.vfs } };
          }
        }
        let leak = 0; for (const [, a] of this.allocs) if (!a.freed) leak += a.size;
        if (leak > 0) this.ubWarnings.push(`Memory leak: ${leak} bytes not freed`);
        const exitCode = this.opStack.length ? Number(this.opStack.pop()) : 0;
        yield { status: 'done', line: 0, stdout: this.stdout, stderr: this.stderr, exitCode, snapshot: { ubWarnings: this.ubWarnings, vfs: this.vfs } };
      } catch (e) {
        const msg = e instanceof RuntimeTrap ? `${e.message} (line ${e.line})` : (e.message || String(e));
        this.stderr += `\nRuntime Error: ${msg}\n`;
        yield { status: 'error', line: this.curLine(), stdout: this.stdout, stderr: this.stderr, exitCode: 1, snapshot: { ubWarnings: this.ubWarnings, vfs: this.vfs } };
      }
    }

    unwindScope(list) { for (let i = list.length - 1; i >= 0; i--) this.callSync(list[i].dtor, [list[i].addr]); }

    handleException() {
      while (this.frames.length > 0) {
        const fr = this.frames[this.frames.length - 1];
        if (fr.catches.length > 0) {
          const c = fr.catches.pop();
          const h = c.handlers.find(x => x.tid === '...' || x.tid === this.exTid);
          if (h) {
            while (fr.scopes.length > c.scopeDepth) this.unwindScope(fr.scopes.pop());
            if (h.off >= 0) this.memWrite(this.fp + h.off, 'j', this.exVal);
            this.pc = h.pc; return;
          }
        }
        while (fr.scopes.length > 0) this.unwindScope(fr.scopes.pop());
        this.fp = fr.prevFp; this.sp = fr.prevSp; this.frames.pop();
      }
      const msg = typeof this.exVal === 'number' ? (this.handles.get(this.memRead(this.exVal, 'j')) || this.exTid) : this.exTid;
      throw new RuntimeTrap(`Uncaught C++ exception (${this.exTid}): ${msg}`, this.curLine());
    }

    stepOne() {
      const savedPc = this.pc;
      const ins = this.prog.bc[this.pc++];
      if (!ins) { this.frames.pop(); return; }
      const [op, a, b] = ins, fr = this.frames[this.frames.length - 1], st = this.opStack;
      switch (op) {
        case 'LIT': st.push(a); break;
        case 'LOAD': st.push(this.memRead(st.pop(), a)); break;
        case 'STORE': {
          const val = st.pop(), addr = st.pop();
          if (isClass(a) && !this.prog.typeMeta.get(baseT(a))?.isNativeHandle) this.memcpy(addr, val, this.sizeofT(a));
          else this.memWrite(addr, a, val);
          st.push(addr); break;
        }
        case 'LEA': st.push(a === 0 ? b : a === 1 ? (this.fp + b) : (st.pop() + b)); break;
        case 'STK': if (a === 0) st.push(st[st.length - 1]); else if (a === 1) st.pop(); else { const x = st.pop(), y = st.pop(); st.push(x, y); } break;
        case 'BIN': { const r = st.pop(), l = st.pop(); st.push(this.evalBin(a, b, l, r)); break; }
        case 'UN': {
          const v = st.pop();
          if (a === '-') st.push(-v); else if (a === '~') st.push(~v); else if (a === '!') st.push(v ? 0 : 1);
          else if (a === 'pre++' || a === 'pre--') {
            const c = this.memRead(v, b), d = isPtr(b) ? this.sizeofT(deref(b)) : 1;
            this.memWrite(v, b, a === 'pre++' ? c + d : c - d); st.push(v);
          } else if (a === 'post++' || a === 'post--') {
            const c = this.memRead(v, b), d = isPtr(b) ? this.sizeofT(deref(b)) : 1;
            this.memWrite(v, b, a === 'post++' ? c + d : c - d); st.push(c);
          } else if (a.startsWith('cast:')) {
            const to = a.slice(5);
            if (to === 'b') st.push(v ? 1 : 0);
            else if (to === 'x' || to === 'y') st.push(BigInt(Math.trunc(Number(v))));
            else if (to === 'd' || to === 'f') st.push(Number(v));
            else if (to === 'i') st.push(Number(v) | 0);
            else if (to === 'j') st.push(Number(v) >>> 0);
            else st.push(Number(v));
          }
          break;
        }
        case 'JMP': this.pc = a; break;
        case 'JZ': { const c = st.pop(); if (b ? !!c : !c) this.pc = a; break; }
        case 'CALL': {
          const args = st.splice(st.length - b, b);
          if (a < 0) {
            try {
              const r = this.prog.nativeMap.get(a)(this, ...args);
              if (r !== undefined) st.push(r);
            } catch (ex) {
              if (ex && ex.__needInput) { this.pc = savedPc; st.push(...args); }
              throw ex;
            }
          } else this.pushFrame(this.prog.funcs[a], args);
          break;
        }
        case 'VCALL': {
          const args = st.splice(st.length - b, b), vptr = this.memRead(args[0], 'j'), fnId = this.memRead(vptr + a * 4, 'i');
          this.pushFrame(this.prog.funcs[fnId], args); break;
        }
        case 'ICALL': {
          const fnId = st.pop(), args = st.splice(st.length - a, a);
          if (fnId < 0) { const r = this.prog.nativeMap.get(fnId)(this, ...args); if (r !== undefined) st.push(r); }
          else this.pushFrame(this.prog.funcs[fnId], args);
          break;
        }
        case 'RET': {
          const rv = a ? st.pop() : undefined;
          while (fr.scopes.length > 0) this.unwindScope(fr.scopes.pop());
          this.fp = fr.prevFp; this.sp = fr.prevSp; this.pc = fr.retPc; this.frames.pop();
          if (a) st.push(rv); break;
        }
        case 'SCOPE': {
          if (a === 0) fr.scopes.push([]);
          else if (a === 1) fr.scopes[fr.scopes.length - 1].push({ addr: st.pop(), dtor: b });
          else if (a === 2) this.unwindScope(fr.scopes.pop());
          else if (a === 3) { while (fr.scopes.length > b) this.unwindScope(fr.scopes.pop()); }
          break;
        }
        case 'EX': {
          if (a === 0) fr.catches.push({ handlers: b, scopeDepth: fr.scopes.length });
          else if (a === 1) fr.catches.pop();
          else if (a === 2) { this.exVal = st.pop(); this.exTid = b; throw { __cppEx: true }; }
          break;
        }
      }
    }

    evalBin(op, tid, l, r) {
      if (tid === 'x' || tid === 'y') {
        const bl = BigInt(l), br = BigInt(r);
        switch (op) {
          case '+': return bl + br; case '-': return bl - br; case '*': return bl * br;
          case '/': if (br === 0n) throw new RuntimeTrap('Division by zero', this.curLine()); return bl / br;
          case '%': return bl % br; case '&': return bl & br; case '|': return bl | br; case '^': return bl ^ br;
          case '<<': return bl << br; case '>>': return bl >> br;
          case '==': return bl === br ? 1 : 0; case '!=': return bl !== br ? 1 : 0;
          case '<': return bl < br ? 1 : 0; case '<=': return bl <= br ? 1 : 0;
          case '>': return bl > br ? 1 : 0; case '>=': return bl >= br ? 1 : 0;
        }
      }
      switch (op) {
        case '+': return tid === 'i' ? (l + r) | 0 : tid === 'j' ? (l + r) >>> 0 : l + r;
        case '-': return tid === 'i' ? (l - r) | 0 : tid === 'j' ? (l - r) >>> 0 : l - r;
        case '*': return tid === 'i' ? Math.imul(l, r) : tid === 'j' ? Math.imul(l, r) >>> 0 : l * r;
        case '/': if (r === 0 && isInt(tid)) throw new RuntimeTrap('Division by zero', this.curLine()); return isInt(tid) ? ((l / r) | 0) : l / r;
        case '%': if (r === 0) throw new RuntimeTrap('Modulo by zero', this.curLine()); return (l % r) | 0;
        case '&': return l & r; case '|': return l | r; case '^': return l ^ r;
        case '<<': return l << r; case '>>': return tid === 'j' ? l >>> r : l >> r;
        case '==': return l === r ? 1 : 0; case '!=': return l !== r ? 1 : 0;
        case '<': return l < r ? 1 : 0; case '<=': return l <= r ? 1 : 0;
        case '>': return l > r ? 1 : 0; case '>=': return l >= r ? 1 : 0;
        case '<=>': return l < r ? -1 : l > r ? 1 : 0;
      }
      return 0;
    }
  }

  if (typeof module !== 'undefined' && module.exports) module.exports = CppEngine;
  else root.CppEngine = CppEngine;
})(typeof globalThis !== 'undefined' ? globalThis : this);
