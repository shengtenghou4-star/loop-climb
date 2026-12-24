/* ===== minipy · 词法分析 ===== */
class PySyntaxErr {
  constructor(msg, ln, col, kind) { this.msg = msg; this.ln = ln; this.col = col; this.kind = kind || 'SyntaxError'; }
}
const PY_KW = new Set(['False', 'None', 'True', 'and', 'as', 'assert', 'async', 'await', 'break', 'class', 'continue', 'def', 'del', 'elif', 'else', 'except', 'finally', 'for', 'from', 'global', 'if', 'import', 'in', 'is', 'lambda', 'nonlocal', 'not', 'or', 'pass', 'raise', 'return', 'try', 'while', 'with', 'yield']);
const OP3 = new Set(['**=', '//=', '>>=', '<<=', '...']);
const OP2 = new Set(['**', '//', '>>', '<<', '<=', '>=', '==', '!=', '->', ':=', '+=', '-=', '*=', '/=', '%=', '&=', '|=', '^=', '@=']);
const OP1 = new Set('+-*/%@&|^~<>()[]{},:.;='.split(''));
const RE_IDS = /[\p{L}\p{Nl}_]/u, RE_IDC = /[\p{L}\p{Nl}\p{Mn}\p{Mc}\p{Nd}\p{Pc}_]/u;
const RE_NOPRINT = /[\p{Cc}\p{Cf}\p{Cs}\p{Co}\p{Cn}\p{Zl}\p{Zp}\p{Zs}]/u;
const isIdS = c => (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c === '_' || (c > '\x7f' && RE_IDS.test(c));
const isIdC = c => (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c === '_' || (c >= '0' && c <= '9') || (c > '\x7f' && RE_IDC.test(c));
const isDig = c => c >= '0' && c <= '9';
const STR_PREFIX = /^(r|u|f|b|br|rb|fr|rf)$/;

function pyLex(src) {
  src = src.replace(/\r\n?/g, '\n');
  if (src.charCodeAt(0) === 0xFEFF) src = src.slice(1);
  const toks = [], n = src.length;
  let i = 0, ln = 1, ls = 0, bol = true;
  const ind = [0], alt = [0], br = [];
  const err = (msg, l, c, kind) => { throw new PySyntaxErr(msg, l == null ? ln : l, c == null ? i - ls : c, kind); };
  const push = (t, v, l, c, x) => { const k = { t, v, ln: l, col: c, eln: ln, ecol: i - ls }; if (x) Object.assign(k, x); toks.push(k); return k; };

  const escape = (out, l0, c0, bytes) => {
    // i 指向反斜杠
    const e = src[i + 1];
    if (e === undefined) { i++; return out + '\\'; }
    if (e === '\n') { i += 2; ln++; ls = i; return out; }
    const simple = { '\\': '\\', "'": "'", '"': '"', a: '\x07', b: '\b', f: '\f', n: '\n', r: '\r', t: '\t', v: '\v' };
    if (simple[e] !== undefined) { i += 2; return out + simple[e]; }
    if (e >= '0' && e <= '7') { let j = i + 1, s = ''; while (j < i + 4 && src[j] >= '0' && src[j] <= '7') s += src[j++]; i = j; return out + String.fromCharCode(parseInt(s, 8)); }
    const hex = (k, name) => {
      const h = src.substr(i + 2, k);
      if (h.length < k || !/^[0-9a-fA-F]+$/.test(h)) err(`(unicode error) 'unicodeescape' codec can't decode bytes in position 0-${1 + h.length}: truncated ${name} escape`, l0, c0);
      i += 2 + k; const cp = parseInt(h, 16);
      if (cp > 0x10ffff) err("(unicode error) 'unicodeescape' codec can't decode bytes: illegal Unicode character", l0, c0);
      return out + String.fromCodePoint(cp);
    };
    if (e === 'x') return hex(2, '\\xXX');
    if (!bytes && e === 'u') return hex(4, '\\uXXXX');
    if (!bytes && e === 'U') return hex(8, '\\UXXXXXXXX');
    if (!bytes && e === 'N') err('(unicode error) \\N{...} 这种按名字写的字符暂不支持', l0, c0);
    i += 2; return out + '\\' + e;
  };

  // 普通字符串：i 指向开头引号
  const scanStr = (prefix, l0, c0) => {
    const raw = prefix.includes('r'), isF = prefix.includes('f'), isB = prefix.includes('b');
    const q = src[i], triple = src.substr(i, 3) === q + q + q, ql = triple ? 3 : 1;
    i += ql;
    if (isF) { const parts = scanF(q, triple, raw, l0, c0); push('fstr', parts, l0, c0); return; }
    let out = '';
    for (;;) {
      if (i >= n) err(triple ? `unterminated triple-quoted string literal (detected at line ${ln})` : `unterminated string literal (detected at line ${ln})`, l0, c0);
      const ch = src[i];
      if (ch === q && (!triple || (src[i + 1] === q && src[i + 2] === q))) { i += ql; break; }
      if (ch === '\n') {
        if (!triple) err(`unterminated string literal (detected at line ${l0})`, l0, c0);
        out += '\n'; i++; ln++; ls = i; continue;
      }
      if (ch === '\\') {
        if (raw) {
          const nx = src[i + 1];
          if (nx === undefined) { out += '\\'; i++; continue; }
          if (nx === '\n') { out += '\\\n'; i += 2; ln++; ls = i; continue; }
          out += '\\' + nx; i += 2; continue;
        }
        out = escape(out, l0, c0, isB); continue;
      }
      out += ch; i++;
    }
    push('str', out, l0, c0, { b: isB });
  };

  // 跳过表达式里嵌套的字符串（f-string 里用）
  const skipInnerStr = () => {
    let k = i, pre = '';
    const q = src[k], triple = src.substr(k, 3) === q + q + q, ql = triple ? 3 : 1;
    k += ql;
    for (;;) {
      if (k >= n) err('f-string: unterminated string');
      const ch = src[k];
      if (ch === '\\') { k += 2; continue; }
      if (ch === '\n') { if (!triple) err('f-string: unterminated string'); ln++; ls = k + 1; }
      if (ch === q && (!triple || (src[k + 1] === q && src[k + 2] === q))) { k += ql; break; }
      k++;
    }
    i = k; return pre;
  };

  const scanField = (outerQ, outerTriple) => {
    const fl = ln, fc = i - ls; i++;
    const st = i; let depth = 0, end = -1, debug = null;
    for (;;) {
      if (i >= n) err("f-string: expecting '}'", fl, fc);
      const ch = src[i];
      if (ch === outerQ && !outerTriple && depth === 0 && src.substr(i, 1) === outerQ) {
        // 同种引号：3.12 允许嵌套，但这里大多是漏了右花括号
        if (src[i + 1] !== outerQ) err("f-string: expecting '}'", fl, fc);
      }
      if (ch === '\n') { i++; ln++; ls = i; continue; }
      if (ch === "'" || ch === '"') { skipInnerStr(); continue; }
      if (ch === '(' || ch === '[' || ch === '{') { depth++; i++; continue; }
      if (ch === ')' || ch === ']' || (ch === '}' && depth > 0)) { depth--; i++; continue; }
      if (depth === 0) {
        if (ch === '}') { end = i; break; }
        if (ch === '!' && src[i + 1] !== '=') { end = i; break; }
        if (ch === ':') { end = i; break; }
        if (ch === '=' && src[i + 1] !== '=' && !'=!<>'.includes(src[i - 1])) {
          // {x=} 调试写法
          let k = i + 1; while (src[k] === ' ') k++;
          if (src[k] === '}' || src[k] === '!' || src[k] === ':') { debug = src.slice(st, k); end = i; i = k; break; }
        }
      }
      i++;
    }
    const expr = src.slice(st, end);
    if (!expr.trim()) err("f-string: valid expression required before '" + src[i] + "'", fl, fc + 1);
    let conv = null, spec = null;
    if (src[i] === '!') {
      conv = src[i + 1]; i += 2;
      if (!'rsa'.includes(conv || 'x')) err("f-string: invalid conversion character: expected 's', 'r', or 'a'", fl, fc);
    }
    if (src[i] === ':') {
      i++;
      const parts = []; let lit = '';
      for (;;) {
        if (i >= n) err("f-string: expecting '}'", fl, fc);
        const ch = src[i];
        if (ch === '}') break;
        if (ch === '{') { if (lit) { parts.push(lit); lit = ''; } parts.push(scanField(outerQ, outerTriple)); continue; }
        if (ch === '\n') { ln++; ls = i + 1; }
        lit += ch; i++;
      }
      if (lit) parts.push(lit);
      spec = parts;
    }
    if (src[i] !== '}') err("f-string: expecting '}'", fl, fc);
    i++;
    return { expr, ln: fl, col: fc + 1, conv, spec, debug };
  };

  const scanF = (q, triple, raw, l0, c0) => {
    const parts = []; let lit = '';
    for (;;) {
      if (i >= n) err(triple ? `unterminated triple-quoted f-string literal (detected at line ${ln})` : `unterminated f-string literal (detected at line ${ln})`, l0, c0);
      const ch = src[i];
      if (ch === q && (!triple || (src[i + 1] === q && src[i + 2] === q))) { i += triple ? 3 : 1; break; }
      if (ch === '\n') {
        if (!triple) err(`unterminated f-string literal (detected at line ${l0})`, l0, c0);
        lit += '\n'; i++; ln++; ls = i; continue;
      }
      if (ch === '\\' && !raw) { lit = escape(lit, l0, c0, false); continue; }
      if (ch === '\\' && raw) { lit += '\\' + (src[i + 1] || ''); i += 2; continue; }
      if (ch === '{') {
        if (src[i + 1] === '{') { lit += '{'; i += 2; continue; }
        if (lit) { parts.push(lit); lit = ''; }
        parts.push(scanField(q, triple)); continue;
      }
      if (ch === '}') {
        if (src[i + 1] === '}') { lit += '}'; i += 2; continue; }
        err("f-string: single '}' is not allowed", ln, i - ls);
      }
      lit += ch; i++;
    }
    if (lit) parts.push(lit);
    return parts;
  };

  const scanNum = (l0, c0) => {
    let j = i, isF = false, v;
    if (src[j] === '0' && /[xXoObB]/.test(src[j + 1] || '')) {
      const base = { x: 16, o: 8, b: 2 }[src[j + 1].toLowerCase()];
      j += 2; const st = j;
      while (j < n && /[0-9a-zA-Z_]/.test(src[j])) j++;
      const txt = src.slice(st, j).replace(/_/g, '');
      const okc = base === 16 ? /^[0-9a-fA-F]+$/ : base === 8 ? /^[0-7]+$/ : /^[01]+$/;
      if (!txt || !okc.test(txt)) err(`invalid ${base === 16 ? 'hexadecimal' : base === 8 ? 'octal' : 'binary'} literal`, l0, c0);
      let b = 0n; for (const ch of txt) b = b * BigInt(base) + BigInt(parseInt(ch, base));
      v = b;
    } else {
      while (j < n && (isDig(src[j]) || src[j] === '_')) j++;
      if (src[j] === '.') { isF = true; j++; while (j < n && (isDig(src[j]) || src[j] === '_')) j++; }
      if ((src[j] === 'e' || src[j] === 'E') && (isDig(src[j + 1] || '') || ((src[j + 1] === '+' || src[j + 1] === '-') && isDig(src[j + 2] || '')))) {
        isF = true; j += 2; while (j < n && (isDig(src[j]) || src[j] === '_')) j++;
      }
      const txt = src.slice(i, j).replace(/_/g, '');
      if (src[j] === 'j' || src[j] === 'J') err('复数（j 结尾的数字）暂不支持', l0, c0);
      if (!isF && txt.length > 1 && txt[0] === '0' && /[1-9]/.test(txt)) err('leading zeros in decimal integer literals are not permitted; use an 0o prefix for octal integers', l0, c0);
      v = isF ? Number(txt) : BigInt(txt);
    }
    if (j < n && isIdC(src[j])) {
      let k = j; while (k < n && isIdC(src[k])) k++;
      const w = src.slice(j, k);
      if (!['if', 'else', 'and', 'or', 'in', 'is', 'not', 'for'].includes(w)) err('invalid decimal literal', l0, j - ls);
    }
    i = j;
    if (!isF && v >= -9007199254740991n && v <= 9007199254740991n) v = Number(v);
    push('num', v, l0, c0, { f: isF });
  };

  for (;;) {
    if (bol && br.length === 0) {
      let col = 0, acol = 0, j = i;
      for (; j < n; j++) {
        const ch = src[j];
        if (ch === ' ') { col++; acol++; }
        else if (ch === '\t') { col = (Math.floor(col / 8) + 1) * 8; acol++; }
        else if (ch === '\f') { col = 0; acol = 0; }
        else break;
      }
      if (j >= n) { i = j; break; }
      const ch = src[j];
      if (ch === '#' || ch === '\n') {
        while (j < n && src[j] !== '\n') j++;
        if (j < n) { j++; ln++; ls = j; }
        i = j; continue;
      }
      if (ch === '\\' && src[j + 1] === '\n') { i = j + 2; ln++; ls = i; continue; }
      i = j;
      const top = ind[ind.length - 1], atop = alt[alt.length - 1];
      if (col === top) { if (acol !== atop) err('inconsistent use of tabs and spaces in indentation', ln, 0, 'TabError'); }
      else if (col > top) {
        if (acol <= atop) err('inconsistent use of tabs and spaces in indentation', ln, 0, 'TabError');
        ind.push(col); alt.push(acol); push('in', null, ln, 0);
      } else {
        while (col < ind[ind.length - 1]) { ind.pop(); alt.pop(); push('de', null, ln, col); }
        if (col !== ind[ind.length - 1]) err('unindent does not match any outer indentation level', ln, i - ls, 'IndentationError');
        if (acol !== alt[alt.length - 1]) err('inconsistent use of tabs and spaces in indentation', ln, 0, 'TabError');
      }
      bol = false;
    }
    if (i >= n) break;
    const c = src[i];
    if (c === ' ' || c === '\t' || c === '\f') { i++; continue; }
    if (c === '#') { while (i < n && src[i] !== '\n') i++; continue; }
    if (c === '\n') {
      if (br.length === 0) { push('nl', null, ln, i - ls); bol = true; }
      i++; ln++; ls = i; continue;
    }
    if (c === '\\') {
      if (src[i + 1] === '\n') { i += 2; ln++; ls = i; continue; }
      if (i + 1 >= n) err('unexpected EOF while parsing');
      err('unexpected character after line continuation character');
    }
    const c0 = i - ls, l0 = ln;
    if (isIdS(c)) {
      let j = i + 1;
      while (j < n && isIdC(src[j])) j++;
      const w = src.slice(i, j);
      if (j < n && (src[j] === '"' || src[j] === "'") && w.length <= 2 && STR_PREFIX.test(w.toLowerCase())) { i = j; scanStr(w.toLowerCase(), l0, c0); continue; }
      i = j;
      push(PY_KW.has(w) ? 'kw' : 'name', w.normalize('NFKC'), l0, c0);
      continue;
    }
    if (isDig(c) || (c === '.' && isDig(src[i + 1] || ''))) { scanNum(l0, c0); continue; }
    if (c === '"' || c === "'") { scanStr('', l0, c0); continue; }
    const o3 = src.substr(i, 3), o2 = src.substr(i, 2);
    const op = OP3.has(o3) ? o3 : OP2.has(o2) ? o2 : OP1.has(c) ? c : null;
    if (op) {
      i += op.length;
      if (op === '(' || op === '[' || op === '{') br.push({ ch: op, ln: l0, col: c0 });
      else if (op === ')' || op === ']' || op === '}') {
        if (!br.length) err(`unmatched '${op}'`, l0, c0);
        const o = br.pop(), want = { '(': ')', '[': ']', '{': '}' }[o.ch];
        if (want !== op) err(`closing parenthesis '${op}' does not match opening parenthesis '${o.ch}'` + (o.ln !== l0 ? ` on line ${o.ln}` : ''), l0, c0);
      }
      push('op', op, l0, c0);
      continue;
    }
    if (c === '!' || c === '$' || c === '?' || c === '`') err('invalid syntax', l0, c0);
    const cp = src.codePointAt(i), hx = cp.toString(16).toUpperCase().padStart(4, '0');
    const chs = String.fromCodePoint(cp);
    if (!RE_NOPRINT.test(chs)) err(`invalid character '${chs}' (U+${hx})`, l0, c0);
    err(`invalid non-printable character U+${hx}`, l0, c0);
  }
  if (br.length) { const o = br[br.length - 1]; err(`'${o.ch}' was never closed`, o.ln, o.col); }
  if (toks.length && toks[toks.length - 1].t !== 'nl' && toks[toks.length - 1].t !== 'de') push('nl', null, ln, i - ls);
  while (ind.length > 1) { ind.pop(); push('de', null, ln, 0); }
  push('eof', null, ln, i - ls);
  return toks;
}

;
/* ===== minipy · 语法分析 ===== */
const AUG = new Set(['+=', '-=', '*=', '/=', '//=', '%=', '**=', '>>=', '<<=', '&=', '|=', '^=', '@=']);
const COMP_OPS = new Set(['<', '>', '==', '>=', '<=', '!=']);
const TARGET_KIND = { Call: 'function call', Const: 'literal', FStr: 'f-string expression', BinOp: 'expression', UnaryOp: 'expression', BoolOp: 'expression', Compare: 'comparison', IfExp: 'conditional expression', Lambda: 'lambda', ListComp: 'list comprehension', SetComp: 'set comprehension', DictComp: 'dict comprehension', GenExp: 'generator expression', Dict: 'dict literal', Set: 'set display', NamedExpr: 'named expression', Yield: 'yield expression', YieldFrom: 'yield expression', Await: 'await expression' };

class PyParser {
  constructor(toks) { this.t = toks; this.p = 0; }
  get c() { return this.t[this.p]; }
  la(k) { return this.t[this.p + k] || this.t[this.t.length - 1]; }
  nx() { return this.t[this.p++]; }
  op(v) { const c = this.t[this.p]; return c.t === 'op' && c.v === v; }
  kw(v) { const c = this.t[this.p]; return c.t === 'kw' && c.v === v; }
  eat(v) { if (this.op(v)) { this.p++; return true; } return false; }
  eatKw(v) { if (this.kw(v)) { this.p++; return true; } return false; }
  fail(msg, tok, kind) { tok = tok || this.c; throw new PySyntaxErr(msg || 'invalid syntax', tok.ln, tok.col, kind); }
  expect(v, msg) { if (!this.eat(v)) this.fail(msg || (v === ')' || v === ']' || v === '}' ? 'invalid syntax. Perhaps you forgot a comma?' : 'invalid syntax')); }
  name() { const c = this.c; if (c.t !== 'name') this.fail('invalid syntax'); this.p++; return c.v; }

  file() {
    const body = [];
    while (this.c.t !== 'eof') {
      if (this.c.t === 'nl') { this.p++; continue; }
      if (this.c.t === 'de') { this.p++; continue; }
      body.push(...this.stmt());
    }
    return body;
  }

  stmt() {
    const c = this.c;
    if (c.t === 'in') this.fail('unexpected indent', c, 'IndentationError');
    if (c.t === 'kw') {
      switch (c.v) {
        case 'if': return [this.ifStmt('if')];
        case 'while': return [this.whileStmt()];
        case 'for': return [this.forStmt()];
        case 'try': return [this.tryStmt()];
        case 'with': return [this.withStmt()];
        case 'def': return [this.funcDef([])];
        case 'class': return [this.classDef([])];
        case 'async': this.fail('async 语法暂不支持');
      }
    }
    if (c.t === 'op' && c.v === '@') return [this.decorated()];
    return this.simple();
  }

  simple() {
    const out = [];
    for (;;) {
      out.push(this.small());
      if (this.eat(';')) { if (this.c.t === 'nl' || this.c.t === 'eof') break; continue; }
      break;
    }
    if (this.c.t === 'nl') { this.p++; return out; }
    if (this.c.t === 'eof' || this.c.t === 'de') return out;
    const prev = this.t[this.p - 1], st = out[out.length - 1];
    if (st && st.k === 'Expr' && st.v.k === 'Name' && st.v.id === 'print' && (this.c.t === 'str' || this.c.t === 'name' || this.c.t === 'num')) this.fail("Missing parentheses in call to 'print'. Did you mean print(...)?", prev);
    this.fail('invalid syntax');
  }

  small() {
    const c = this.c, ln = c.ln;
    if (c.t === 'kw') {
      switch (c.v) {
        case 'pass': this.p++; return { k: 'Pass', ln };
        case 'break': this.p++; return { k: 'Break', ln, col: c.col };
        case 'continue': this.p++; return { k: 'Continue', ln, col: c.col };
        case 'return': {
          this.p++;
          const v = this.atEnd() ? null : this.starList();
          return { k: 'Return', v, ln, col: c.col };
        }
        case 'raise': {
          this.p++;
          if (this.atEnd()) return { k: 'Raise', exc: null, cause: null, ln };
          const exc = this.test(); let cause = null;
          if (this.eatKw('from')) cause = this.test();
          return { k: 'Raise', exc, cause, ln };
        }
        case 'global': case 'nonlocal': {
          this.p++; const names = [this.name()];
          while (this.eat(',')) names.push(this.name());
          return { k: c.v === 'global' ? 'Global' : 'Nonlocal', names, ln, col: c.col };
        }
        case 'del': {
          this.p++; const tg = this.exprList();
          const ts = tg.k === 'Tuple' && !tg.paren ? tg.elts : [tg];
          ts.forEach(x => this.checkDel(x));
          return { k: 'Del', targets: ts, ln };
        }
        case 'assert': {
          this.p++; const test = this.test(); let msg = null;
          if (this.eat(',')) msg = this.test();
          return { k: 'Assert', test, msg, ln };
        }
        case 'import': {
          this.p++; const names = [];
          do {
            let nm = this.name(); while (this.eat('.')) nm += '.' + this.name();
            const as = this.eatKw('as') ? this.name() : null;
            names.push({ name: nm, as });
          } while (this.eat(','));
          return { k: 'Import', names, ln };
        }
        case 'from': {
          this.p++; let lvl = 0;
          while (this.op('.') || this.op('...')) { lvl += this.c.v.length; this.p++; }
          let mod = '';
          if (!this.kw('import')) { mod = this.name(); while (this.eat('.')) mod += '.' + this.name(); }
          if (!this.eatKw('import')) this.fail('invalid syntax');
          if (this.eat('*')) return { k: 'ImportFrom', mod, lvl, names: '*', ln };
          const par = this.eat('('), names = [];
          do {
            if (par && this.op(')')) break;
            const nm = this.name(), as = this.eatKw('as') ? this.name() : null;
            names.push({ name: nm, as });
          } while (this.eat(','));
          if (par) this.expect(')');
          return { k: 'ImportFrom', mod, lvl, names, ln };
        }
      }
    }
    return this.exprStmt();
  }

  atEnd() { const c = this.c; return c.t === 'nl' || c.t === 'eof' || (c.t === 'op' && c.v === ';') || c.t === 'de'; }

  exprStmt() {
    const c = this.c, ln = c.ln;
    const first = this.kw('yield') ? this.yieldExpr() : this.starList();
    if (this.op('=')) {
      const parts = [first];
      while (this.eat('=')) parts.push(this.kw('yield') ? this.yieldExpr() : this.starList());
      const v = parts.pop();
      parts.forEach(t => this.checkTarget(t, true));
      return { k: 'Assign', targets: parts, v, ln };
    }
    if (this.c.t === 'op' && AUG.has(this.c.v)) {
      const op = this.nx().v;
      if (!(first.k === 'Name' || first.k === 'Attr' || first.k === 'Sub')) {
        const kind = first.k === 'Tuple' ? 'tuple' : first.k === 'List' ? 'list' : (TARGET_KIND[first.k] || 'expression');
        this.fail(`'${kind}' is an illegal expression for augmented assignment`, c);
      }
      const v = this.kw('yield') ? this.yieldExpr() : this.starList();
      return { k: 'AugAssign', target: first, op: op.slice(0, -1), v, ln };
    }
    if (this.op(':') && (first.k === 'Name' || first.k === 'Attr' || first.k === 'Sub')) {
      this.p++; const ann = this.test(); let v = null;
      if (this.eat('=')) v = this.kw('yield') ? this.yieldExpr() : this.starList();
      return { k: 'AnnAssign', target: first, ann, v, ln };
    }
    if (first.k === 'Starred') this.fail("can't use starred expression here", c);
    return { k: 'Expr', v: first, ln };
  }

  checkTarget(t, assign) {
    switch (t.k) {
      case 'Name': case 'Attr': case 'Sub': return;
      case 'Tuple': case 'List': {
        let stars = 0;
        for (const e of t.elts) { if (e.k === 'Starred') { stars++; this.checkTarget(e.v, false); } else this.checkTarget(e, false); }
        if (stars > 1) this.fail('multiple starred expressions in assignment', t);
        return;
      }
      case 'Starred': this.fail('starred assignment target must be in a list or tuple', t);
    }
    const kind = t.k === 'Const' && (t.v === null || t.v === true || t.v === false) ? String(t.v === null ? 'None' : t.v ? 'True' : 'False') : (TARGET_KIND[t.k] || 'expression');
    this.fail(`cannot assign to ${kind}` + (assign && t.k !== 'NamedExpr' ? " here. Maybe you meant '==' instead of '='?" : ''), t);
  }

  checkDel(t) {
    if (t.k === 'Name' || t.k === 'Attr' || t.k === 'Sub') return;
    if ((t.k === 'Tuple' || t.k === 'List')) { t.elts.forEach(x => this.checkDel(x)); return; }
    this.fail(`cannot delete ${TARGET_KIND[t.k] || 'expression'}`, t);
  }

  colon(kwTok) {
    if (this.eat(':')) return;
    if (this.op('=')) this.fail("invalid syntax. Maybe you meant '==' or ':=' instead of '='?", this.t[this.p - 1]);
    this.fail("expected ':'", this.t[this.p - 1].t === 'op' ? this.c : { ln: this.t[this.p - 1].ln, col: this.t[this.p - 1].ecol });
  }

  block(what, ln) {
    if (this.c.t === 'nl') {
      this.p++;
      if (this.c.t !== 'in') this.fail(`expected an indented block after ${what} on line ${ln}`, this.c, 'IndentationError');
      this.p++;
      const body = [];
      while (this.c.t !== 'de' && this.c.t !== 'eof') {
        if (this.c.t === 'nl') { this.p++; continue; }
        body.push(...this.stmt());
      }
      if (this.c.t === 'de') this.p++;
      return body;
    }
    if (this.c.t === 'eof') this.fail(`expected an indented block after ${what} on line ${ln}`, this.c, 'IndentationError');
    return this.simple();
  }

  ifStmt(kwd) {
    const c = this.nx(), ln = c.ln;
    const test = this.namedTest();
    this.colon();
    const body = this.block(`'${kwd}' statement`, ln);
    let orelse = [];
    if (this.kw('elif')) orelse = [this.ifStmt('elif')];
    else if (this.kw('else')) {
      const e = this.nx();
      if (this.kw('if')) this.fail("expected ':'", this.c);
      this.colon(); orelse = this.block("'else' statement", e.ln);
    }
    return { k: 'If', test, body, orelse, ln };
  }

  whileStmt() {
    const c = this.nx(), ln = c.ln;
    const test = this.namedTest(); this.colon();
    const body = this.block("'while' statement", ln);
    let orelse = [];
    if (this.kw('else')) { const e = this.nx(); this.colon(); orelse = this.block("'else' statement", e.ln); }
    return { k: 'While', test, body, orelse, ln };
  }

  forStmt() {
    const c = this.nx(), ln = c.ln;
    const target = this.targetList();
    if (!this.eatKw('in')) this.fail('invalid syntax');
    const iter = this.starList(); this.colon();
    const body = this.block("'for' statement", ln);
    let orelse = [];
    if (this.kw('else')) { const e = this.nx(); this.colon(); orelse = this.block("'else' statement", e.ln); }
    return { k: 'For', target, iter, body, orelse, ln };
  }

  targetList() {
    const st = this.c, elts = [];
    let trail = false;
    for (;;) {
      if (this.op('*')) { const s = this.nx(); elts.push({ k: 'Starred', v: this.bitOr(), ln: s.ln, col: s.col }); }
      else elts.push(this.bitOr());
      if (this.op(',')) { this.p++; trail = true; if (this.kw('in') || this.op('=')) break; continue; }
      trail = false; break;
    }
    const t = elts.length === 1 && !trail ? elts[0] : { k: 'Tuple', elts, ln: st.ln, col: st.col };
    this.checkTarget(t, false);
    return t;
  }

  tryStmt() {
    const c = this.nx(), ln = c.ln;
    this.colon();
    const body = this.block("'try' statement", ln);
    const handlers = [];
    while (this.kw('except')) {
      const e = this.nx(); let type = null, name = null;
      if (this.op('*')) this.fail('except* 暂不支持');
      if (!this.op(':')) {
        type = this.test();
        if (this.op(',')) { const elts = [type]; while (this.eat(',')) elts.push(this.test()); type = { k: 'Tuple', elts, ln: type.ln, col: type.col }; if (!this.op(':') && !this.kw('as')) this.fail('multiple exception types must be parenthesized'); }
        if (this.eatKw('as')) name = this.name();
      }
      this.colon();
      handlers.push({ type, name, body: this.block("'except' statement", e.ln), ln: e.ln });
    }
    let orelse = [], fin = null;
    if (this.kw('else')) { if (!handlers.length) this.fail("expected 'except' or 'finally' block"); const e = this.nx(); this.colon(); orelse = this.block("'else' statement", e.ln); }
    if (this.kw('finally')) { const e = this.nx(); this.colon(); fin = this.block("'finally' statement", e.ln); }
    if (!handlers.length && !fin) this.fail("expected 'except' or 'finally' block");
    return { k: 'Try', body, handlers, orelse, fin, ln };
  }

  withStmt() {
    const c = this.nx(), ln = c.ln, items = [];
    const par = this.op('(') && this.looksParenWith();
    if (par) this.p++;
    do {
      if (par && this.op(')')) break;
      const ctx = this.test(); let v = null;
      if (this.eatKw('as')) { v = this.targetList1(); }
      items.push({ ctx, v });
    } while (this.eat(','));
    if (par) this.expect(')');
    this.colon();
    return { k: 'With', items, body: this.block("'with' statement", ln), ln };
  }
  looksParenWith() {
    let d = 0;
    for (let k = this.p; k < this.t.length; k++) {
      const t = this.t[k];
      if (t.t === 'op' && (t.v === '(' || t.v === '[' || t.v === '{')) d++;
      else if (t.t === 'op' && (t.v === ')' || t.v === ']' || t.v === '}')) { d--; if (d === 0) { const nt = this.t[k + 1]; return nt && nt.t === 'op' && nt.v === ':'; } }
      else if (t.t === 'nl' || t.t === 'eof') return false;
    }
    return false;
  }
  targetList1() { const t = this.bitOr(); this.checkTarget(t, false); return t; }

  decorated() {
    const decos = [];
    while (this.op('@')) {
      const a = this.nx();
      if (this.c.t === 'nl') this.fail('invalid syntax', this.c);
      decos.push(this.namedTest());
      if (this.c.t !== 'nl') this.fail('invalid syntax');
      this.p++;
    }
    if (this.kw('def')) return this.funcDef(decos);
    if (this.kw('class')) return this.classDef(decos);
    if (this.kw('async')) this.fail('async 语法暂不支持');
    this.fail('invalid syntax');
  }

  funcDef(decos) {
    const c = this.nx(), ln = c.ln;
    const name = this.name();
    if (!this.op('(')) this.fail("expected '('");
    this.p++;
    const args = this.params(')', true);
    this.expect(')', 'invalid syntax');
    if (this.eat('->')) this.test();
    this.colon();
    const body = this.block('function definition', ln);
    return { k: 'FunctionDef', name, args, body, decos, ln, col: c.col };
  }

  params(close, ann) {
    const a = { args: [], va: null, ko: [], kw: null, posonly: 0 };
    let seenDef = false, star = false;
    while (!this.op(close)) {
      if (this.op('/')) { this.p++; a.posonly = a.args.length; if (!this.eat(',')) break; continue; }
      if (this.op('**')) {
        this.p++; a.kw = this.name(); if (ann && this.eat(':')) this.test();
        this.eat(','); break;
      }
      if (this.op('*')) {
        this.p++; star = true;
        if (this.c.t === 'name') { a.va = this.name(); if (ann && this.eat(':')) this.test(); }
        if (!this.eat(',')) break;
        continue;
      }
      const tok = this.c, nm = this.name();
      if (ann && this.eat(':')) this.test();
      let d = null;
      if (this.eat('=')) d = this.test();
      if (star) a.ko.push({ name: nm, d });
      else {
        if (d) seenDef = true;
        else if (seenDef) this.fail('non-default argument follows default argument', tok);
        a.args.push({ name: nm, d });
      }
      if (!this.eat(',')) break;
    }
    const all = [...a.args.map(x => x.name), a.va, ...a.ko.map(x => x.name), a.kw].filter(Boolean);
    const dup = all.find((x, k) => all.indexOf(x) !== k);
    if (dup) this.fail(`duplicate argument '${dup}' in function definition`);
    return a;
  }

  classDef(decos) {
    const c = this.nx(), ln = c.ln;
    const name = this.name();
    let bases = [], kws = [];
    if (this.eat('(')) {
      const r = this.callArgs();
      bases = r.args; kws = r.kws;
    }
    this.colon();
    const body = this.block('class definition', ln);
    return { k: 'ClassDef', name, bases, kws, body, decos, ln, col: c.col };
  }

  // ---------- 表达式 ----------
  starList() {
    const st = this.c;
    const first = this.starOrNamed();
    if (!this.op(',')) return first;
    const elts = [first];
    while (this.eat(',')) {
      if (this.atEnd() || this.op('=') || this.op(')') || (this.c.t === 'op' && AUG.has(this.c.v)) || this.op(':')) break;
      elts.push(this.starOrNamed());
    }
    return { k: 'Tuple', elts, ln: st.ln, col: st.col };
  }
  starOrNamed() {
    if (this.op('*')) { const s = this.nx(); return { k: 'Starred', v: this.bitOr(), ln: s.ln, col: s.col }; }
    return this.namedTest();
  }
  exprList() {
    const st = this.c;
    const first = this.op('*') ? (this.p++, { k: 'Starred', v: this.bitOr(), ln: st.ln, col: st.col }) : this.bitOr();
    if (!this.op(',')) return first;
    const elts = [first];
    while (this.eat(',')) { if (this.atEnd()) break; elts.push(this.bitOr()); }
    return { k: 'Tuple', elts, ln: st.ln, col: st.col };
  }
  namedTest() {
    const c = this.c;
    if (c.t === 'name' && this.la(1).t === 'op' && this.la(1).v === ':=') {
      this.p += 2;
      return { k: 'NamedExpr', target: { k: 'Name', id: c.v, ln: c.ln, col: c.col }, v: this.test(), ln: c.ln, col: c.col };
    }
    const e = this.test();
    if (this.op(':=')) this.fail(`cannot use assignment expressions with ${TARGET_KIND[e.k] || (e.k === 'Attr' ? 'attribute' : e.k === 'Sub' ? 'subscript' : 'expression')}`, e);
    return e;
  }
  test() {
    if (this.kw('lambda')) return this.lambda();
    const st = this.c;
    const t = this.orTest();
    if (this.kw('if')) {
      this.p++;
      const cond = this.orTest();
      if (!this.eatKw('else')) this.fail("expected 'else' after 'if' expression", st);
      const e = this.test();
      return { k: 'IfExp', test: cond, body: t, orelse: e, ln: st.ln, col: st.col };
    }
    return t;
  }
  testNoCond() { return this.kw('lambda') ? this.lambda(true) : this.orTest(); }
  lambda(nocond) {
    const c = this.nx();
    const args = this.params(':', false);
    if (!this.eat(':')) this.fail("expected ':'");
    const body = nocond ? this.testNoCond() : this.test();
    return { k: 'Lambda', args, body, ln: c.ln, col: c.col };
  }
  orTest() {
    const st = this.c; let l = this.andTest();
    if (!this.kw('or')) return l;
    const vals = [l];
    while (this.eatKw('or')) vals.push(this.andTest());
    return { k: 'BoolOp', op: 'or', vals, ln: st.ln, col: st.col };
  }
  andTest() {
    const st = this.c; let l = this.notTest();
    if (!this.kw('and')) return l;
    const vals = [l];
    while (this.eatKw('and')) vals.push(this.notTest());
    return { k: 'BoolOp', op: 'and', vals, ln: st.ln, col: st.col };
  }
  notTest() {
    if (this.kw('not')) { const c = this.nx(); if (this.atEnd()) this.fail('invalid syntax', this.c); return { k: 'UnaryOp', op: 'not', v: this.notTest(), ln: c.ln, col: c.col }; }
    return this.comparison();
  }
  comparison() {
    const st = this.c;
    const l = this.bitOr();
    const ops = [], rs = [];
    for (;;) {
      const c = this.c;
      let op = null;
      if (c.t === 'op' && COMP_OPS.has(c.v)) { op = c.v; this.p++; }
      else if (c.t === 'kw' && c.v === 'in') { op = 'in'; this.p++; }
      else if (c.t === 'kw' && c.v === 'not' && this.la(1).t === 'kw' && this.la(1).v === 'in') { op = 'not in'; this.p += 2; }
      else if (c.t === 'kw' && c.v === 'is') { this.p++; if (this.eatKw('not')) op = 'is not'; else op = 'is'; }
      else break;
      ops.push(op); rs.push(this.bitOr());
    }
    if (!ops.length) return l;
    return { k: 'Compare', l, ops, rs, ln: st.ln, col: st.col };
  }
  binLevel(next, ops) {
    const st = this.c;
    let l = next();
    while (this.c.t === 'op' && ops.includes(this.c.v)) {
      const op = this.nx().v;
      if (this.atEnd()) this.fail('invalid syntax', this.c);
      l = { k: 'BinOp', op, l, r: next(), ln: st.ln, col: st.col };
    }
    return l;
  }
  bitOr() { return this.binLevel(() => this.bitXor(), ['|']); }
  bitXor() { return this.binLevel(() => this.bitAnd(), ['^']); }
  bitAnd() { return this.binLevel(() => this.shift(), ['&']); }
  shift() { return this.binLevel(() => this.arith(), ['<<', '>>']); }
  arith() { return this.binLevel(() => this.term(), ['+', '-']); }
  term() { return this.binLevel(() => this.factor(), ['*', '/', '//', '%', '@']); }
  factor() {
    const c = this.c;
    if (c.t === 'op' && (c.v === '-' || c.v === '+' || c.v === '~')) {
      this.p++;
      const v = this.factor();
      if (c.v === '-' && v.k === 'Const' && typeof v.v === 'number' && !v.f && !v.neg) return { k: 'Const', v: -v.v, f: v.f, ln: c.ln, col: c.col, neg: true };
      if (c.v === '-' && v.k === 'Const' && typeof v.v === 'bigint') { const r = -v.v; return { k: 'Const', v: r >= -9007199254740991n ? Number(r) : r, ln: c.ln, col: c.col, neg: true }; }
      return { k: 'UnaryOp', op: c.v, v, ln: c.ln, col: c.col };
    }
    return this.power();
  }
  power() {
    const st = this.c;
    if (this.kw('await')) this.fail('await 暂不支持');
    const b = this.primary();
    if (this.op('**')) { this.p++; return { k: 'BinOp', op: '**', l: b, r: this.factor(), ln: st.ln, col: st.col }; }
    return b;
  }
  primary() {
    let e = this.atom();
    for (;;) {
      const c = this.c;
      if (c.t !== 'op') break;
      if (c.v === '(') { this.p++; const r = this.callArgs(); e = { k: 'Call', f: e, args: r.args, kws: r.kws, ln: e.ln, col: e.col }; continue; }
      if (c.v === '[') { this.p++; const idx = this.subscripts(); this.expect(']'); e = { k: 'Sub', v: e, idx, ln: e.ln, col: e.col }; continue; }
      if (c.v === '.') { this.p++; const nm = this.c; if (nm.t !== 'name') this.fail('invalid syntax', nm); this.p++; e = { k: 'Attr', v: e, name: nm.v, ln: e.ln, col: e.col }; continue; }
      break;
    }
    return e;
  }
  callArgs() {
    const args = [], kws = [];
    let sawKw = false, genOnly = null;
    while (!this.op(')')) {
      const c = this.c;
      if (this.op('*')) { this.p++; args.push({ k: 'Starred', v: this.test(), ln: c.ln, col: c.col }); }
      else if (this.op('**')) { this.p++; kws.push({ name: null, v: this.test() }); sawKw = true; }
      else if (c.t === 'name' && this.la(1).t === 'op' && this.la(1).v === '=') {
        this.p += 2; kws.push({ name: c.v, v: this.test(), ln: c.ln }); sawKw = true;
      } else {
        let e = this.namedTest();
        if (this.kw('for')) { e = this.comp('GenExp', e, null, c); genOnly = e; }
        else if (this.op('=')) this.fail('expression cannot contain assignment, perhaps you meant "=="?', c);
        if (sawKw) this.fail(kws[kws.length - 1].name === null ? 'positional argument follows keyword argument unpacking' : 'positional argument follows keyword argument', c);
        args.push(e);
      }
      if (this.eat(',')) continue;
      if (!this.op(')')) {
        if (this.startsExpr()) this.fail('invalid syntax. Perhaps you forgot a comma?', this.t[this.p - 1]);
        this.fail('invalid syntax');
      }
    }
    this.p++;
    if (genOnly && (args.length + kws.length > 1)) this.fail('Generator expression must be parenthesized', genOnly);
    return { args, kws };
  }
  startsExpr() {
    const c = this.c;
    if (c.t === 'name' || c.t === 'num' || c.t === 'str' || c.t === 'fstr') return true;
    if (c.t === 'kw' && ['None', 'True', 'False', 'lambda', 'not'].includes(c.v)) return true;
    if (c.t === 'op' && ['(', '[', '{', '-', '+', '~'].includes(c.v)) return true;
    return false;
  }
  subscripts() {
    const st = this.c;
    const first = this.subscript();
    if (!this.op(',')) return first;
    const elts = [first];
    while (this.eat(',')) { if (this.op(']')) break; elts.push(this.subscript()); }
    return { k: 'Tuple', elts, ln: st.ln, col: st.col };
  }
  subscript() {
    const st = this.c;
    let lo = null;
    if (!this.op(':')) {
      lo = this.op('*') ? (this.p++, { k: 'Starred', v: this.bitOr(), ln: st.ln, col: st.col }) : this.namedTest();
      if (!this.op(':')) return lo;
    }
    this.p++;
    let hi = null, step = null;
    if (!this.op(']') && !this.op(',') && !this.op(':')) hi = this.test();
    if (this.eat(':')) { if (!this.op(']') && !this.op(',')) step = this.test(); }
    return { k: 'Slice', lo, hi, step, ln: st.ln, col: st.col };
  }
  comp(kind, elt, val, st) {
    const gens = [];
    while (this.kw('for')) {
      this.p++;
      const target = this.targetList();
      if (!this.eatKw('in')) this.fail('invalid syntax');
      const iter = this.orTest();
      const ifs = [];
      while (this.kw('if')) { this.p++; ifs.push(this.testNoCond()); }
      gens.push({ target, iter, ifs });
    }
    if (this.kw('async')) this.fail('async 推导式暂不支持');
    return kind === 'DictComp' ? { k: kind, key: elt, val, gens, ln: st.ln, col: st.col } : { k: kind, elt, gens, ln: st.ln, col: st.col };
  }
  yieldExpr() {
    const c = this.nx();
    if (this.eatKw('from')) return { k: 'YieldFrom', v: this.test(), ln: c.ln, col: c.col };
    if (this.atEnd() || this.op(')') || this.op(']') || this.op('}') || this.op('=')) return { k: 'Yield', v: null, ln: c.ln, col: c.col };
    return { k: 'Yield', v: this.starList(), ln: c.ln, col: c.col };
  }
  atom() {
    const c = this.c;
    switch (c.t) {
      case 'name': this.p++; return { k: 'Name', id: c.v, ln: c.ln, col: c.col };
      case 'num': this.p++; return { k: 'Const', v: c.v, f: c.f, ln: c.ln, col: c.col };
      case 'str': case 'fstr': return this.strings();
      case 'kw':
        if (c.v === 'None') { this.p++; return { k: 'Const', v: null, ln: c.ln, col: c.col }; }
        if (c.v === 'True') { this.p++; return { k: 'Const', v: true, ln: c.ln, col: c.col }; }
        if (c.v === 'False') { this.p++; return { k: 'Const', v: false, ln: c.ln, col: c.col }; }
        if (c.v === 'yield') this.fail("'yield' 只能单独放在括号里或赋值右边", c);
        this.fail('invalid syntax', c);
        break;
      case 'op': {
        if (c.v === '...') { this.p++; return { k: 'Const', v: undefined, ell: true, ln: c.ln, col: c.col }; }
        if (c.v === '(') {
          this.p++;
          if (this.eat(')')) return { k: 'Tuple', elts: [], ln: c.ln, col: c.col, paren: true };
          if (this.kw('yield')) { const y = this.yieldExpr(); this.expect(')'); return y; }
          const first = this.starOrNamed();
          if (this.kw('for')) { const g = this.comp('GenExp', first, null, c); this.expect(')'); return g; }
          if (this.eat(')')) { if (first.k === 'Starred') this.fail('cannot use starred expression here', first); first.paren = true; return first; }
          if (!this.op(',')) { if (this.startsExpr()) this.fail('invalid syntax. Perhaps you forgot a comma?', c); this.fail("'(' was never closed", c); }
          const elts = [first];
          while (this.eat(',')) {
            if (this.op(')')) break;
            elts.push(this.starOrNamed());
            if (!this.op(',') && !this.op(')')) { if (this.startsExpr()) this.fail('invalid syntax. Perhaps you forgot a comma?', c); this.fail('invalid syntax'); }
          }
          this.expect(')');
          return { k: 'Tuple', elts, ln: c.ln, col: c.col, paren: true };
        }
        if (c.v === '[') {
          this.p++;
          if (this.eat(']')) return { k: 'List', elts: [], ln: c.ln, col: c.col };
          const first = this.starOrNamed();
          if (this.kw('for')) { const g = this.comp('ListComp', first, null, c); this.expect(']'); return g; }
          const elts = [first];
          for (;;) {
            if (this.eat(']')) break;
            if (!this.eat(',')) { if (this.startsExpr()) this.fail('invalid syntax. Perhaps you forgot a comma?', c); this.fail('invalid syntax'); }
            if (this.eat(']')) break;
            elts.push(this.starOrNamed());
          }
          return { k: 'List', elts, ln: c.ln, col: c.col };
        }
        if (c.v === '{') {
          this.p++;
          if (this.eat('}')) return { k: 'Dict', keys: [], vals: [], ln: c.ln, col: c.col };
          if (this.op('**')) {
            this.p++; const keys = [null], vals = [this.bitOr()];
            return this.dictRest(keys, vals, c);
          }
          const first = this.starOrNamed();
          if (this.eat(':')) {
            const v = this.test();
            if (this.kw('for')) { const g = this.comp('DictComp', first, v, c); this.expect('}'); return g; }
            return this.dictRest([first], [v], c);
          }
          if (this.kw('for')) { const g = this.comp('SetComp', first, null, c); this.expect('}'); return g; }
          const elts = [first];
          for (;;) {
            if (this.eat('}')) break;
            if (!this.eat(',')) { if (this.startsExpr()) this.fail('invalid syntax. Perhaps you forgot a comma?', c); this.fail('invalid syntax'); }
            if (this.eat('}')) break;
            elts.push(this.starOrNamed());
          }
          return { k: 'Set', elts, ln: c.ln, col: c.col };
        }
        this.fail('invalid syntax', c);
      }
    }
    if (c.t === 'nl' || c.t === 'eof') this.fail('invalid syntax', c);
    if (c.t === 'in') this.fail('unexpected indent', c, 'IndentationError');
    this.fail('invalid syntax', c);
  }
  dictRest(keys, vals, c) {
    for (;;) {
      if (this.eat('}')) break;
      if (!this.eat(',')) { if (this.startsExpr()) this.fail('invalid syntax. Perhaps you forgot a comma?', c); this.fail('invalid syntax'); }
      if (this.eat('}')) break;
      if (this.eat('**')) { keys.push(null); vals.push(this.bitOr()); continue; }
      keys.push(this.test());
      if (!this.eat(':')) this.fail("':' expected after dictionary key");
      vals.push(this.test());
    }
    return { k: 'Dict', keys, vals, ln: c.ln, col: c.col };
  }
  strings() {
    const st = this.c;
    let parts = [], isF = false, isB = null;
    while (this.c.t === 'str' || this.c.t === 'fstr') {
      const t = this.nx();
      const b = !!t.b;
      if (isB === null) isB = b; else if (isB !== b) this.fail('cannot mix bytes and nonbytes literals', t);
      if (t.t === 'fstr') {
        isF = true;
        for (const p of t.v) {
          if (typeof p === 'string') { if (typeof parts[parts.length - 1] === 'string') parts[parts.length - 1] += p; else parts.push(p); }
          else parts.push(this.fieldNode(p));
        }
      } else {
        if (typeof parts[parts.length - 1] === 'string') parts[parts.length - 1] += t.v; else parts.push(t.v);
      }
    }
    if (isB) this.fail('bytes（b"..."）暂不支持', st);
    if (!isF) return { k: 'Const', v: parts.join(''), ln: st.ln, col: st.col };
    return { k: 'FStr', parts, ln: st.ln, col: st.col };
  }
  fieldNode(f) {
    let toks;
    try { toks = pyLex('(' + f.expr + '\n)'); }
    catch (e) { if (e instanceof PySyntaxErr) throw new PySyntaxErr('f-string: ' + e.msg, f.ln, f.col); throw e; }
    for (const t of toks) { if (t.ln === 1) t.col += f.col - 1; t.ln += f.ln - 1; }
    const sub = new PyParser(toks);
    sub.p = 1;
    const e = sub.starList();
    if (!sub.op(')')) sub.fail('f-string: invalid syntax');
    const spec = f.spec ? f.spec.map(p => typeof p === 'string' ? p : this.fieldNode(p)) : null;
    return { expr: e, conv: f.conv, spec, debug: f.debug };
  }
}

function pyParse(src) {
  const toks = pyLex(src);
  return new PyParser(toks).file();
}

;
/* ===== minipy · 作用域分析 + 编译成 JS ===== */
class PyScope {
  constructor(kind, node, parent, name) {
    this.kind = kind; this.node = node; this.parent = parent; this.name = name;
    this.assigned = new Set(); this.globals = new Set(); this.nonlocals = new Set(); this.params = new Set(); this.deleted = new Set();
    this.isGen = false; this.usesSuper = false;
    node.$s = this;
  }
  get fnScope() { let s = this; while (s.kind === 'comp') s = s.parent; return s; }
}

const BINOPS = { '+': 'add', '-': 'sub', '*': 'mul', '/': 'div', '//': 'fdiv', '%': 'mod', '**': 'pow', '<<': 'lsh', '>>': 'rsh', '&': 'band', '|': 'bor', '^': 'bxor', '@': 'matmul' };
const CMPOPS = { '<': 'lt', '>': 'gt', '<=': 'le', '>=': 'ge', '==': 'eq', '!=': 'ne' };
const JSID = /^[A-Za-z_][A-Za-z0-9_]*$/;
const q = s => JSON.stringify(s);
const prop = n => JSID.test(n) ? '.' + n : '[' + q(n) + ']';
const jsn = n => n + '$';

/* ---------- 第一遍：作用域 ---------- */
function pyScopes(body) {
  const mod = { k: 'Module' };
  const top = new PyScope('module', mod, null, '<module>');
  const S = { sc: top };
  const bind = (sc, name) => sc.assigned.add(name);
  const bindTarget = (sc, t) => {
    switch (t.k) {
      case 'Name': bind(sc, t.id); break;
      case 'Tuple': case 'List': t.elts.forEach(x => bindTarget(sc, x)); break;
      case 'Starred': bindTarget(sc, t.v); break;
      case 'Attr': expr(t.v); break;
      case 'Sub': expr(t.v); expr(t.idx); break;
    }
  };
  const fnArgsDefaults = a => { a.args.forEach(x => x.d && expr(x.d)); a.ko.forEach(x => x.d && expr(x.d)); };
  const newFn = (node, a, name) => {
    const sc = new PyScope('func', node, S.sc, name);
    for (const x of a.args) { sc.params.add(x.name); sc.assigned.add(x.name); }
    if (a.va) { sc.params.add(a.va); sc.assigned.add(a.va); }
    for (const x of a.ko) { sc.params.add(x.name); sc.assigned.add(x.name); }
    if (a.kw) { sc.params.add(a.kw); sc.assigned.add(a.kw); }
    return sc;
  };
  const inScope = (sc, f) => { const old = S.sc; S.sc = sc; try { f(); } finally { S.sc = old; } };
  function expr(e) {
    if (!e) return;
    switch (e.k) {
      case 'Name': if (e.id === 'super') { const f = S.sc.fnScope; if (f.kind === 'func') f.usesSuper = true; } return;
      case 'Const': return;
      case 'FStr': for (const p of e.parts) if (typeof p !== 'string') field(p); return;
      case 'BinOp': expr(e.l); expr(e.r); return;
      case 'UnaryOp': expr(e.v); return;
      case 'BoolOp': e.vals.forEach(expr); return;
      case 'Compare': expr(e.l); e.rs.forEach(expr); return;
      case 'Call': expr(e.f); e.args.forEach(expr); e.kws.forEach(k => expr(k.v)); return;
      case 'Attr': expr(e.v); return;
      case 'Sub': expr(e.v); expr(e.idx); return;
      case 'Slice': expr(e.lo); expr(e.hi); expr(e.step); return;
      case 'Tuple': case 'List': case 'Set': e.elts.forEach(expr); return;
      case 'Dict': e.keys.forEach(k => k && expr(k)); e.vals.forEach(expr); return;
      case 'Starred': expr(e.v); return;
      case 'IfExp': expr(e.test); expr(e.body); expr(e.orelse); return;
      case 'Lambda': { fnArgsDefaults(e.args); const sc = newFn(e, e.args, '<lambda>'); inScope(sc, () => expr(e.body)); return; }
      case 'NamedExpr': {
        let sc = S.sc; while (sc.kind === 'comp') sc = sc.parent;
        if (sc.kind === 'class') throw new PySyntaxErr('assignment expression within a comprehension cannot be used in a class body', e.ln, e.col);
        bind(sc, e.target.id); expr(e.v); return;
      }
      case 'Yield': case 'YieldFrom': {
        const f = S.sc;
        if (f.kind === 'comp') throw new PySyntaxErr("'yield' inside list comprehension", e.ln, e.col);
        if (f.kind !== 'func') throw new PySyntaxErr("'yield' outside function", e.ln, e.col);
        f.isGen = true; if (e.v) expr(e.v); return;
      }
      case 'ListComp': case 'SetComp': case 'GenExp': case 'DictComp': {
        expr(e.gens[0].iter);
        const sc = new PyScope('comp', e, S.sc, e.k === 'GenExp' ? '<genexpr>' : e.k === 'ListComp' ? '<listcomp>' : e.k === 'SetComp' ? '<setcomp>' : '<dictcomp>');
        inScope(sc, () => {
          e.gens.forEach((g, i) => { if (i) expr(g.iter); bindTarget(sc, g.target); g.ifs.forEach(expr); });
          if (e.k === 'DictComp') { expr(e.key); expr(e.val); } else expr(e.elt);
        });
        return;
      }
    }
  }
  function field(p) { expr(p.expr); if (p.spec) p.spec.forEach(x => typeof x !== 'string' && field(x)); }
  function stmts(list) { list.forEach(stmt); }
  function stmt(s) {
    const sc = S.sc;
    switch (s.k) {
      case 'Expr': expr(s.v); break;
      case 'Assign': s.targets.forEach(t => bindTarget(sc, t)); expr(s.v); break;
      case 'AugAssign': bindTarget(sc, s.target); expr(s.v); break;
      case 'AnnAssign': if (s.v) { bindTarget(sc, s.target); expr(s.v); } else if (s.target.k === 'Name') bind(sc, s.target.id); break;
      case 'For': bindTarget(sc, s.target); expr(s.iter); stmts(s.body); stmts(s.orelse); break;
      case 'While': expr(s.test); stmts(s.body); stmts(s.orelse); break;
      case 'If': expr(s.test); stmts(s.body); stmts(s.orelse); break;
      case 'With': s.items.forEach(it => { expr(it.ctx); if (it.v) bindTarget(sc, it.v); }); stmts(s.body); break;
      case 'Try': stmts(s.body); s.handlers.forEach(h => { expr(h.type); if (h.name) bind(sc, h.name); stmts(h.body); }); stmts(s.orelse); if (s.fin) stmts(s.fin); break;
      case 'Return': if (s.v) expr(s.v); break;
      case 'Raise': expr(s.exc); expr(s.cause); break;
      case 'Assert': expr(s.test); expr(s.msg); break;
      case 'Del': s.targets.forEach(t => { if (t.k === 'Name') { bind(sc, t.id); sc.deleted.add(t.id); } else bindTarget(sc, t); }); break;
      case 'Global': s.names.forEach(n => { if (sc.kind !== 'module') { if (sc.params.has(n)) throw new PySyntaxErr(`name '${n}' is parameter and global`, s.ln, s.col); sc.globals.add(n); } }); break;
      case 'Nonlocal':
        if (sc.kind === 'module') throw new PySyntaxErr('nonlocal declaration not allowed at module level', s.ln, s.col);
        s.names.forEach(n => { if (sc.params.has(n)) throw new PySyntaxErr(`name '${n}' is parameter and nonlocal`, s.ln, s.col); sc.nonlocals.add(n); });
        break;
      case 'Import': s.names.forEach(x => bind(sc, x.as || x.name.split('.')[0])); break;
      case 'ImportFrom':
        if (s.names === '*') { if (sc.kind !== 'module') throw new PySyntaxErr('import * only allowed at module level', s.ln, 0); }
        else s.names.forEach(x => bind(sc, x.as || x.name));
        break;
      case 'FunctionDef': {
        s.decos.forEach(expr); fnArgsDefaults(s.args); bind(sc, s.name);
        const f = newFn(s, s.args, s.name);
        inScope(f, () => stmts(s.body));
        break;
      }
      case 'ClassDef': {
        s.decos.forEach(expr); s.bases.forEach(expr); s.kws.forEach(k => expr(k.v)); bind(sc, s.name);
        const c = new PyScope('class', s, sc, s.name);
        inScope(c, () => stmts(s.body));
        break;
      }
    }
  }
  stmts(body);
  return top;
}

/* ---------- 第二遍：生成 JS ---------- */
class PyCompiler {
  constructor(file, trace) { this.file = file; this.trace = !!trace; this.consts = []; this.cmap = new Map(); this.fc = null; }

  // 每个 JS 函数一个上下文
  pushFc(sc, kind, extra) {
    const fc = { sc, kind, temps: 0, loops: [], hvars: [], parent: this.fc, traced: false, ...(extra || {}) };
    this.fc = fc; return fc;
  }
  popFc() { const fc = this.fc; this.fc = fc.parent; return fc; }
  tmp() { return '$t' + (++this.fc.temps); }
  tempDecl(fc) { let s = ''; for (let i = 1; i <= fc.temps; i++) s += ', $t' + i; return s; }
  fail(msg, node) { throw new PySyntaxErr(msg, node ? node.ln : 0, node ? node.col || 0 : 0); }

  konst(key, js) { let k = this.cmap.get(key); if (!k) { k = '$k' + (this.consts.length + 1); this.consts.push(`${k} = ${js}`); this.cmap.set(key, k); } return k; }

  resolve(name) {
    const sc = this.fc.sc;
    if (sc.kind === 'module') return 'G';
    if (sc.globals.has(name)) return 'G';
    if (sc.kind === 'class') { if (sc.assigned.has(name)) return 'C'; return this.outer(sc.parent, name); }
    if (sc.nonlocals.has(name)) { const r = this.outer(sc.parent, name, true); if (r !== 'F') this.fail(`no binding for nonlocal '${name}' found`, sc.node); return 'F'; }
    if (sc.assigned.has(name)) return 'L';
    return this.outer(sc.parent, name);
  }
  outer(sc, name, nonlocal) {
    for (let s = sc; s; s = s.parent) {
      if (s.kind === 'class') continue;
      if (s.kind === 'module') return 'G';
      if (s.globals.has(name)) return 'G';
      if (s.nonlocals.has(name)) continue;
      if (s.assigned.has(name)) return 'F';
    }
    return 'G';
  }

  load(name, node) {
    const r = this.resolve(name);
    if (r === 'L' || r === 'F') {
      const v = jsn(name), sc = this.fc.sc;
      if (r === 'L' && sc.params.has(name) && !sc.deleted.has(name)) return v;
      return `(${v} !== undefined ? ${v} : $R.unb(${q(name)}, ${r === 'F' ? 1 : 0}))`;
    }
    if (r === 'G') return `(($g = $G${prop(name)}) !== undefined ? $g : $R.nerr(${q(name)}))`;
    return `(($g = $C${prop(name)}) !== undefined ? $g : ($g = $G${prop(name)}) !== undefined ? $g : $R.nerr(${q(name)}))`;
  }
  storeName(name, v) {
    const r = this.resolve(name);
    if (r === 'L' || r === 'F') return `${jsn(name)} = ${v}`;
    if (r === 'G') return `$G${prop(name)} = ${v}`;
    return `$C${prop(name)} = ${v}`;
  }
  delName(name) {
    const r = this.resolve(name);
    if (r === 'L' || r === 'F') return `if (${jsn(name)} === undefined) $R.unb(${q(name)}, 0); ${jsn(name)} = undefined;`;
    return `$R.delg(${r === 'G' ? '$G' : '$C'}, ${q(name)});`;
  }

  /* ---------- 模块 ---------- */
  module(body, top) {
    const fc = this.pushFc(top, 'module');
    const tr = this.trace;
    fc.traced = tr;
    const code = this.block(body);
    this.popFc();
    const head = `"use strict";\nconst $mi = {n: '<module>', q: '<module>', f: ${q(this.file)}, ln: 1};\nlet $l = 1, $g${this.tempDecl(fc)};\n` + (this.consts.length ? 'const ' + this.consts.join(', ') + ';\n' : '');
    if (tr) return head + `const $F = $R.T.mod($G);\ntry {\n${code}\n$R.T.ret($F, null);\n} catch ($e) { $R.T.exc($F); throw $R.tb($e, $l, $mi); }`;
    return head + `try {\n${code}\n} catch ($e) { throw $R.tb($e, $l, $mi); }`;
  }

  block(list) { let s = ''; for (const st of list) s += this.stmt(st) + '\n'; return s; }

  lineHook(ln) { return this.fc.traced ? `$R.T.line($F, ${ln}); ` : ''; }
  tick() { return 'if (++$R.k > 8191) $R.tick(); '; }

  stmt(s) {
    let pre = `$l = ${s.ln}; `;
    if (s.k !== 'For' && s.k !== 'While') pre += this.lineHook(s.ln);
    switch (s.k) {
      case 'Pass': return pre;
      case 'Expr': {
        if (s.v.k === 'Const' && typeof s.v.v === 'string') return '';
        return pre + this.ex(s.v) + ';';
      }
      case 'Assign': return pre + this.assignStmt(s);
      case 'AugAssign': return pre + this.augAssign(s);
      case 'AnnAssign': return s.v ? pre + this.assign(s.target, this.ex(s.v)) : pre;
      case 'Return': {
        if (this.fc.sc.fnScope.kind !== 'func' || this.fc.kind === 'class') this.fail("'return' outside function", s);
        const v = s.v ? this.ex(s.v) : 'null';
        if (this.fc.isGen) return pre + `return ${v};`;
        if (this.fc.traced) return pre + `return $R.T.ret($F, ${v});`;
        return pre + `return ${v};`;
      }
      case 'If': return pre + this.ifStmt(s);
      case 'While': return pre + this.whileStmt(s);
      case 'For': return pre + this.forStmt(s);
      case 'Break': case 'Continue': {
        const lp = this.fc.loops[this.fc.loops.length - 1];
        if (!lp) this.fail(s.k === 'Break' ? "'break' outside loop" : "'continue' not properly in loop", s);
        if (s.k === 'Continue') return pre + 'continue;';
        return pre + (lp.flag ? `{ ${lp.flag} = true; break; }` : 'break;');
      }
      case 'Raise': {
        if (!s.exc) {
          const h = this.fc.hvars[this.fc.hvars.length - 1];
          return pre + (h ? `throw ${h};` : 'throw $R.noexc();');
        }
        return pre + `throw $R.rz(${this.ex(s.exc)}${s.cause ? ', ' + this.ex(s.cause) : ''});`;
      }
      case 'Assert': return pre + `if (!${this.cond(s.test)}) throw $R.aerr(${s.msg ? this.ex(s.msg) : ''});`;
      case 'Del': return pre + s.targets.map(t => this.delTarget(t)).join(' ');
      case 'Global': case 'Nonlocal': return '';
      case 'Import': {
        let out = pre;
        for (const x of s.names) {
          const top = x.name.split('.')[0];
          out += this.storeName(x.as || top, x.as ? `$R.imp(${q(x.name)})` : `$R.imp(${q(x.name)}, 1)`) + '; ';
        }
        return out;
      }
      case 'ImportFrom': {
        if (s.lvl) this.fail('相对导入（from . import）不支持', s);
        if (s.names === '*') return pre + `$R.impall($G, ${q(s.mod)});`;
        const t = this.tmp();
        let out = pre + `${t} = $R.imp(${q(s.mod)}); `;
        for (const x of s.names) out += this.storeName(x.as || x.name, `$R.impf(${t}, ${q(x.name)}, ${q(s.mod)})`) + '; ';
        return out;
      }
      case 'FunctionDef': {
        let f = this.func(s, s.name, s.args, s.body, false);
        for (let i = s.decos.length - 1; i >= 0; i--) f = `$R.cf(${this.ex(s.decos[i])})(${f})`;
        return pre + this.storeName(s.name, f) + ';';
      }
      case 'ClassDef': {
        let c = this.classDef(s);
        for (let i = s.decos.length - 1; i >= 0; i--) c = `$R.cf(${this.ex(s.decos[i])})(${c})`;
        return pre + this.storeName(s.name, c) + ';';
      }
      case 'Try': return pre + this.tryStmt(s);
      case 'With': return pre + this.withStmt(s);
    }
    this.fail('不支持的语句: ' + s.k, s);
  }

  ifStmt(s) {
    let out = `if (${this.cond(s.test)}) {\n${this.block(s.body)}}`;
    if (s.orelse.length) {
      if (s.orelse.length === 1 && s.orelse[0].k === 'If') {
        const e = s.orelse[0];
        out += ` else { $l = ${e.ln}; ${this.lineHook(e.ln)}${this.ifStmt(e)} }`;
      } else out += ` else {\n${this.block(s.orelse)}}`;
    }
    return out;
  }

  loopStart(s) { const lp = { flag: s.orelse.length ? this.tmp() : null }; this.fc.loops.push(lp); return lp; }

  whileStmt(s) {
    const lp = this.loopStart(s);
    const body = this.block(s.body);
    this.fc.loops.pop();
    let out = lp.flag ? `${lp.flag} = false; ` : '';
    out += `for (;;) { ${this.tick()}${this.lineHook(s.ln)}if (!${this.cond(s.test)}) break;\n${body}}`;
    if (lp.flag) out += ` if (!${lp.flag}) {\n${this.block(s.orelse)}}`;
    return out;
  }

  forStmt(s) {
    const it = this.tmp(), v = this.tmp();
    const iter = this.ex(s.iter);
    const lp = this.loopStart(s);
    const body = this.block(s.body);
    this.fc.loops.pop();
    let out = (lp.flag ? `${lp.flag} = false; ` : '') + `${it} = $R.iter(${iter}); `;
    out += `for (;;) { ${this.tick()}${this.lineHook(s.ln)}if ((${v} = ${it}.nx()) === $R.S) break; ${this.assign(s.target, v)}\n${body}}`;
    if (lp.flag) out += ` if (!${lp.flag}) {\n${this.block(s.orelse)}}`;
    return out;
  }

  tryStmt(s) {
    let out = '';
    const ok = s.orelse.length ? this.tmp() : null;
    let inner = s.handlers.length ? `try {\n${this.block(s.body)}${ok ? ok + ' = true;' : ''}}` : `{\n${this.block(s.body)}}`;
    if (s.handlers.length) {
      const e = this.tmp();
      let h = '';
      s.handlers.forEach((hd, i) => {
        this.fc.hvars.push(e);
        let body = `$l = ${hd.ln}; ${this.lineHook(hd.ln)}` + (hd.name ? this.storeName(hd.name, e) + '; ' : '');
        body += hd.name ? `try {\n${this.block(hd.body)}} finally { ${this.delQuiet(hd.name)} }` : this.block(hd.body);
        this.fc.hvars.pop();
        const test = hd.type ? `$R.em(${e}, ${this.ex(hd.type)})` : 'true';
        h += (i ? ' else ' : '') + `if (${test}) {\n${body}}`;
      });
      if (!s.handlers.some(hd => !hd.type)) h += ` else throw ${e};`;
      inner += ` catch (${e}$) { ${e} = $R.pe(${e}$); ${h} }`;
    }
    if (ok) out += `${ok} = false; `;
    if (s.fin) {
      out += `try { ${inner}${ok ? ` if (${ok}) {\n${this.block(s.orelse)}}` : ''} } finally {\n${this.block(s.fin)}}`;
    } else {
      out += inner + (ok ? ` if (${ok}) {\n${this.block(s.orelse)}}` : '');
    }
    return out;
  }
  delQuiet(name) {
    const r = this.resolve(name);
    if (r === 'L' || r === 'F') return `${jsn(name)} = undefined;`;
    return `delete ${r === 'G' ? '$G' : '$C'}${prop(name)};`;
  }

  withStmt(s) {
    let out = '';
    const parts = s.items.map(it => {
      const m = this.tmp(), ex = this.tmp();
      return { m, ex, it };
    });
    let body = this.block(s.body);
    for (let i = parts.length - 1; i >= 0; i--) {
      const { m, ex, it } = parts[i];
      const e = this.tmp();
      const enter = `${m} = ${this.ex(it.ctx)}; ${ex} = $R.ga(${m}, '__exit__'); ` + (it.v ? this.assign(it.v, `$R.callm(${m}, '__enter__')`) : `$R.callm(${m}, '__enter__');`);
      body = `${enter} try {\n${body}} catch (${e}$) { const ${e} = $R.pe(${e}$), ${e}x = ${ex}; ${ex} = null; if (!$R.tr($R.cf(${e}x)($R.type(${e}), ${e}, null))) throw ${e}; } finally { if (${ex}) $R.cf(${ex})(null, null, null); }`;
    }
    return out + body;
  }

  delTarget(t) {
    switch (t.k) {
      case 'Name': return this.delName(t.id);
      case 'Attr': return `$R.da(${this.ex(t.v)}, ${q(t.name)});`;
      case 'Sub': {
        if (t.idx.k === 'Slice') return `$R.ds(${this.ex(t.v)}, ${this.sl(t.idx)});`;
        return `$R.di(${this.ex(t.v)}, ${this.ex(t.idx)});`;
      }
      case 'Tuple': case 'List': return t.elts.map(x => this.delTarget(x)).join(' ');
    }
    this.fail('cannot delete', t);
  }

  assignStmt(s) {
    const v = s.v;
    if (s.targets.length === 1) {
      const t = s.targets[0];
      if ((t.k === 'Tuple' || t.k === 'List') && (v.k === 'Tuple' || v.k === 'List') && t.elts.length === v.elts.length && !t.elts.some(x => x.k === 'Starred') && !v.elts.some(x => x.k === 'Starred')) {
        const ts = v.elts.map(() => this.tmp());
        let out = ts.map((tt, i) => `${tt} = ${this.ex(v.elts[i])};`).join(' ') + ' ';
        t.elts.forEach((x, i) => { out += this.assign(x, ts[i]) + ' '; });
        return out;
      }
      return this.assign(t, this.ex(v));
    }
    const tv = this.tmp();
    let out = `${tv} = ${this.ex(v)}; `;
    for (const t of s.targets) out += this.assign(t, tv) + ' ';
    return out;
  }

  // 把 JS 表达式 v 赋给目标 t（生成语句）
  assign(t, v) {
    switch (t.k) {
      case 'Name': return this.storeName(t.id, v) + ';';
      case 'Attr': return `$R.sa(${this.ex(t.v)}, ${q(t.name)}, ${v});`;
      case 'Sub':
        if (t.idx.k === 'Slice') return `$R.ss(${this.ex(t.v)}, ${this.sl(t.idx)}, ${v});`;
        return `$R.si(${this.ex(t.v)}, ${this.ex(t.idx)}, ${v});`;
      case 'Tuple': case 'List': {
        const tt = this.tmp(), n = t.elts.length;
        const si = t.elts.findIndex(x => x.k === 'Starred');
        let out = si < 0 ? `${tt} = $R.unpack(${v}, ${n}); ` : `${tt} = $R.unpackx(${v}, ${si}, ${n - si - 1}); `;
        t.elts.forEach((x, i) => { out += this.assign(x.k === 'Starred' ? x.v : x, `${tt}[${i}]`) + ' '; });
        return out;
      }
    }
    this.fail('cannot assign', t);
  }

  augAssign(s) {
    const t = s.target, op = s.op;
    const f = op === '+' ? '$R.iadd' : `$R.iop.bind(null, ${q(op)})`;
    const call = (a, b) => op === '+' ? `$R.iadd(${a}, ${b})` : `$R.iop(${q(op)}, ${a}, ${b})`;
    if (t.k === 'Name') return this.storeName(t.id, call(this.load(t.id, t), this.ex(s.v))) + ';';
    if (t.k === 'Attr') { const o = this.tmp(); return `${o} = ${this.ex(t.v)}; $R.sa(${o}, ${q(t.name)}, ${call(`$R.ga(${o}, ${q(t.name)})`, this.ex(s.v))});`; }
    if (t.k === 'Sub') {
      const o = this.tmp(), i = this.tmp();
      const idx = t.idx.k === 'Slice' ? `$R.slc(${this.sl(t.idx)})` : this.ex(t.idx);
      return `${o} = ${this.ex(t.v)}; ${i} = ${idx}; $R.si(${o}, ${i}, ${call(`$R.gi(${o}, ${i})`, this.ex(s.v))});`;
    }
    this.fail('illegal expression for augmented assignment', t);
  }

  /* ---------- 函数 ---------- */
  qualname(name) {
    const parts = [];
    for (let fc = this.fc; fc; fc = fc.parent) {
      if (fc.kind === 'module') break;
      if (fc.kind === 'class') parts.unshift(fc.sc.name);
      else if (fc.kind === 'func') parts.unshift(fc.sc.name, '<locals>');
    }
    return [...parts, name].join('.');
  }

  func(node, name, a, body, isLambda) {
    const sc = node.$s;
    const qn = this.qualname(name);
    const defs = a.args.filter(x => x.d).map(x => this.ex(x.d));
    const kd = a.ko.map(x => x.d ? this.ex(x.d) : 'undefined');
    const cls = this.fc.kind === 'class' ? this.fc : null;
    const fc = this.pushFc(sc, 'func', { isGen: sc.isGen, cls });
    fc.traced = this.trace && !sc.isGen;
    const params = [...a.args.map(x => x.name), ...(a.va ? [a.va] : []), ...a.ko.map(x => x.name), ...(a.kw ? [a.kw] : [])];
    fc.self = a.args.length ? a.args[0].name : null;
    let code;
    if (isLambda) {
      code = `$l = ${node.ln}; ` + (fc.traced ? `return $R.T.ret($F, ${this.ex(body)});` : `return ${this.ex(body)};`);
    } else code = this.block(body);
    this.popFc();
    const locals = [...sc.assigned].filter(n => !sc.params.has(n) && !sc.globals.has(n) && !sc.nonlocals.has(n));
    const P = params.map(jsn).join(', ');
    let bind;
    const simple = !a.va && !a.kw && !a.ko.length && !a.posonly;
    if (simple && params.length) bind = `if (arguments.length !== ${params.length} || ${jsn(params[params.length - 1])} instanceof $R.KW) [${P}] = $R.bind($f.$i, arguments);`;
    else if (simple) bind = 'if (arguments.length) $R.bind($f.$i, arguments);';
    else bind = `[${P}] = $R.bind($f.$i, arguments);`;
    const decl = `let $l = ${node.ln}, $g${this.tempDecl(fc)}${locals.length ? ', ' + locals.map(jsn).join(', ') : ''};`;
    const info = `{n: ${q(name)}, q: ${q(qn)}, a: ${q(a.args.map(x => x.name))}, d: [${defs.join(', ')}], va: ${a.va ? q(a.va) : 'null'}, ko: ${q(a.ko.map(x => x.name))}, kd: [${kd.join(', ')}], kw: ${a.kw ? q(a.kw) : 'null'}, po: ${a.posonly || 0}, ln: ${node.ln}, f: ${q(this.file)}${cls ? ', K: $K' : ''}}`;
    const snap = fc.traced ? `const $F = $R.T.call($f.$i, () => ({${[...params, ...locals].map(n => `${q(n)}: ${jsn(n)}`).join(', ')}}));\n` : '';
    if (sc.isGen) {
      return `$R.fng(${info}, function* $f(${P}) { ${bind} ${decl}\ntry {\n${code}\nreturn null; } catch ($e) { throw $R.tb($e, $l, $f.$i); } })`;
    }
    const tail = fc.traced ? 'return $R.T.ret($F, null);' : 'return null;';
    const onErr = fc.traced ? '$R.T.exc($F); ' : '';
    return `$R.fn(${info}, function $f(${P}) { ${bind} if (++$R.d > $R.dl) $R.recur(); ${decl}\n${snap}try {\n${code}\n${tail} } catch ($e) { ${onErr}throw $R.tb($e, $l, $f.$i); } finally { $R.d--; } })`;
  }

  classDef(s) {
    const sc = s.$s;
    const bases = s.bases.map(b => b.k === 'Starred' ? `...$R.sp(${this.ex(b.v)})` : this.ex(b)).join(', ');
    const kws = s.kws.map(k => `[${q(k.name)}, ${this.ex(k.v)}]`).join(', ');
    const qn = this.qualname(s.name);
    const fc = this.pushFc(sc, 'class');
    const code = this.block(s.body);
    this.popFc();
    return `$R.cls(${q(s.name)}, ${q(qn)}, [${bases}], [${kws}], ($C, $K) => { let $g${this.tempDecl(fc)};\n${code} })`;
  }

  /* ---------- 表达式 ---------- */
  isBool(e) {
    if (e.k === 'Compare') return true;
    if (e.k === 'UnaryOp' && e.op === 'not') return true;
    if (e.k === 'Const' && typeof e.v === 'boolean') return true;
    if (e.k === 'BoolOp') return e.vals.every(x => this.isBool(x));
    return false;
  }
  cond(e) {
    if (e.k === 'BoolOp' && e.vals.every(x => this.isBool(x))) return '(' + e.vals.map(x => this.cond(x)).join(e.op === 'and' ? ' && ' : ' || ') + ')';
    if (this.isBool(e)) return this.ex(e);
    if (e.k === 'BoolOp') {
      // 条件里不需要保留原值
      return '(' + e.vals.map(x => this.cond(x)).join(e.op === 'and' ? ' && ' : ' || ') + ')';
    }
    return `$R.tr(${this.ex(e)})`;
  }

  sl(x) { return [x.lo, x.hi, x.step].map(p => p ? this.ex(p) : 'undefined').join(', '); }

  args(list, kws) {
    const out = list.map(a => a.k === 'Starred' ? `...$R.sp(${this.ex(a.v)})` : this.ex(a));
    if (kws.length) {
      const named = kws.filter(k => k.name !== null), dbl = kws.filter(k => k.name === null);
      const seen = new Set();
      for (const k of named) { if (seen.has(k.name)) this.fail(`keyword argument repeated: ${k.name}`, k); seen.add(k.name); }
      out.push(`$R.kw([${named.map(k => `${q(k.name)}, ${this.ex(k.v)}`).join(', ')}]${dbl.length ? ', ' + dbl.map(k => this.ex(k.v)).join(', ') : ''})`);
    }
    return out.join(', ');
  }

  ex(e) {
    switch (e.k) {
      case 'Name': return this.load(e.id, e);
      case 'Const': {
        const v = e.v;
        if (e.ell) return '$R.ELL';
        if (v === null) return 'null';
        if (v === true) return 'true';
        if (v === false) return 'false';
        if (typeof v === 'string') return q(v);
        if (typeof v === 'bigint') return `${v}n`;
        if (e.f) return this.konst('f' + v, `$R.F(${Object.is(v, -0) ? '-0' : Number.isFinite(v) ? String(v) : v > 0 ? 'Infinity' : v < 0 ? '-Infinity' : 'NaN'})`);
        return v < 0 ? `(${v})` : String(v);
      }
      case 'FStr': {
        if (!e.parts.length) return '""';
        return '(' + e.parts.map(p => typeof p === 'string' ? q(p) : this.field(p)).join(' + ') + ')';
      }
      case 'BinOp': return `$R.${BINOPS[e.op]}(${this.ex(e.l)}, ${this.ex(e.r)})`;
      case 'UnaryOp':
        if (e.op === 'not') return `!${this.cond(e.v)}`;
        return `$R.${e.op === '-' ? 'neg' : e.op === '+' ? 'pos' : 'inv'}(${this.ex(e.v)})`;
      case 'BoolOp': {
        if (e.vals.every(x => this.isBool(x))) return this.cond(e);
        const t = this.tmp();
        let js = this.ex(e.vals[e.vals.length - 1]);
        for (let i = e.vals.length - 2; i >= 0; i--) {
          js = e.op === 'and' ? `($R.tr(${t} = ${this.ex(e.vals[i])}) ? ${js} : ${t})` : `($R.tr(${t} = ${this.ex(e.vals[i])}) ? ${t} : ${js})`;
        }
        return js;
      }
      case 'Compare': {
        const cmp = (op, a, b) => {
          if (op === 'is') return `(${a} === ${b})`;
          if (op === 'is not') return `(${a} !== ${b})`;
          if (op === 'in') return `$R.inn(${a}, ${b})`;
          if (op === 'not in') return `!$R.inn(${a}, ${b})`;
          return `$R.${CMPOPS[op]}(${a}, ${b})`;
        };
        if (e.ops.length === 1) return cmp(e.ops[0], this.ex(e.l), this.ex(e.rs[0]));
        const parts = [];
        let left = this.ex(e.l);
        e.ops.forEach((op, i) => {
          if (i === e.ops.length - 1) { parts.push(cmp(op, left, this.ex(e.rs[i]))); return; }
          const t = this.tmp();
          parts.push(cmp(op, left, `(${t} = ${this.ex(e.rs[i])})`));
          left = t;
        });
        return '(' + parts.join(' && ') + ')';
      }
      case 'Call': {
        if (e.f.k === 'Name' && e.f.id === 'super' && !e.args.length && !e.kws.length && this.resolve('super') === 'G') return this.superCall(e);
        const args = this.args(e.args, e.kws);
        if (e.f.k === 'Attr') {
          const t = this.tmp();
          return `(${t} = ${this.ex(e.f.v)}, $R.lm(${t}, ${q(e.f.name)}))(${t}${args ? ', ' + args : ''})`;
        }
        return `$R.cf(${this.ex(e.f)})(${args})`;
      }
      case 'Attr': return `$R.ga(${this.ex(e.v)}, ${q(e.name)})`;
      case 'Sub':
        if (e.idx.k === 'Slice') return `$R.gs(${this.ex(e.v)}, ${this.sl(e.idx)})`;
        return `$R.gi(${this.ex(e.v)}, ${this.ex(e.idx)})`;
      case 'Slice': return `$R.slc(${this.sl(e)})`;
      case 'Tuple': {
        if (!e.elts.length) return '$R.ET';
        return `$R.tu([${e.elts.map(x => x.k === 'Starred' ? `...$R.sp(${this.ex(x.v)})` : this.ex(x)).join(', ')}])`;
      }
      case 'List': return `[${e.elts.map(x => x.k === 'Starred' ? `...$R.sp(${this.ex(x.v)})` : this.ex(x)).join(', ')}]`;
      case 'Set': {
        const isK = x => x.k === 'Const' || (x.k === 'Tuple' && x.elts.every(isK)) || (x.k === 'UnaryOp' && (x.op === '-' || x.op === '+') && x.v.k === 'Const');
        const fn = e.elts.length > 2 && e.elts.every(isK) ? 'mksetc' : 'mkset';
        return `$R.${fn}([${e.elts.map(x => x.k === 'Starred' ? `...$R.sp(${this.ex(x.v)})` : this.ex(x)).join(', ')}])`;
      }
      case 'Dict': {
        if (e.keys.some(k => k === null)) return `$R.mkdictx([${e.keys.map((k, i) => k === null ? `[$R.UNP, ${this.ex(e.vals[i])}]` : `[${this.ex(k)}, ${this.ex(e.vals[i])}]`).join(', ')}])`;
        return `$R.mkdict([${e.keys.map((k, i) => `${this.ex(k)}, ${this.ex(e.vals[i])}`).join(', ')}])`;
      }
      case 'IfExp': return `(${this.cond(e.test)} ? ${this.ex(e.body)} : ${this.ex(e.orelse)})`;
      case 'Lambda': return this.func(e, '<lambda>', e.args, e.body, true);
      case 'NamedExpr': {
        const t = this.tmp();
        return `(${t} = ${this.ex(e.v)}, ${this.storeName(e.target.id, t)}, ${t})`;
      }
      case 'Starred': this.fail("can't use starred expression here", e);
      case 'Yield': {
        if (!this.fc.isGen) this.fail("'yield' outside function", e);
        return `(yield ${e.v ? this.ex(e.v) : 'null'})`;
      }
      case 'YieldFrom': {
        if (!this.fc.isGen) this.fail("'yield' outside function", e);
        return `(yield* $R.yfrom(${this.ex(e.v)}))`;
      }
      case 'ListComp': case 'SetComp': case 'DictComp': case 'GenExp': return this.comp(e);
    }
    this.fail('不支持的表达式: ' + e.k, e);
  }

  field(p) {
    const v = this.ex(p.expr);
    let conv = p.conv;
    if (p.debug && !conv && !p.spec) conv = 'r';
    const spec = p.spec ? '(' + (p.spec.length ? p.spec.map(x => typeof x === 'string' ? q(x) : this.field(x)).join(' + ') : '""') + ')' : null;
    const call = !conv && !spec ? `$R.str(${v})` : `$R.ff(${v}, ${conv ? q(conv) : 'null'}, ${spec || 'null'})`;
    return p.debug ? `${q(p.debug)} + ${call}` : call;
  }

  superCall(e) {
    let fc = this.fc;
    while (fc && fc.kind === 'comp') fc = fc.parent;
    if (!fc || fc.kind !== 'func' || !fc.cls || !fc.self) return '$R.nosuper()';
    return `$R.sup($K.c, ${this.load(fc.self, e)})`;
  }

  comp(e) {
    const sc = e.$s;
    const first = this.ex(e.gens[0].iter);
    const fc = this.pushFc(sc, 'comp', { isGen: e.k === 'GenExp', cls: this.fc.cls, self: this.fc.self });
    fc.traced = false;
    let inner;
    if (e.k === 'ListComp') inner = `$r.push(${this.ex(e.elt)});`;
    else if (e.k === 'SetComp') inner = `$r.add(${this.ex(e.elt)});`;
    else if (e.k === 'DictComp') { const kt = this.tmp(); inner = `${kt} = ${this.ex(e.key)}; $r.set(${kt}, ${this.ex(e.val)});`; }
    else inner = `yield ${this.ex(e.elt)};`;
    for (let i = e.gens.length - 1; i >= 0; i--) {
      const g = e.gens[i];
      const it = i === 0 ? '$it' : this.tmp(), v = this.tmp();
      const ifs = g.ifs.map(c => `if (!${this.cond(c)}) continue; `).join('');
      inner = (i === 0 ? '' : `${it} = $R.iter(${this.ex(g.iter)}); `) + `for (;;) { ${this.tick()}if ((${v} = ${it}.nx()) === $R.S) break; ${this.assign(g.target, v)} ${ifs}\n${inner} }`;
    }
    this.popFc();
    const locals = [...sc.assigned];
    const decl = `let $g${this.tempDecl(fc)}${locals.length ? ', ' + locals.map(jsn).join(', ') : ''};`;
    if (e.k === 'GenExp') return `$R.genx((function* ($it) { ${decl} ${inner} })($R.iter(${first})))`;
    const init = e.k === 'ListComp' ? '[]' : e.k === 'SetComp' ? 'new $R.Set()' : 'new $R.Dict()';
    return `(($it) => { ${decl} const $r = ${init}; ${inner} return $r; })($R.iter(${first}))`;
  }
}

function pyCompileEval(src, file) {
  const toks = pyLex(src.trim());
  const p = new PyParser(toks);
  while (p.c.t === 'nl') p.p++;
  const e = p.starList();
  while (p.c.t === 'nl' || p.c.t === 'de') p.p++;
  if (p.c.t !== 'eof') p.fail('invalid syntax');
  const top = pyScopes([{ k: 'Expr', v: e, ln: 1 }]);
  const cc = new PyCompiler(file || '<string>', false);
  const fc = cc.pushFc(top, 'module');
  const body = cc.ex(e);
  cc.popFc();
  return `"use strict";\nconst $mi = {n: '<module>', q: '<module>', f: ${q(cc.file)}, ln: 1};\nlet $l = 1, $g${cc.tempDecl(fc)};\n` + (cc.consts.length ? 'const ' + cc.consts.join(', ') + ';\n' : '') + `try { return ${body}; } catch ($e) { throw $R.tb($e, $l, $mi); }`;
}

function pyCompile(src, file, trace) {
  const body = pyParse(src);
  const top = pyScopes(body);
  const c = new PyCompiler(file || '<user>', trace);
  return c.module(body, top);
}

;
/* ===== minipy · 运行时核心：值、运算、属性、调用、类、异常、迭代 ===== */
function pyCore() {
  const R = {};
  const MAXS = 9007199254740991;
  const STOP = R.S = Symbol('stop');
  const hasOwn = (o, k) => Object.prototype.hasOwnProperty.call(o, k);

  /* ---------- 值 ---------- */
  class PyFloat { constructor(v) { this.v = v; } }
  class PyTuple { constructor(a) { this.a = a; } }
  class KW { constructor(o) { this.o = o; } }
  function Inst() {}
  Inst.prototype = Object.create(null);
  class Descr {}
  class PyProperty extends Descr { constructor(g, s, d) { super(); this.g = g; this.s = s; this.d = d; } }
  class PyStatic extends Descr { constructor(f) { super(); this.f = f; } }
  class PyClassM extends Descr { constructor(f) { super(); this.f = f; } }
  class PyModule { constructor(name, d) { this.name = name; this.d = d; } }
  class PySlice { constructor(a, b, c) { this.start = a; this.stop = b; this.step = c; } }
  class PySuper { constructor(c, o) { this.c = c; this.o = o; } }
  class PyNotImpl {}
  class PyEllipsis {}
  const NotImplemented = new PyNotImpl(), ELL = new PyEllipsis();
  const ET = new PyTuple([]);
  Object.assign(R, { PyFloat, PyTuple, KW, Inst, Descr, PyProperty, PyStatic, PyClassM, PyModule, PySlice, PySuper, NotImplemented, ELL, ET, STOP, MAXS, hasOwn });

  const FCACHE = new Map();
  const F = R.F = v => new PyFloat(v);
  const tu = R.tu = a => a.length ? new PyTuple(a) : ET;
  const norm = R.norm = b => (b >= -9007199254740991n && b <= 9007199254740991n) ? Number(b) : b;
  const big = x => typeof x === 'bigint' ? x : BigInt(x);
  R.big = big;
  // 数字种类：1 整数（含 bool），2 大整数，3 浮点，0 其它
  const nk = x => typeof x === 'number' || typeof x === 'boolean' ? 1 : typeof x === 'bigint' ? 2 : x instanceof PyFloat ? 3 : 0;
  const tofl = x => {
    if (typeof x === 'number') return x;
    if (typeof x === 'boolean') return +x;
    if (typeof x === 'bigint') { const v = Number(x); if (!Number.isFinite(v)) throw E('OverflowError', 'int too large to convert to float'); return v; }
    return x.v;
  };
  R.nk = nk; R.tofl = tofl;
  const isInt = x => typeof x === 'number' || typeof x === 'bigint' || typeof x === 'boolean';
  R.isInt = isInt;
  const asIdx = (x, what) => {
    if (typeof x === 'number') return x;
    if (typeof x === 'boolean') return +x;
    if (typeof x === 'bigint') return Number(x);
    if (x instanceof Inst) { const f = x.__index__; if (typeof f === 'function') return asIdx(f(x), what); }
    throw E('TypeError', what || `'${tn(x)}' object cannot be interpreted as an integer`);
  };
  R.asIdx = asIdx;

  /* ---------- 类型 ---------- */
  const T = R.T = Object.create(null);
  function mkType(name, p, extra) {
    const f = extra && extra.call ? extra.call : function () { throw E('TypeError', `cannot create '${name}' instances`); };
    f.$t = true; f.$n = name; f.$q = name; f.$p = p || Object.create(null); f.$bt = true; f.$mod = 'builtins';
    f.$bases = []; f.$mro = [f];
    T[name] = f;
    return f;
  }
  R.mkType = mkType;
  const objP = Inst.prototype;
  objP.__init__ = function __init__(self) { return null; };
  const OBJ_INIT = objP.__init__;
  T.object = mkType('object', objP, { call: function () { return Object.create(objP); } });
  objP.$c = T.object;

  // 类型名
  const tn = R.tn = v => {
    switch (typeof v) {
      case 'number': case 'bigint': return 'int';
      case 'string': return 'str';
      case 'boolean': return 'bool';
      case 'function': return v.$t ? 'type' : v.$self !== undefined ? 'method' : v.$py ? 'function' : 'builtin_function_or_method';
      case 'undefined': return 'NoneType';
      case 'symbol': return 'object';
    }
    if (v === null) return 'NoneType';
    if (Array.isArray(v)) return 'list';
    if (v instanceof Inst) return v.$c.$n;
    const t = v.$type;
    return t ? t.$n : 'object';
  };
  const typeOf = R.type1 = v => {
    switch (typeof v) {
      case 'number': case 'bigint': return T.int;
      case 'string': return T.str;
      case 'boolean': return T.bool;
      case 'function': return v.$t ? T.type : v.$self !== undefined ? T.method : v.$py ? T.function : T.builtin_function_or_method;
    }
    if (v === null || v === undefined) return T.NoneType;
    if (Array.isArray(v)) return T.list;
    if (v instanceof Inst) return v.$c;
    return v.$type || T.object;
  };

  /* ---------- 异常 ---------- */
  const E = R.E = (name, ...args) => newInst(T[name], args);
  R.KE = k => newInst(T.KeyError, [k]);

  /* ---------- 哈希键 ---------- */
  let idc = 0x7f3a00;
  const idOf = R.idOf = o => { if (o.$id === undefined) Object.defineProperty(o, '$id', { value: (idc += 16), enumerable: false }); return o.$id; };
  const elKey = v => {
    switch (typeof v) {
      case 'number': return String(v);
      case 'bigint': return String(v);
      case 'string': return JSON.stringify(v);
      case 'boolean': return v ? '1' : '0';
      case 'function': return 'o' + idOf(v);
    }
    if (v === null) return 'N';
    if (v instanceof PyTuple) return tupKey(v);
    if (v instanceof PyFloat) return Number.isInteger(v.v) ? String(v.v) : 'f' + v.v;
    const h = hk(v);
    if (typeof h === 'string') return h;
    return 'o' + idOf(v);
  };
  const tupKey = t => { let s = '\u0000('; const a = t.a; for (let i = 0; i < a.length; i++) s += (i ? ',' : '') + elKey(a[i]); return s + ')'; };
  const hk = R.hk = v => {
    switch (typeof v) {
      case 'number': case 'string': case 'bigint': return v;
      case 'boolean': return v ? 1 : 0;
      case 'function': return v;
    }
    if (v === null) return null;
    if (v instanceof PyTuple) return tupKey(v);
    if (v instanceof PyFloat) return Number.isInteger(v.v) ? (Math.abs(v.v) <= MAXS ? v.v || 0 : BigInt(v.v)) : '\u0000f' + v.v;
    if (v instanceof Inst) {
      const h = v.__hash__;
      if (h === undefined || h === OBJ_HASH) return v;
      if (h === null) throw E('TypeError', `unhashable type: '${tn(v)}'`);
      return '\u0000h' + String(h(v));
    }
    if (v instanceof PySet && v.fz) return '\u0000s' + [...v.m.keys()].map(k => typeof k === 'object' && k !== null ? 'o' + idOf(k) : typeof k === 'string' ? JSON.stringify(k) : String(k)).sort().join(',');
    if (Array.isArray(v) || v instanceof PyDict || v instanceof PySet || v instanceof PyDeque) throw E('TypeError', `unhashable type: '${tn(v)}'`);
    return v;
  };
  objP.__hash__ = function __hash__(self) { return idOf(self) >> 4; };
  const OBJ_HASH = objP.__hash__;

  class PyIter { }
  class ArrItBase extends PyIter { constructor(a) { super(); this.a = a; this.i = 0; } nx() { const a = this.a, i = this.i; if (i < a.length) { this.i = i + 1; return a[i]; } this.i = Infinity; return STOP; } }
  /* ---------- 字典 / 集合 ---------- */
  class PyDict {
    constructor() { this.m = new Map(); this.k = null; }
    get size() { return this.m.size; }
    keyOf(h) { if (this.k !== null) { const o = this.k.get(h); if (o !== undefined) return o; } return h; }
    get(key) { return this.m.get(typeof key === 'number' || typeof key === 'string' ? key : hk(key)); }
    set(key, v) {
      if (typeof key === 'number' || typeof key === 'string') { this.m.set(key, v); return; }
      const h = hk(key);
      if (h !== key && !this.m.has(h)) (this.k || (this.k = new Map())).set(h, key);
      this.m.set(h, v);
    }
    has(key) { return this.m.has(typeof key === 'number' || typeof key === 'string' ? key : hk(key)); }
    del(key) { const h = typeof key === 'number' || typeof key === 'string' ? key : hk(key); if (!this.m.has(h)) return false; this.m.delete(h); if (this.k !== null) this.k.delete(h); return true; }
    missing(key) { throw R.KE(key); }
    *keys() { for (const h of this.m.keys()) yield this.keyOf(h); }
    *items() { for (const [h, v] of this.m) yield [this.keyOf(h), v]; }
    clear() { this.m.clear(); this.k = null; }
    copyTo(d) { for (const [h, v] of this.m) { d.m.set(h, v); } if (this.k) d.k = new Map(this.k); return d; }
  }
  class PyDefaultDict extends PyDict {
    constructor(f) { super(); this.f = f; }
    missing(key) { if (this.f === null) throw R.KE(key); const v = cf(this.f)(); this.set(key, v); return v; }
  }
  class PyCounter extends PyDict { missing() { return 0; } }
  class PyOrderedDict extends PyDict {}
  class PySet {
    // m：哈希键 → 元素（插入顺序）；遍历顺序按 CPython 的哈希表重放（见 sorder）
    constructor(fz) { this.m = new Map(); this.fz = !!fz; this.ver = 0; this.pre = 0; this.presz = 0; this.marks = null; this.oc = null; this.ocv = -1; }
    get size() { return this.m.size; }
    add(x) { const h = typeof x === 'number' || typeof x === 'string' ? x : hk(x); if (!this.m.has(h)) { this.m.set(h, x); this.ver++; } }
    addh(h, x) { if (!this.m.has(h)) { this.m.set(h, x); this.ver++; } }
    has(x) { return this.m.has(typeof x === 'number' || typeof x === 'string' ? x : hk(x)); }
    del(x) { return this.delh(typeof x === 'number' || typeof x === 'string' ? x : hk(x)); }
    delh(h) { if (!this.m.delete(h)) return false; this.ver++; if (this.marks !== null) this.marks = null; if (this.pre > this.m.size) this.pre = this.m.size; return true; }
    clear() { this.m.clear(); this.ver++; this.pre = this.presz = 0; this.marks = null; }
    mark() { (this.marks || (this.marks = [])).push(this.m.size); }
  }
  Object.assign(R, { PyDict, PyDefaultDict, PyCounter, PyOrderedDict, PySet });

  /* ---------- CPython 风格的哈希 + 集合遍历顺序 ---------- */
  const U64 = 0xFFFFFFFFFFFFFFFFn, P61 = (1n << 61n) - 1n;
  const intHashB = b => { let h = (b < 0n ? -b : b) % P61; if (b < 0n) h = -h; if (h === -1n) h = -2n; return h; };
  const frexp = v => { let e = Math.floor(Math.log2(Math.abs(v))) + 1; let m = v / 2 ** e; while (Math.abs(m) >= 1) { m /= 2; e++; } while (Math.abs(m) < 0.5) { m *= 2; e--; } return [m, e]; };
  const floatHashB = v => {
    if (Number.isInteger(v)) return intHashB(BigInt(v));
    if (v !== v) return 0n;
    if (!Number.isFinite(v)) return v > 0 ? 314159n : -314159n;
    let [m, e] = frexp(v), sign = 1n;
    if (m < 0) { sign = -1n; m = -m; }
    let x = 0n;
    while (m) { x = ((x << 28n) & P61) | (x >> 33n); m *= 268435456; e -= 28; const y = Math.floor(m); m -= y; x += BigInt(y); if (x >= P61) x -= P61; }
    e = e >= 0 ? e % 61 : 61 - 1 - ((-1 - e) % 61);
    x = ((x << BigInt(e)) & P61) | (x >> BigInt(61 - e));
    x *= sign; if (x === -1n) x = -2n;
    return x;
  };
  const strHashB = s => { let a = 0x811c9dc5, b = 0x01000193 ^ s.length; for (let i = 0; i < s.length; i++) { const c = s.charCodeAt(i); a = Math.imul(a ^ c, 16777619); b = Math.imul(b ^ c, 2246822519) ^ (b >>> 13); } const h = (BigInt(b >>> 0) << 32n) | BigInt(a >>> 0); return BigInt.asIntN(64, h) === -1n ? -2n : BigInt.asIntN(64, h); };
  const XP1 = 11400714785074694791n, XP2 = 14029467366897019727n, XP5 = 2870177450012600261n;
  // 返回有符号 64 位哈希（BigInt）
  const hashB = R.hashB = v => {
    switch (typeof v) {
      case 'number': return intHashB(BigInt(v));
      case 'bigint': return intHashB(v);
      case 'boolean': return v ? 1n : 0n;
      case 'string': return strHashB(v);
      case 'function': return BigInt(idOf(v) >> 4);
    }
    if (v === null) return 4238894112n;
    if (v instanceof PyFloat) return floatHashB(v.v);
    if (v instanceof PyTuple) {
      let acc = XP5;
      for (const x of v.a) { const lane = BigInt.asUintN(64, hashB(x)); acc = BigInt.asUintN(64, acc + lane * XP2); acc = ((acc << 31n) | (acc >> 33n)) & U64; acc = BigInt.asUintN(64, acc * XP1); }
      acc = BigInt.asUintN(64, acc + (BigInt(v.a.length) ^ (XP5 ^ 3527539n)));
      if (acc === U64) return 1546275796n;
      return BigInt.asIntN(64, acc);
    }
    if (v instanceof PySet) {
      const sh = h => BigInt.asUintN(64, ((h ^ 89869747n) ^ (h << 16n)) * 3644798167n);
      let h = 0n;
      for (const x of v.m.values()) h ^= sh(BigInt.asUintN(64, hashB(x)));
      h ^= BigInt.asUintN(64, BigInt(v.m.size + 1) * 1927868237n);
      h ^= (h >> 11n) ^ (h >> 25n);
      h = BigInt.asUintN(64, h * 69069n + 907133923n);
      if (h === U64) h = 590923713n;
      return BigInt.asIntN(64, h);
    }
    if (v instanceof Inst) {
      const f = v.__hash__;
      if (f === null) throw E('TypeError', `unhashable type: '${tn(v)}'`);
      if (f !== undefined && f !== OBJ_HASH) { const r = f(v); if (!isInt(r)) throw E('TypeError', '__hash__ method should return an integer'); return intHashB(big(r)); }
      return BigInt(idOf(v) >> 4);
    }
    hk(v);
    return BigInt(idOf(v) >> 4);
  };
  const M32 = 4294967296;
  // CPython 集合：按插入顺序（加上“整体复制 / 合并”时的预扩容）在同样的开放寻址表上重放，得到遍历顺序
  R.sorder = s => {
    if (s.oc !== null && s.ocv === s.ver) return s.oc;
    const vals = [...s.m.values()], n = vals.length;
    const HI = new Array(n), LO = new Array(n);
    for (let k = 0; k < n; k++) {
      const v = vals[k];
      if (typeof v === 'number') { const x = v === -1 ? -2 : v; HI[k] = Math.floor(x / M32) >>> 0; LO[k] = x >>> 0; }
      else { const u = BigInt.asUintN(64, hashB(v)); HI[k] = Number(u >> 32n); LO[k] = Number(u & 0xFFFFFFFFn); }
    }
    let mask = 7, tab = new Int32Array(8).fill(-1), used = 0, fill = 0;
    const place = k => {
      let i = LO[k] & mask, plo = LO[k], phi = HI[k];
      for (;;) {
        if (tab[i] < 0) { tab[i] = k; return; }
        if (i + 9 <= mask) for (let j = 1; j <= 9; j++) if (tab[i + j] < 0) { tab[i + j] = k; return; }
        plo = ((plo >>> 5) | (phi << 27)) >>> 0; phi = phi >>> 5;
        i = (i * 5 + 1 + plo) & mask;
      }
    };
    const resize = minused => { let ns = 8; while (ns <= minused) ns *= 2; const old = tab; tab = new Int32Array(ns).fill(-1); mask = ns - 1; for (let i = 0; i < old.length; i++) if (old[i] >= 0) place(old[i]); fill = used; };
    let k = 0;
    if (s.pre > 0) { if (s.presz * 5 >= mask * 3) resize(s.presz * 2); const m = Math.min(s.pre, n); for (; k < m; k++) place(k); used = fill = m; }
    const marks = s.marks;
    let mi = 0;
    for (; k < n; k++) {
      if (marks !== null) while (mi < marks.length && marks[mi][0] <= k) { const c = marks[mi++][1]; if ((fill + c) * 5 >= mask * 3) resize((used + c) * 2); }
      place(k); used++; fill++;
      if (fill * 5 >= mask * 3) resize(used > 50000 ? used * 2 : used * 4);
    }
    const out = [];
    for (let i = 0; i < tab.length; i++) if (tab[i] >= 0) out.push(vals[tab[i]]);
    s.oc = out; s.ocv = s.ver;
    return out;
  };
  class SetIt extends ArrItBase { constructor(s) { super(R.sorder(s)); this.s = s; this.n = s.m.size; } nx() { if (this.s.m.size !== this.n) { this.n = -1; throw E('RuntimeError', 'Set changed size during iteration'); } return super.nx(); } }
  R.SetIt = SetIt;

  R.Dict = PyDict; R.Set = PySet;

  /* ---------- 双端队列（环形缓冲） ---------- */
  class PyDeque {
    constructor(ml) { this.b = new Array(8); this.h = 0; this.n = 0; this.ml = ml == null ? null : ml; this.ver = 0; }
    grow() { const b = this.b, nb = new Array(b.length * 2), m = b.length - 1; for (let i = 0; i < this.n; i++) nb[i] = b[(this.h + i) & m]; this.b = nb; this.h = 0; }
    at(i) { return this.b[(this.h + i) & (this.b.length - 1)]; }
    put(i, v) { this.b[(this.h + i) & (this.b.length - 1)] = v; }
    push(x) {
      if (this.ml !== null) { if (this.ml === 0) return; if (this.n === this.ml) this.shift(); }
      if (this.n === this.b.length) this.grow();
      this.b[(this.h + this.n) & (this.b.length - 1)] = x; this.n++; this.ver++;
    }
    unshift(x) {
      if (this.ml !== null) { if (this.ml === 0) return; if (this.n === this.ml) this.pop(); }
      if (this.n === this.b.length) this.grow();
      this.h = (this.h - 1) & (this.b.length - 1); this.b[this.h] = x; this.n++; this.ver++;
    }
    pop() { if (!this.n) throw E('IndexError', 'pop from an empty deque'); this.n--; const i = (this.h + this.n) & (this.b.length - 1); const v = this.b[i]; this.b[i] = undefined; this.ver++; return v; }
    shift() { if (!this.n) throw E('IndexError', 'pop from an empty deque'); const v = this.b[this.h]; this.b[this.h] = undefined; this.h = (this.h + 1) & (this.b.length - 1); this.n--; this.ver++; return v; }
    arr() { const out = new Array(this.n); for (let i = 0; i < this.n; i++) out[i] = this.at(i); return out; }
    setArr(a) { let cap = 8; while (cap < a.length) cap *= 2; this.b = new Array(cap); for (let i = 0; i < a.length; i++) this.b[i] = a[i]; this.h = 0; this.n = a.length; this.ver++; }
  }
  R.PyDeque = PyDeque;

  /* ---------- range ---------- */
  class PyRange {
    constructor(a, b, c) {
      this.start = a; this.stop = b; this.step = c;
      const n = c > 0 ? Math.ceil((b - a) / c) : Math.ceil((a - b) / -c);
      this.len = n > 0 ? n : 0;
    }
  }
  R.PyRange = PyRange;

  /* ---------- 迭代器 ---------- */
  class ArrIt extends ArrItBase {}
  class RangeIt extends PyIter { constructor(r) { super(); this.c = r.start; this.k = r.len; this.s = r.step; } nx() { if (this.k <= 0) return STOP; this.k--; const v = this.c; this.c += this.s; return v; } }
  class StrIt extends PyIter { constructor(s) { super(); this.s = s; this.i = 0; } nx() { const i = this.i; if (i < this.s.length) { this.i = i + 1; return this.s[i]; } return STOP; } }
  class MapIt extends PyIter {
    // 字典 / 集合的迭代：大小变了就报错
    constructor(src, it, kind) { super(); this.src = src; this.it = it; this.n = src.m.size; this.kind = kind; }
    nx() {
      if (this.src.m.size !== this.n) { this.n = -1; throw E('RuntimeError', this.kind === 's' ? 'Set changed size during iteration' : 'dictionary changed size during iteration'); }
      const r = this.it.next();
      if (r.done) return STOP;
      const k = this.kind;
      if (k === 'k') return this.src.keyOf(r.value);
      if (k === 's' || k === 'v') return r.value;
      return new PyTuple([this.src.keyOf(r.value[0]), r.value[1]]);
    }
  }
  class DequeIt extends PyIter { constructor(d) { super(); this.d = d; this.i = 0; this.ver = d.ver; } nx() { if (this.d.ver !== this.ver) throw E('RuntimeError', 'deque mutated during iteration'); if (this.i < this.d.n) return this.d.at(this.i++); return STOP; } }
  class FnIt extends PyIter { constructor(f, name) { super(); this.f = f; this.name = name; } nx() { return this.f(); } }
  class GenIt extends PyIter {
    // 包一个 JS 生成器
    constructor(g, name) { super(); this.g = g; this.done = false; this.name = name || 'generator'; this.rv = null; }
    nx() { if (this.done) return STOP; const r = this.g.next(); if (r.done) { this.done = true; this.rv = r.value; return STOP; } return r.value; }
  }
  class PyGen extends GenIt { constructor(g, info) { super(g, 'generator'); this.info = info; } }
  class InstIt extends PyIter {
    constructor(o) { super(); this.o = o; this.f = o.__next__; if (typeof this.f !== 'function') throw E('TypeError', `iter() returned non-iterator of type '${tn(o)}'`); }
    nx() { try { return this.f(this.o); } catch (e) { if (e instanceof Inst && isSub(e.$c, T.StopIteration)) return STOP; throw e; } }
  }
  Object.assign(R, { PyIter, ArrIt, RangeIt, StrIt, MapIt, DequeIt, FnIt, GenIt, PyGen, InstIt });

  class DictView { constructor(d, kind) { this.d = d; this.kind = kind; } }
  R.DictView = DictView;

  const iter = R.iter = o => {
    if (Array.isArray(o)) return new ArrIt(o);
    if (o instanceof PyRange) return new RangeIt(o);
    if (o instanceof PyIter) return o;
    if (typeof o === 'string') return new StrIt(o);
    if (o instanceof PyTuple) return new ArrIt(o.a);
    if (o instanceof PyDict) return new MapIt(o, o.m.keys(), 'k');
    if (o instanceof PySet) return new SetIt(o);
    if (o instanceof PyDeque) return new DequeIt(o);
    if (o instanceof DictView) return new MapIt(o.d, o.kind === 'k' ? o.d.m.keys() : o.kind === 'v' ? o.d.m.values() : o.d.m.entries(), o.kind);
    if (o instanceof Inst) {
      const f = o.__iter__;
      if (typeof f === 'function') { const r = f(o); if (r instanceof PyIter) return r; if (r instanceof Inst) return new InstIt(r); throw E('TypeError', `iter() returned non-iterator of type '${tn(r)}'`); }
      if (typeof o.__getitem__ === 'function') { let i = 0; return new FnIt(() => { try { return o.__getitem__(o, i++); } catch (e) { if (e instanceof Inst && isSub(e.$c, T.IndexError)) return STOP; throw e; } }, 'iterator'); }
    }
    throw E('TypeError', `'${tn(o)}' object is not iterable`);
  };
  // 任意可迭代 → 新 JS 数组
  const listOf = R.listOf = o => {
    if (Array.isArray(o)) return o.slice();
    if (o instanceof PyTuple) return o.a.slice();
    if (typeof o === 'string') return o.split('');
    if (o instanceof PyRange) { const out = new Array(o.len); for (let i = 0, v = o.start; i < o.len; i++, v += o.step) out[i] = v; return out; }
    if (o instanceof PySet) return R.sorder(o).slice();
    if (o instanceof PyDict) { const out = []; for (const h of o.m.keys()) out.push(o.keyOf(h)); return out; }
    if (o instanceof PyDeque) return o.arr();
    const it = iter(o), out = [];
    for (let v; (v = it.nx()) !== STOP;) out.push(v);
    return out;
  };
  // 展开（只读，可共享）
  R.sp = o => Array.isArray(o) ? o : o instanceof PyTuple ? o.a : listOf(o);

  /* ---------- 真值 / 长度 ---------- */
  const tr = R.tr = v => {
    if (v === true) return true;
    if (v === false || v === null || v === 0 || v === '') return false;
    switch (typeof v) {
      case 'number': case 'string': case 'function': return true;
      case 'bigint': return v !== 0n;
    }
    if (Array.isArray(v)) return v.length > 0;
    if (v instanceof PyFloat) return v.v !== 0;
    if (v instanceof PyDict || v instanceof PySet) return v.m.size > 0;
    if (v instanceof PyTuple) return v.a.length > 0;
    if (v instanceof PyDeque) return v.n > 0;
    if (v instanceof PyRange) return v.len > 0;
    if (v instanceof Inst) {
      const b = v.__bool__;
      if (typeof b === 'function') { const r = b(v); if (typeof r !== 'boolean') throw E('TypeError', `__bool__ should return bool, returned ${tn(r)}`); return r; }
      const l = v.__len__;
      if (typeof l === 'function') return asIdx(l(v)) > 0;
      return true;
    }
    if (v instanceof DictView) return v.d.m.size > 0;
    return true;
  };
  const len = R.len = v => {
    if (Array.isArray(v) || typeof v === 'string') return v.length;
    if (v instanceof PyDict || v instanceof PySet) return v.m.size;
    if (v instanceof PyTuple) return v.a.length;
    if (v instanceof PyDeque) return v.n;
    if (v instanceof PyRange) return v.len;
    if (v instanceof DictView) return v.d.m.size;
    if (v instanceof Inst && typeof v.__len__ === 'function') { const r = v.__len__(v); if (!isInt(r)) throw E('TypeError', `'${tn(r)}' object cannot be interpreted as an integer`); if (r < 0) throw E('ValueError', '__len__() should return >= 0'); return r; }
    throw E('TypeError', `object of type '${tn(v)}' has no len()`);
  };

  /* ---------- 相等 / 比较 ---------- */
  const eq = R.eq = (a, b) => {
    if (a === b) return true;
    const ta = typeof a;
    if ((ta === 'number' || ta === 'string') && typeof b === ta) return false;
    return eq2(a, b);
  };
  const seqEq = (x, y) => { if (x.length !== y.length) return false; for (let i = 0; i < x.length; i++) { const p = x[i], r = y[i]; if (p !== r && !eq(p, r)) return false; } return true; };
  function eq2(a, b) {
    const ka = nk(a), kb = nk(b);
    if (ka && kb) { const x = ka === 3 ? a.v : typeof a === 'boolean' ? +a : a, y = kb === 3 ? b.v : typeof b === 'boolean' ? +b : b; return x == y; }
    if (a instanceof Inst || b instanceof Inst) return instEq(a, b);
    if (ka || kb || a === null || b === null || typeof a === 'string' || typeof b === 'string') return false;
    if (Array.isArray(a)) return Array.isArray(b) && seqEq(a, b);
    if (a instanceof PyTuple) return b instanceof PyTuple && seqEq(a.a, b.a);
    if (a instanceof PyDict) {
      if (!(b instanceof PyDict)) return false;
      if (a instanceof PyCounter && b instanceof PyCounter) {
        for (const [h, v] of a.m) { const w = b.m.get(h); if (!eq(v, w === undefined ? 0 : w)) return false; }
        for (const [h, v] of b.m) { if (!a.m.has(h) && !eq(v, 0)) return false; }
        return true;
      }
      if (a.m.size !== b.m.size) return false;
      if (a instanceof PyOrderedDict && b instanceof PyOrderedDict) { const x = [...a.m], y = [...b.m]; for (let i = 0; i < x.length; i++) if (x[i][0] !== y[i][0] || !eq(x[i][1], y[i][1])) return false; return true; }
      for (const [h, v] of a.m) { if (!b.m.has(h)) return false; const w = b.m.get(h); if (v !== w && !eq(v, w)) return false; }
      return true;
    }
    if (a instanceof PySet) { if (!(b instanceof PySet) || a.m.size !== b.m.size) return false; for (const h of a.m.keys()) if (!b.m.has(h)) return false; return true; }
    if (a instanceof PyDeque) return b instanceof PyDeque && seqEq(a.arr(), b.arr());
    if (a instanceof PyRange) return b instanceof PyRange && seqEq(listOf(a), listOf(b));
    if (a instanceof DictView && b instanceof DictView && a.kind !== 'v') return eq(new PySetFrom(listOf(a)), new PySetFrom(listOf(b)));
    if (a instanceof PySlice) return b instanceof PySlice && eq(a.start, b.start) && eq(a.stop, b.stop) && eq(a.step, b.step);
    return false;
  }
  function PySetFrom(arr) { const s = new PySet(); for (const x of arr) s.add(x); return s; }
  function instEq(a, b) {
    if (a instanceof Inst) { const f = a.__eq__; if (typeof f === 'function' && f !== OBJ_EQ) { const r = f(a, b); if (r !== NotImplemented) return tr(r); } }
    if (b instanceof Inst) { const f = b.__eq__; if (typeof f === 'function' && f !== OBJ_EQ) { const r = f(b, a); if (r !== NotImplemented) return tr(r); } }
    return a === b;
  }
  objP.__eq__ = function __eq__(self, o) { return self === o ? true : NotImplemented; };
  const OBJ_EQ = objP.__eq__;
  R.ne = (a, b) => {
    if (a instanceof Inst && typeof a.__ne__ === 'function') { const r = a.__ne__(a, b); if (r !== NotImplemented) return tr(r); }
    return !eq(a, b);
  };

  const CMPS = ['<', '<=', '>', '>='], CMPD = ['__lt__', '__le__', '__gt__', '__ge__'], CMPR = [2, 3, 0, 1];
  const cmpv = (x, y, op) => op === 0 ? x < y : op === 1 ? x <= y : op === 2 ? x > y : x >= y;
  function cmp(a, b, op) {
    const ta = typeof a;
    if (ta === 'string' && typeof b === 'string') return cmpv(a, b, op);
    const ka = nk(a), kb = nk(b);
    if (ka && kb) return cmpv(ka === 3 ? a.v : ta === 'boolean' ? +a : a, kb === 3 ? b.v : typeof b === 'boolean' ? +b : b, op);
    if (Array.isArray(a) && Array.isArray(b)) return seqCmp(a, b, op);
    if (a instanceof PyTuple && b instanceof PyTuple) return seqCmp(a.a, b.a, op);
    if (a instanceof Inst || b instanceof Inst) {
      if (a instanceof Inst) { const f = a[CMPD[op]]; if (typeof f === 'function') { const r = f(a, b); if (r !== NotImplemented) return tr(r); } }
      if (b instanceof Inst) { const f = b[CMPD[CMPR[op]]]; if (typeof f === 'function') { const r = f(b, a); if (r !== NotImplemented) return tr(r); } }
    }
    if (a instanceof PySet && b instanceof PySet) {
      const sub = (x, y) => { if (x.m.size > y.m.size) return false; for (const h of x.m.keys()) if (!y.m.has(h)) return false; return true; };
      if (op === 0) return a.m.size < b.m.size && sub(a, b);
      if (op === 1) return sub(a, b);
      if (op === 2) return a.m.size > b.m.size && sub(b, a);
      return sub(b, a);
    }
    if (a instanceof PyDeque && b instanceof PyDeque) return seqCmp(a.arr(), b.arr(), op);
    if (a instanceof PyCounter && b instanceof PyCounter) {
      const le = (x, y) => { for (const [h, v] of x.m) { const w = y.m.get(h); if (!cmp(v, w === undefined ? 0 : w, 1)) return false; } for (const [h, v] of y.m) if (!x.m.has(h) && !cmp(0, v, 1)) return false; return true; };
      if (op === 1) return le(a, b); if (op === 3) return le(b, a);
      if (op === 0) return le(a, b) && !eq(a, b); return le(b, a) && !eq(a, b);
    }
    throw E('TypeError', `'${CMPS[op]}' not supported between instances of '${tn(a)}' and '${tn(b)}'`);
  }
  function seqCmp(x, y, op) {
    const n = x.length < y.length ? x.length : y.length;
    for (let i = 0; i < n; i++) {
      const p = x[i], q = y[i];
      if (p === q) continue;
      if (typeof p === 'number' && typeof q === 'number') return cmpv(p, q, op);
      if (!eq(p, q)) return cmp(p, q, op);
    }
    return cmpv(x.length, y.length, op);
  }
  R.lt = (a, b) => (typeof a === 'number' && typeof b === 'number') ? a < b : cmp(a, b, 0);
  R.le = (a, b) => (typeof a === 'number' && typeof b === 'number') ? a <= b : cmp(a, b, 1);
  R.gt = (a, b) => (typeof a === 'number' && typeof b === 'number') ? a > b : cmp(a, b, 2);
  R.ge = (a, b) => (typeof a === 'number' && typeof b === 'number') ? a >= b : cmp(a, b, 3);
  R.cmp = cmp;

  /* ---------- 算术 ---------- */
  const dunder = (o, name) => {
    if (o instanceof Inst) { const f = o[name]; return typeof f === 'function' ? f : null; }
    const t = typeOf(o), f = t.$p && t.$p[name];
    return typeof f === 'function' ? f : null;
  };
  R.dunder = dunder;
  function binop(a, b, op, rop, sym) {
    let f = dunder(a, op);
    if (f) { const r = f(a, b); if (r !== NotImplemented) return r; }
    if (rop) { f = dunder(b, rop); if (f && typeOf(a) !== typeOf(b)) { const r = f(b, a); if (r !== NotImplemented) return r; } }
    throw E('TypeError', `unsupported operand type(s) for ${sym}: '${tn(a)}' and '${tn(b)}'`);
  }
  R.binop = binop;

  R.add = (a, b) => {
    if (typeof a === 'number' && typeof b === 'number') { const r = a + b; return (r <= MAXS && r >= -MAXS) ? r : norm(BigInt(a) + BigInt(b)); }
    if (typeof a === 'string' && typeof b === 'string') return a + b;
    return add2(a, b);
  };
  function add2(a, b) {
    const ka = nk(a), kb = nk(b);
    if (ka && kb) { if (ka === 3 || kb === 3) return F(tofl(a) + tofl(b)); return norm(big(a) + big(b)); }
    if (typeof a === 'string' && !(b instanceof Inst)) throw E('TypeError', `can only concatenate str (not "${tn(b)}") to str`);
    if (Array.isArray(a)) { if (Array.isArray(b)) return a.concat(b); if (!(b instanceof Inst)) throw E('TypeError', `can only concatenate list (not "${tn(b)}") to list`); }
    if (a instanceof PyTuple) { if (b instanceof PyTuple) return tu(a.a.concat(b.a)); if (!(b instanceof Inst)) throw E('TypeError', `can only concatenate tuple (not "${tn(b)}") to tuple`); }
    return binop(a, b, '__add__', '__radd__', '+');
  }
  R.sub = (a, b) => {
    if (typeof a === 'number' && typeof b === 'number') { const r = a - b; return (r <= MAXS && r >= -MAXS) ? r : norm(BigInt(a) - BigInt(b)); }
    const ka = nk(a), kb = nk(b);
    if (ka && kb) { if (ka === 3 || kb === 3) return F(tofl(a) - tofl(b)); return norm(big(a) - big(b)); }
    return binop(a, b, '__sub__', '__rsub__', '-');
  };
  const repeat = (arr, n) => { const out = []; for (let i = 0; i < n; i++) for (let j = 0; j < arr.length; j++) out.push(arr[j]); return out; };
  R.mul = (a, b) => {
    if (typeof a === 'number' && typeof b === 'number') { const r = a * b; if (r <= MAXS && r >= -MAXS) return r || 0; return norm(BigInt(a) * BigInt(b)); }
    return mul2(a, b);
  };
  function mul2(a, b) {
    const ka = nk(a), kb = nk(b);
    if (ka && kb) { if (ka === 3 || kb === 3) return F(tofl(a) * tofl(b)); return norm(big(a) * big(b)); }
    let seq = null, n = null;
    if (typeof a === 'string' || Array.isArray(a) || a instanceof PyTuple) { seq = a; n = b; }
    else if (typeof b === 'string' || Array.isArray(b) || b instanceof PyTuple) { seq = b; n = a; }
    if (seq !== null && !(n instanceof Inst)) {
      if (!isInt(n)) throw E('TypeError', `can't multiply sequence by non-int of type '${tn(n)}'`);
      n = Number(n);
      if (n <= 0) return typeof seq === 'string' ? '' : Array.isArray(seq) ? [] : ET;
      const sz = (typeof seq === 'string' ? seq.length : Array.isArray(seq) ? seq.length : seq.a.length) * n;
      if (sz > 2e8) throw E('MemoryError', '');
      if (typeof seq === 'string') return seq.repeat(n);
      if (Array.isArray(seq)) { if (seq.length === 1) { const out = new Array(n), x = seq[0]; for (let i = 0; i < n; i++) out[i] = x; return out; } return repeat(seq, n); }
      return tu(repeat(seq.a, n));
    }
    return binop(a, b, '__mul__', '__rmul__', '*');
  }
  R.div = (a, b) => {
    const ka = nk(a), kb = nk(b);
    if (ka && kb) {
      if (ka !== 3 && kb !== 3) {
        if (b == 0) throw E('ZeroDivisionError', 'division by zero');
        if (ka === 2 || kb === 2) return F(bigDiv(big(a), big(b)));
        return F(Number(a) / Number(b));
      }
      const y = tofl(b); if (y === 0) throw E('ZeroDivisionError', 'float division by zero');
      return F(tofl(a) / y);
    }
    return binop(a, b, '__truediv__', '__rtruediv__', '/');
  };
  function bigDiv(x, y) {
    const r = Number(x) / Number(y);
    if (Number.isFinite(r) && Math.abs(Number(x)) < 1e300 && Math.abs(Number(y)) < 1e300) return r;
    // 大数：先算整数部分再加小数部分
    const q = x / y, rem = x % y;
    const v = Number(q) + Number(rem) / Number(y);
    if (!Number.isFinite(v)) throw E('OverflowError', 'integer division result too large for a float');
    return v;
  }
  R.fdiv = (a, b) => {
    if (typeof a === 'number' && typeof b === 'number') {
      if (b === 0) throw E('ZeroDivisionError', 'integer division or modulo by zero');
      return Math.floor(a / b) || 0;
    }
    const ka = nk(a), kb = nk(b);
    if (ka && kb) {
      if (ka !== 3 && kb !== 3) {
        const x = big(a), y = big(b);
        if (y === 0n) throw E('ZeroDivisionError', 'integer division or modulo by zero');
        let q = x / y; if ((x % y !== 0n) && ((x < 0n) !== (y < 0n))) q -= 1n;
        return norm(q);
      }
      const x = tofl(a), y = tofl(b);
      if (y === 0) throw E('ZeroDivisionError', 'float floor division by zero');
      return F(pyFloorDiv(x, y));
    }
    return binop(a, b, '__floordiv__', '__rfloordiv__', '//');
  };
  const pyFmod = (x, y) => { let m = x % y; if (m) { if ((y < 0) !== (m < 0)) m += y; } else m = y < 0 ? -0 : 0; return m; };
  function pyFloorDiv(x, y) {
    const m = x % y; let d = (x - m) / y;
    if (m && ((y < 0) !== (m < 0))) d -= 1;
    if (d) { let f = Math.floor(d); if (d - f > 0.5) f += 1; return f; }
    const q = x / y; return (q < 0 || Object.is(q, -0)) ? -0 : 0;
  }
  R.mod = (a, b) => {
    if (typeof a === 'number' && typeof b === 'number') {
      if (b === 0) throw E('ZeroDivisionError', 'integer modulo by zero');
      const r = a % b; return (r !== 0 && (r < 0) !== (b < 0)) ? r + b : r || 0;
    }
    if (typeof a === 'string') return R.pformat(a, b);
    const ka = nk(a), kb = nk(b);
    if (ka && kb) {
      if (ka !== 3 && kb !== 3) {
        const x = big(a), y = big(b);
        if (y === 0n) throw E('ZeroDivisionError', 'integer modulo by zero');
        let r = x % y; if (r !== 0n && (r < 0n) !== (y < 0n)) r += y;
        return norm(r);
      }
      const x = tofl(a), y = tofl(b);
      if (y === 0) throw E('ZeroDivisionError', 'float modulo by zero');
      return F(pyFmod(x, y));
    }
    return binop(a, b, '__mod__', '__rmod__', '%');
  };
  R.pow = (a, b) => {
    if (typeof a === 'number' && typeof b === 'number' && b >= 0) {
      const r = a ** b;
      if (Number.isInteger(r) && r < 2147483648 && r > -2147483648) return r || 0;
      if (b > 1e7 && a !== 0 && a !== 1 && a !== -1) throw E('MemoryError', '');
      return norm(BigInt(a) ** BigInt(b));
    }
    const ka = nk(a), kb = nk(b);
    if (ka && kb) {
      if (ka !== 3 && kb !== 3) {
        const x = big(a), y = big(b);
        if (y >= 0n) { if (y > 10000000n && x !== 0n && x !== 1n && x !== -1n) throw E('MemoryError', ''); return norm(x ** y); }
        if (x === 0n) throw E('ZeroDivisionError', '0.0 cannot be raised to a negative power');
        return F(tofl(a) ** tofl(b));
      }
      const x = tofl(a), y = tofl(b);
      if (x === 0 && y < 0) throw E('ZeroDivisionError', '0.0 cannot be raised to a negative power');
      if (x < 0 && !Number.isInteger(y)) throw E('ValueError', '负数的小数次方会得到复数，这里不支持');
      const r = x ** y;
      if (!Number.isFinite(r) && Number.isFinite(x) && Number.isFinite(y)) throw E('OverflowError', '(34, \'Numerical result out of range\')');
      return F(r);
    }
    return binop(a, b, '__pow__', '__rpow__', '** or pow()');
  };
  const i32 = x => typeof x === 'number' && x >= -2147483648 && x <= 2147483647;
  const bitArgs = (a, b, sym) => {
    if (isInt(a) && isInt(b)) return true;
    return false;
  };
  R.band = (a, b) => {
    if (i32(a) && i32(b)) return a & b;
    if (typeof a === 'boolean' && typeof b === 'boolean') return a && b;
    if (bitArgs(a, b)) return norm(big(a) & big(b));
    return binop(a, b, '__and__', '__rand__', '&');
  };
  R.bor = (a, b) => {
    if (i32(a) && i32(b)) return a | b;
    if (typeof a === 'boolean' && typeof b === 'boolean') return a || b;
    if (bitArgs(a, b)) return norm(big(a) | big(b));
    return binop(a, b, '__or__', '__ror__', '|');
  };
  R.bxor = (a, b) => {
    if (i32(a) && i32(b)) return a ^ b;
    if (typeof a === 'boolean' && typeof b === 'boolean') return a !== b;
    if (bitArgs(a, b)) return norm(big(a) ^ big(b));
    return binop(a, b, '__xor__', '__rxor__', '^');
  };
  R.lsh = (a, b) => {
    if (isInt(a) && isInt(b)) {
      if (b < 0) throw E('ValueError', 'negative shift count');
      if (typeof a !== 'bigint' && b < 53) { const r = Number(a) * 2 ** Number(b); if (r <= MAXS && r >= -MAXS) return r; }
      if (b > 1e7 && a != 0) throw E('MemoryError', '');
      return norm(big(a) << big(b));
    }
    return binop(a, b, '__lshift__', '__rlshift__', '<<');
  };
  R.rsh = (a, b) => {
    if (isInt(a) && isInt(b)) {
      if (b < 0) throw E('ValueError', 'negative shift count');
      if (typeof a !== 'bigint') { const x = Number(a); if (b > 60) return x < 0 ? -1 : 0; return Math.floor(x / 2 ** Number(b)) || 0; }
      return norm(a >> big(b));
    }
    return binop(a, b, '__rshift__', '__rrshift__', '>>');
  };
  R.matmul = (a, b) => binop(a, b, '__matmul__', '__rmatmul__', '@');
  R.neg = a => {
    if (typeof a === 'number') return -a || 0;
    if (typeof a === 'boolean') return -a || 0;
    if (typeof a === 'bigint') return norm(-a);
    if (a instanceof PyFloat) return F(-a.v);
    const f = dunder(a, '__neg__'); if (f) return f(a);
    throw E('TypeError', `bad operand type for unary -: '${tn(a)}'`);
  };
  R.pos = a => {
    if (typeof a === 'number' || typeof a === 'bigint' || a instanceof PyFloat) return a;
    if (typeof a === 'boolean') return +a;
    const f = dunder(a, '__pos__'); if (f) return f(a);
    throw E('TypeError', `bad operand type for unary +: '${tn(a)}'`);
  };
  R.inv = a => {
    if (typeof a === 'number' || typeof a === 'boolean') { const r = -a - 1; return r >= -MAXS ? r : norm(-big(a) - 1n); }
    if (typeof a === 'bigint') return norm(-a - 1n);
    const f = dunder(a, '__invert__'); if (f) return f(a);
    throw E('TypeError', `bad operand type for unary ~: '${tn(a)}'`);
  };
  const IOPS = { '+': ['__iadd__', 'add'], '-': ['__isub__', 'sub'], '*': ['__imul__', 'mul'], '/': ['__itruediv__', 'div'], '//': ['__ifloordiv__', 'fdiv'], '%': ['__imod__', 'mod'], '**': ['__ipow__', 'pow'], '<<': ['__ilshift__', 'lsh'], '>>': ['__irshift__', 'rsh'], '&': ['__iand__', 'band'], '|': ['__ior__', 'bor'], '^': ['__ixor__', 'bxor'], '@': ['__imatmul__', 'matmul'] };
  R.iadd = (a, b) => {
    if (typeof a === 'number' && typeof b === 'number') { const r = a + b; return (r <= MAXS && r >= -MAXS) ? r : norm(BigInt(a) + BigInt(b)); }
    if (Array.isArray(a)) { if (Array.isArray(b) && b !== a) { for (let i = 0; i < b.length; i++) a.push(b[i]); } else { const x = listOf(b); for (let i = 0; i < x.length; i++) a.push(x[i]); } return a; }
    return R.iop('+', a, b);
  };
  R.iop = (op, a, b) => {
    const [im, fn] = IOPS[op];
    if (op === '*' && Array.isArray(a)) { if (!isInt(b)) throw E('TypeError', `can't multiply sequence by non-int of type '${tn(b)}'`); const n = Number(b); const c = a.slice(); a.length = 0; for (let i = 0; i < n; i++) for (const x of c) a.push(x); return a; }
    if (!(typeof a === 'number' || typeof a === 'string' || typeof a === 'bigint' || a instanceof PyFloat || a instanceof PyTuple)) {
      const f = dunder(a, im);
      if (f) { const r = f(a, b); if (r !== NotImplemented) return r; }
    }
    return R[fn](a, b);
  };

  /* ---------- 下标 ---------- */
  // Python 切片下标 → [start, stop, step, count]
  const sliceIdx = R.sliceIdx = (n, lo, hi, st) => {
    let step = 1;
    if (st !== undefined && st !== null) { step = asIdx(st, 'slice indices must be integers or None or have an __index__ method'); if (step === 0) throw E('ValueError', 'slice step cannot be zero'); }
    let a, b;
    const ix = v => asIdx(v, 'slice indices must be integers or None or have an __index__ method');
    if (step > 0) {
      if (lo === undefined || lo === null) a = 0; else { a = ix(lo); if (a < 0) { a += n; if (a < 0) a = 0; } else if (a > n) a = n; }
      if (hi === undefined || hi === null) b = n; else { b = ix(hi); if (b < 0) { b += n; if (b < 0) b = 0; } else if (b > n) b = n; }
      return [a, b, step, b > a ? Math.floor((b - a - 1) / step) + 1 : 0];
    }
    if (lo === undefined || lo === null) a = n - 1; else { a = ix(lo); if (a < 0) { a += n; if (a < 0) a = -1; } else if (a >= n) a = n - 1; }
    if (hi === undefined || hi === null) b = -1; else { b = ix(hi); if (b < 0) { b += n; if (b < 0) b = -1; } else if (b >= n) b = n - 1; }
    return [a, b, step, a > b ? Math.floor((a - b - 1) / -step) + 1 : 0];
  };
  const pick = (get, n, lo, hi, st) => {
    const [a, , step, cnt] = sliceIdx(n, lo, hi, st), out = new Array(cnt);
    for (let i = 0, j = a; i < cnt; i++, j += step) out[i] = get(j);
    return out;
  };
  R.gs = (o, lo, hi, st) => {
    if (Array.isArray(o)) { if ((st === undefined || st === null || st === 1)) { const [a, b] = sliceIdx(o.length, lo, hi, 1); return o.slice(a, b); } return pick(j => o[j], o.length, lo, hi, st); }
    if (typeof o === 'string') { if ((st === undefined || st === null || st === 1)) { const [a, b] = sliceIdx(o.length, lo, hi, 1); return o.slice(a, b); } return pick(j => o[j], o.length, lo, hi, st).join(''); }
    if (o instanceof PyTuple) return tu(R.gs(o.a, lo, hi, st));
    if (o instanceof PyRange) {
      const [a, , step, cnt] = sliceIdx(o.len, lo, hi, st);
      const s0 = o.start + a * o.step, s1 = o.step * step;
      return new PyRange(s0, s0 + cnt * s1, s1);
    }
    return R.gi(o, new PySlice(lo === undefined ? null : lo, hi === undefined ? null : hi, st === undefined ? null : st));
  };
  R.slc = (lo, hi, st) => new PySlice(lo === undefined ? null : lo, hi === undefined ? null : hi, st === undefined ? null : st);
  const idxErr = (o, i) => E('TypeError', `${tn(o) === 'str' ? 'string' : tn(o)} indices must be integers${tn(o) === 'str' ? '' : ' or slices'}, not ${tn(o) === 'str' ? "'" + tn(i) + "'" : tn(i)}`);
  R.gi = (o, i) => {
    if (Array.isArray(o)) {
      if (typeof i === 'number') { const v = o[i < 0 ? i + o.length : i]; if (v !== undefined) return v; throw E('IndexError', 'list index out of range'); }
      if (i instanceof PySlice) return R.gs(o, i.start, i.stop, i.step);
      if (typeof i === 'boolean' || typeof i === 'bigint') return R.gi(o, Number(i));
      if (i instanceof Inst && typeof i.__index__ === 'function') return R.gi(o, asIdx(i));
      throw idxErr(o, i);
    }
    if (o instanceof PyDict) {
      const v = o.m.get(typeof i === 'number' || typeof i === 'string' ? i : hk(i));
      if (v !== undefined) return v;
      return o.missing(i);
    }
    if (typeof o === 'string') {
      if (typeof i === 'number') { const c = o[i < 0 ? i + o.length : i]; if (c !== undefined) return c; throw E('IndexError', 'string index out of range'); }
      if (i instanceof PySlice) return R.gs(o, i.start, i.stop, i.step);
      if (typeof i === 'boolean' || typeof i === 'bigint') return R.gi(o, Number(i));
      throw idxErr(o, i);
    }
    if (o instanceof PyTuple) {
      if (typeof i === 'number') { const v = o.a[i < 0 ? i + o.a.length : i]; if (v !== undefined) return v; throw E('IndexError', 'tuple index out of range'); }
      if (i instanceof PySlice) return R.gs(o, i.start, i.stop, i.step);
      if (typeof i === 'boolean' || typeof i === 'bigint') return R.gi(o, Number(i));
      throw idxErr(o, i);
    }
    if (o instanceof PyDeque) {
      if (i instanceof PySlice) throw E('TypeError', "sequence index must be integer, not 'slice'");
      let k = asIdx(i, `sequence index must be integer, not '${tn(i)}'`); if (k < 0) k += o.n;
      if (k < 0 || k >= o.n) throw E('IndexError', 'deque index out of range');
      return o.at(k);
    }
    if (o instanceof PyRange) {
      if (i instanceof PySlice) return R.gs(o, i.start, i.stop, i.step);
      let k = asIdx(i, `range indices must be integers or slices, not ${tn(i)}`); if (k < 0) k += o.len;
      if (k < 0 || k >= o.len) throw E('IndexError', 'range object index out of range');
      return o.start + k * o.step;
    }
    if (o instanceof Inst) { const f = o.__getitem__; if (typeof f === 'function') return f(o, i); }
    if (typeof o === 'function' && o.$t) {
      if (o.$cg) return o.$cg(i);
      const f = o.$p.__class_getitem__; if (f) return f(o, i);
      return o;
    }
    if (o && o.$alias) return o;
    throw E('TypeError', `'${tn(o)}' object is not subscriptable`);
  };
  R.si = (o, i, v) => {
    if (Array.isArray(o)) {
      if (typeof i === 'number') { const k = i < 0 ? i + o.length : i; if (k >= 0 && k < o.length) { o[k] = v; return; } throw E('IndexError', 'list assignment index out of range'); }
      if (i instanceof PySlice) return R.ss(o, i.start, i.stop, i.step, v);
      if (typeof i === 'boolean' || typeof i === 'bigint') return R.si(o, Number(i), v);
      throw E('TypeError', `list indices must be integers or slices, not ${tn(i)}`);
    }
    if (o instanceof PyDict) { o.set(i, v); return; }
    if (o instanceof PyDeque) {
      let k = asIdx(i); if (k < 0) k += o.n;
      if (k < 0 || k >= o.n) throw E('IndexError', 'deque index out of range');
      o.put(k, v); return;
    }
    if (o instanceof Inst) { const f = o.__setitem__; if (typeof f === 'function') { f(o, i, v); return; } }
    throw E('TypeError', `'${tn(o)}' object does not support item assignment`);
  };
  R.ss = (o, lo, hi, st, v) => {
    if (!Array.isArray(o)) { if (o instanceof Inst) return R.si(o, new PySlice(lo ?? null, hi ?? null, st ?? null), v); throw E('TypeError', `'${tn(o)}' object does not support item assignment`); }
    const vals = listOf(v);
    if (st === undefined || st === null || st === 1) {
      const [a, b0] = sliceIdx(o.length, lo, hi, 1), b = Math.max(a, b0);
      if (vals.length === b - a) { for (let i = 0; i < vals.length; i++) o[a + i] = vals[i]; return; }
      const tail = o.slice(b); o.length = a;
      for (let i = 0; i < vals.length; i++) o.push(vals[i]);
      for (let i = 0; i < tail.length; i++) o.push(tail[i]);
      return;
    }
    const [a, , step, cnt] = sliceIdx(o.length, lo, hi, st);
    if (vals.length !== cnt) throw E('ValueError', `attempt to assign sequence of size ${vals.length} to extended slice of size ${cnt}`);
    for (let i = 0, j = a; i < cnt; i++, j += step) o[j] = vals[i];
  };
  R.di = (o, i) => {
    if (Array.isArray(o)) {
      if (i instanceof PySlice) return R.ds(o, i.start, i.stop, i.step);
      let k = asIdx(i, `list indices must be integers or slices, not ${tn(i)}`); if (k < 0) k += o.length;
      if (k < 0 || k >= o.length) throw E('IndexError', 'list assignment index out of range');
      o.splice(k, 1); return;
    }
    if (o instanceof PyDict) { if (!o.del(i)) throw R.KE(i); return; }
    if (o instanceof PyDeque) { let k = asIdx(i); if (k < 0) k += o.n; if (k < 0 || k >= o.n) throw E('IndexError', 'deque index out of range'); const a = o.arr(); a.splice(k, 1); o.setArr(a); return; }
    if (o instanceof Inst) { const f = o.__delitem__; if (typeof f === 'function') { f(o, i); return; } }
    throw E('TypeError', `'${tn(o)}' object doesn't support item deletion`);
  };
  R.ds = (o, lo, hi, st) => {
    if (!Array.isArray(o)) return R.di(o, new PySlice(lo ?? null, hi ?? null, st ?? null));
    if (st === undefined || st === null || st === 1) { const [a, b] = sliceIdx(o.length, lo, hi, 1); if (b > a) o.splice(a, b - a); return; }
    const [a, , step, cnt] = sliceIdx(o.length, lo, hi, st);
    const kill = new Set(); for (let i = 0, j = a; i < cnt; i++, j += step) kill.add(j);
    const keep = o.filter((_, j) => !kill.has(j)); o.length = 0; for (const x of keep) o.push(x);
  };

  /* ---------- in ---------- */
  R.inn = (x, c) => {
    if (c instanceof PySet || c instanceof PyDict) return c.m.has(typeof x === 'number' || typeof x === 'string' ? x : hk(x));
    if (Array.isArray(c)) {
      if (typeof x === 'number' || typeof x === 'string') { if (c.indexOf(x) >= 0) return true; for (let i = 0; i < c.length; i++) { const y = c[i]; if (typeof y === 'object' || typeof y === 'boolean' || typeof y === 'bigint') { if (y !== null && eq(y, x)) return true; } } return false; }
      for (let i = 0; i < c.length; i++) { const y = c[i]; if (y === x || eq(y, x)) return true; }
      return false;
    }
    if (typeof c === 'string') { if (typeof x !== 'string') throw E('TypeError', `'in <string>' requires string as left operand, not ${tn(x)}`); return c.includes(x); }
    if (c instanceof PyTuple) { for (const y of c.a) if (y === x || eq(y, x)) return true; return false; }
    if (c instanceof PyRange) {
      if (!isInt(x)) { for (let v = c.start, k = 0; k < c.len; k++, v += c.step) if (eq(v, x)) return true; return false; }
      const v = Number(x);
      if (c.step > 0 ? (v < c.start || v >= c.stop) : (v > c.start || v <= c.stop)) return false;
      return (v - c.start) % c.step === 0;
    }
    if (c instanceof DictView) { if (c.kind === 'k') return c.d.has(x); const it = iter(c); for (let v; (v = it.nx()) !== STOP;) if (eq(v, x)) return true; return false; }
    if (c instanceof Inst && typeof c.__contains__ === 'function') return tr(c.__contains__(c, x));
    if (c instanceof PyDeque) { for (let i = 0; i < c.n; i++) { const y = c.at(i); if (y === x || eq(y, x)) return true; } return false; }
    if (c instanceof PyIter || c instanceof Inst) { const it = iter(c); for (let v; (v = it.nx()) !== STOP;) if (v === x || eq(v, x)) return true; return false; }
    throw E('TypeError', `argument of type '${tn(c)}' is not iterable`);
  };

  /* ---------- 解包 ---------- */
  R.unpack = (v, n) => {
    let a;
    if (Array.isArray(v)) a = v; else if (v instanceof PyTuple) a = v.a;
    else {
      if (!(typeof v === 'string' || v instanceof PyIter || v instanceof PyDict || v instanceof PySet || v instanceof PyDeque || v instanceof PyRange || v instanceof DictView || v instanceof Inst)) throw E('TypeError', `cannot unpack non-iterable ${tn(v)} object`);
      const it = iter(v); a = [];
      for (let x; (x = it.nx()) !== STOP;) { a.push(x); if (a.length > n) throw E('ValueError', `too many values to unpack (expected ${n})`); }
    }
    if (a.length !== n) { if (a.length > n) throw E('ValueError', `too many values to unpack (expected ${n})`); throw E('ValueError', `not enough values to unpack (expected ${n}, got ${a.length})`); }
    return a;
  };
  R.unpackx = (v, before, after) => {
    if (!(Array.isArray(v) || v instanceof PyTuple || typeof v === 'string' || v instanceof PyIter || v instanceof PyDict || v instanceof PySet || v instanceof PyDeque || v instanceof PyRange || v instanceof DictView || v instanceof Inst)) throw E('TypeError', `cannot unpack non-iterable ${tn(v)} object`);
    const a = listOf(v);
    if (a.length < before + after) throw E('ValueError', `not enough values to unpack (expected at least ${before + after}, got ${a.length})`);
    return [...a.slice(0, before), a.slice(before, a.length - after), ...a.slice(a.length - after)];
  };

  /* ---------- 函数与调用 ---------- */
  R.KW = KW;
  R.kw = (pairs, ...maps) => {
    const o = Object.create(null);
    for (let i = 0; i < pairs.length; i += 2) o[pairs[i]] = pairs[i + 1];
    for (const m of maps) {
      if (!(m instanceof PyDict)) throw E('TypeError', `argument after ** must be a mapping, not ${tn(m)}`);
      for (const [k, v] of m.items()) { if (typeof k !== 'string') throw E('TypeError', 'keywords must be strings'); if (k in o) throw E('TypeError', `got multiple values for keyword argument '${k}'`); o[k] = v; }
    }
    return new KW(o);
  };
  // 拆出位置参数和关键字参数（给内置函数用）
  R.kws = args => {
    const n = args.length;
    if (n && args[n - 1] instanceof KW) return [Array.prototype.slice.call(args, 0, n - 1), args[n - 1].o];
    return [Array.prototype.slice.call(args), null];
  };
  const plural = (n, w) => `${n} ${w}${n === 1 ? '' : 's'}`;
  const nameList = a => a.length === 1 ? `'${a[0]}'` : a.length === 2 ? `'${a[0]}' and '${a[1]}'` : a.slice(0, -1).map(x => `'${x}'`).join(', ') + `, and '${a[a.length - 1]}'`;
  R.bind = (I, A) => {
    let n = A.length, kw = null;
    if (n && A[n - 1] instanceof KW) { kw = A[n - 1].o; n--; }
    const np = I.a.length, nko = I.ko.length, hasVa = I.va !== null;
    const out = new Array(np + (hasVa ? 1 : 0) + nko + (I.kw ? 1 : 0));
    const take = n < np ? n : np;
    for (let i = 0; i < take; i++) out[i] = A[i];
    if (n > np) {
      if (!hasVa) {
        const nd = I.d.length, given = n + (kw ? Object.keys(kw).filter(k => I.ko.includes(k)).length : 0);
        const want = nd ? `from ${np - nd} to ${np}` : String(np);
        throw E('TypeError', `${I.q}() takes ${want} positional argument${np === 1 && !nd ? '' : 's'} but ${n} ${n === 1 ? 'was' : 'were'} given`);
      }
      out[np] = tu(Array.prototype.slice.call(A, np, n));
    } else if (hasVa) out[np] = ET;
    let extra = null;
    if (I.kw) extra = new PyDict();
    if (kw) for (const k in kw) {
      let idx = I.a.indexOf(k);
      if (idx >= 0 && idx >= (I.po || 0)) { if (out[idx] !== undefined) throw E('TypeError', `${I.q}() got multiple values for argument '${k}'`); out[idx] = kw[k]; continue; }
      idx = I.ko.indexOf(k);
      if (idx >= 0) { out[np + (hasVa ? 1 : 0) + idx] = kw[k]; continue; }
      if (extra) { extra.set(k, kw[k]); continue; }
      throw E('TypeError', `${I.q}() got an unexpected keyword argument '${k}'`);
    }
    const nd = I.d.length, fd = np - nd, miss = [];
    for (let i = 0; i < np; i++) if (out[i] === undefined) { if (i >= fd) out[i] = I.d[i - fd]; else miss.push(I.a[i]); }
    if (miss.length) throw E('TypeError', `${I.q}() missing ${miss.length} required positional argument${miss.length > 1 ? 's' : ''}: ${nameList(miss)}`);
    const kmiss = [];
    for (let j = 0; j < nko; j++) { const p = np + (hasVa ? 1 : 0) + j; if (out[p] === undefined) { if (I.kd[j] !== undefined) out[p] = I.kd[j]; else kmiss.push(I.ko[j]); } }
    if (kmiss.length) throw E('TypeError', `${I.q}() missing ${kmiss.length} required keyword-only argument${kmiss.length > 1 ? 's' : ''}: ${nameList(kmiss)}`);
    if (I.kw) out[out.length - 1] = extra;
    return out;
  };
  R.fn = (info, f) => { f.$i = info; f.$py = 1; return f; };
  R.fng = (info, g) => {
    g.$i = info;
    const w = function () { return new PyGen(g.apply(null, arguments), info); };
    w.$i = info; w.$py = 1; w.$gen = true;
    return w;
  };
  R.genx = g => new GenIt(g, 'generator');
  R.yfrom = function* (v) {
    if (v instanceof GenIt) { const r = yield* v.g; return r; }
    const it = iter(v); for (let x; (x = it.nx()) !== STOP;) yield x;
    return null;
  };
  // 可调用检查
  const cf = R.cf = f => typeof f === 'function' ? f : callableOf(f);
  function callableOf(f) {
    if (f instanceof Inst) { const c = f.__call__; if (typeof c === 'function') return function () { return c(f, ...arguments); }; }
    throw E('TypeError', `'${tn(f)}' object is not callable`);
  }
  R.callable = f => typeof f === 'function' || (f instanceof Inst && typeof f.__call__ === 'function');
  // 去掉第一个参数（模块函数、实例属性里的函数被当方法调用时）
  const d1 = R.d1 = f => {
    if (typeof f !== 'function') { const c = callableOf(f); return function (_s, ...a) { return c(...a); }; }
    let w = f.$d1;
    if (w === undefined) { w = function (_s, ...a) { return f.apply(null, a); }; Object.defineProperty(f, '$d1', { value: w, enumerable: false }); }
    return w;
  };
  const bound = R.bound = (f, self) => {
    const b = function () { return f(self, ...arguments); };
    b.$self = self; b.$func = f;
    return b;
  };

  /* ---------- 属性 ---------- */
  R.ga = (o, n) => {
    if (o instanceof Inst) {
      const v = o[n];
      if (v === undefined) return gaMissing(o, n);
      if (typeof v === 'function' || v instanceof Descr) return gaSpecial(o, n, v);
      return v;
    }
    return gaOther(o, n);
  };
  function gaSpecial(o, n, v) {
    if (hasOwn(o, n)) return v;
    if (v instanceof Descr) {
      if (v instanceof PyProperty) { if (!v.g) throw E('AttributeError', `property '${n}' of '${tn(o)}' object has no getter`); return v.g(o); }
      if (v instanceof PyStatic) return v.f;
      if (v instanceof PyClassM) return bound(v.f, o.$c);
      return v;
    }
    if (v.$t) return v;
    if (v.$py || v.$meth) return bound(v, o);
    return v;
  }
  function gaMissing(o, n) {
    if (n === '__class__') return o.$c;
    if (n === '__dict__') { const d = new PyDict(); for (const k of Object.keys(o)) d.set(k, o[k]); return d; }
    const g = o.__getattr__;
    if (typeof g === 'function') return g(o, n);
    if (o.$c.$exc) {
      if (n === 'args') return ET;
      if (n === '__traceback__' || n === '__cause__' || n === '__context__') return null;
      if (n === 'value' && isSub(o.$c, T.StopIteration)) { const a = o.args; return a && a.a.length ? a.a[0] : null; }
    }
    throw E('AttributeError', `'${tn(o)}' object has no attribute '${n}'`);
  }
  function gaOther(o, n) {
    if (o === null || o === undefined) throw E('AttributeError', `'NoneType' object has no attribute '${n}'`);
    if (typeof o === 'function') {
      if (o.$t) return clsAttr(o, n);
      if (n === '__name__') return o.$i ? o.$i.n : o.$n || o.name || '?';
      if (n === '__qualname__') return o.$i ? o.$i.q : o.$n || o.name || '?';
      if (n === '__doc__') return null;
      if (n === '__module__') return '__main__';
      if (n === '__defaults__') return o.$i && o.$i.d.length ? tu(o.$i.d) : null;
      if (n === '__self__' && o.$self !== undefined) return o.$self;
      if (n === '__func__' && o.$func !== undefined) return o.$func;
      if (n === '__wrapped__' && o.$wrapped) return o.$wrapped;
      if (hasOwn(o, n) && !n.startsWith('$')) return o[n];
      throw E('AttributeError', `'${tn(o)}' object has no attribute '${n}'`);
    }
    if (o instanceof PyModule) {
      const v = o.d[n];
      if (v !== undefined) return v;
      if (n === '__name__') return o.name;
      throw E('AttributeError', `module '${o.name}' has no attribute '${n}'`);
    }
    if (o instanceof PySuper) return superAttr(o, n, false);
    const t = typeOf(o);
    const v = t.$p[n];
    if (v !== undefined) {
      if (typeof v === 'function') return v.$attr ? v(o) : bound(v, o);
      if (v instanceof PyProperty) return v.g(o);
      return v;
    }
    if (n === '__class__') return t;
    if (o instanceof PyFloat) { if (n === 'real') return o; if (n === 'imag') return F(0); }
    if (isInt(o)) { if (n === 'real' || n === 'numerator') return typeof o === 'boolean' ? +o : o; if (n === 'imag') return 0; if (n === 'denominator') return 1; }
    if (o instanceof PyRange && (n === 'start' || n === 'stop' || n === 'step')) return o[n];
    if (o instanceof PySlice && (n === 'start' || n === 'stop' || n === 'step')) return o[n];
    if (o instanceof PyDefaultDict && n === 'default_factory') return o.f;
    if (o instanceof PyDeque && n === 'maxlen') return o.ml;
    throw E('AttributeError', `'${tn(o)}' object has no attribute '${n}'`);
  }
  function clsAttr(C, n) {
    const v = C.$p[n];
    if (v !== undefined && v !== null) {
      if (v instanceof PyStatic) return v.f;
      if (v instanceof PyClassM) return bound(v.f, C);
      return v;
    }
    switch (n) {
      case '__name__': return C.$n;
      case '__qualname__': return C.$q || C.$n;
      case '__module__': return C.$mod || '__main__';
      case '__mro__': return tu(C.$mro);
      case '__bases__': return tu(C.$bases.length ? C.$bases : C === T.object ? [] : [T.object]);
      case '__doc__': return null;
      case '__dict__': { const d = new PyDict(); for (const k of Object.keys(C.$p)) if (!k.startsWith('$')) d.set(k, C.$p[k]); return d; }
      case '__class__': return T.type;
    }
    if (C.$static && C.$static[n] !== undefined) return C.$static[n];
    if (v === null) return null;
    throw E('AttributeError', `type object '${C.$n}' has no attribute '${n}'`);
  }
  R.clsAttr = clsAttr;
  function superAttr(s, n, asMethod) {
    const mro = s.o instanceof Inst ? s.o.$c.$mro : (typeof s.o === 'function' && s.o.$t ? s.o.$mro : typeOf(s.o).$mro);
    let i = mro.indexOf(s.c);
    for (i = i + 1; i < mro.length; i++) {
      const K = mro[i];
      if (hasOwn(K.$p, n)) {
        const v = K.$p[n];
        if (v instanceof PyStatic) return asMethod ? d1(v.f) : v.f;
        if (v instanceof PyClassM) { const c = s.o.$t ? s.o : s.o.$c; return asMethod ? function (_s, ...a) { return v.f(c, ...a); } : bound(v.f, c); }
        if (v instanceof PyProperty) return asMethod ? d1(v.g(s.o)) : v.g(s.o);
        if (typeof v === 'function' && !v.$t) { const o = s.o; return asMethod ? function (_s, ...a) { return v(o, ...a); } : bound(v, o); }
        return asMethod ? d1(v) : v;
      }
    }
    throw E('AttributeError', `'super' object has no attribute '${n}'`);
  }
  R.sup = (c, o) => { if (!c) throw E('RuntimeError', 'super(): __class__ cell not found'); return new PySuper(c, o); };
  R.nosuper = () => { throw E('RuntimeError', 'super(): no arguments'); };

  // 方法查找：返回的函数按 f(o, ...args) 调用
  R.lm = (o, n) => {
    if (o instanceof Inst) {
      const v = o[n];
      if (typeof v === 'function' && v.$py === 1 && !hasOwn(o, n)) return v;
      return lmSlow(o, n, v);
    }
    if (Array.isArray(o)) { const f = LIST_P[n]; if (f !== undefined && typeof f === 'function') return f; }
    else if (typeof o === 'string') { const f = STR_P[n]; if (f !== undefined && typeof f === 'function') return f; }
    if (o instanceof PyModule) { const v = o.d[n]; if (v !== undefined) return d1(v); }
    if (o instanceof PySuper) return superAttr(o, n, true);
    if (typeof o === 'function' && o.$t) {
      const v = o.$p[n];
      if (v instanceof PyClassM) return function (_s, ...a) { return v.f(o, ...a); };
      if (v instanceof PyStatic) return d1(v.f);
    }
    if (o !== null && o !== undefined && typeof o === 'object' && !(o instanceof PyModule)) {
      const t = typeOf(o), f = t.$p[n];
      if (typeof f === 'function' && !f.$attr) return f;
    }
    if (typeof o === 'number' || typeof o === 'boolean' || typeof o === 'bigint') { const f = T.int.$p[n]; if (typeof f === 'function' && !f.$attr) return f; }
    return d1(R.ga(o, n));
  };
  function lmSlow(o, n, v) {
    if (v === undefined) return d1(gaMissing(o, n));
    if (hasOwn(o, n)) return d1(v);
    if (v instanceof Descr) {
      if (v instanceof PyStatic) return d1(v.f);
      if (v instanceof PyClassM) { const c = o.$c; return function (_s, ...a) { return v.f(c, ...a); }; }
      if (v instanceof PyProperty) return d1(v.g(o));
    }
    if (typeof v === 'function') { if (v.$t || !(v.$py || v.$meth)) return d1(v); return v; }
    return d1(v);
  }
  R.callm = (o, n, ...a) => R.lm(o, n)(o, ...a);

  R.sa = (o, n, v) => {
    if (o instanceof Inst) {
      const s = o.$c.$sa;
      if (s !== undefined) return s(o, n, v);
      o[n] = v; return;
    }
    if (typeof o === 'function') {
      if (o.$t) { if (o.$bt) throw E('TypeError', `cannot set '${n}' attribute of immutable type '${o.$n}'`); o.$p[n] = v; return; }
      o[n] = v; return;
    }
    if (o instanceof PyModule) { o.d[n] = v; return; }
    if (o === null) throw E('AttributeError', `'NoneType' object has no attribute '${n}'`);
    throw E('AttributeError', `'${tn(o)}' object has no attribute '${n}' and no __dict__ for setting new attributes`);
  };
  function slowSet(o, n, v) {
    const C = o.$c;
    const sa = C.$p.__setattr__;
    if (typeof sa === 'function' && sa !== OBJ_SETATTR) { sa(o, n, v); return; }
    const d = C.$p[n];
    if (d instanceof PyProperty) { if (!d.s) throw E('AttributeError', `property '${n}' of '${C.$n}' object has no setter`); d.s(o, v); return; }
    o[n] = v;
  }
  objP.__setattr__ = function __setattr__(self, n, v) { const d = self.$c.$p[n]; if (d instanceof PyProperty) { if (!d.s) throw E('AttributeError', `property '${n}' of '${self.$c.$n}' object has no setter`); d.s(self, v); return null; } self[n] = v; return null; };
  const OBJ_SETATTR = objP.__setattr__;
  objP.__getattribute__ = function __getattribute__(self, n) { return R.ga(self, n); };
  objP.__repr__ = function __repr__(self) { return `<${self.$c.$mod === '__main__' || !self.$c.$mod ? '__main__.' : ''}${self.$c.$q || self.$c.$n} object at 0x${idOf(self).toString(16).padStart(12, '0')}>`; };
  objP.__str__ = function __str__(self) { return R.repr(self); };
  objP.__ne__ = function __ne__(self, o) { const r = self.__eq__(self, o); return r === NotImplemented ? r : !tr(r); };
  objP.__lt__ = objP.__le__ = objP.__gt__ = objP.__ge__ = undefined;
  objP.__format__ = function __format__(self, spec) { if (spec) throw E('TypeError', `unsupported format string passed to ${tn(self)}.__format__`); return R.str(self); };
  objP.__dir__ = function __dir__(self) { return []; };
  for (const k of ['__init__', '__hash__', '__eq__', '__setattr__', '__getattribute__', '__repr__', '__str__', '__ne__', '__format__', '__dir__']) objP[k].$meth = true;

  R.da = (o, n) => {
    if (o instanceof Inst) { if (!hasOwn(o, n)) throw E('AttributeError', `'${tn(o)}' object has no attribute '${n}'`); delete o[n]; return; }
    if (typeof o === 'function' && o.$t && !o.$bt) { if (!hasOwn(o.$p, n)) throw E('AttributeError', `type object '${o.$n}' has no attribute '${n}'`); delete o.$p[n]; return; }
    throw E('AttributeError', `'${tn(o)}' object has no attribute '${n}'`);
  };
  R.delg = (ns, n) => { if (!hasOwn(ns, n)) throw E('NameError', `name '${n}' is not defined`); delete ns[n]; };

  /* ---------- 类 ---------- */
  const isSub = R.isSub = (C, B) => C === B || (C.$mro !== undefined && C.$mro.includes(B)) || B === T.object;
  function c3(C, bases) {
    const seqs = bases.map(b => b.$mro.slice()).concat([bases.slice()]);
    const out = [C];
    for (;;) {
      const ne = seqs.filter(s => s.length);
      if (!ne.length) return out;
      let cand = null;
      for (const s of ne) { const h = s[0]; if (!ne.some(t => t.indexOf(h) > 0)) { cand = h; break; } }
      if (!cand) throw E('TypeError', 'Cannot create a consistent method resolution order (MRO)');
      out.push(cand);
      for (const s of ne) if (s[0] === cand) s.shift();
    }
  }
  const newInst = R.newInst = (C, args) => {
    if (C.$new !== undefined) return C.$new(C, args);
    const o = Object.create(C.$p);
    if (C.$exc) o.args = tu(args.filter(a => !(a instanceof KW)));
    const init = C.$p.__init__;
    if (init !== OBJ_INIT) {
      const r = init(o, ...args);
      if (r !== null && r !== undefined) throw E('TypeError', `__init__() should return None, not '${tn(r)}'`);
    } else if (args.length && !C.$exc && C.$p.__new__ === undefined) throw E('TypeError', `${C.$n}() takes no arguments`);
    return o;
  };
  R.mkClass = (name, qual, bases, ns, opts) => {
    bases = bases.length ? bases : [T.object];
    for (const b of bases) {
      if (typeof b !== 'function' || !b.$t) throw E('TypeError', `bases must be types`);
      if (b.$bt && b !== T.object && !b.$exc) throw E('TypeError', `暂不支持继承内置类型 ${b.$n}（可以把它当成员变量用）`);
      if (b.$final) throw E('TypeError', `type '${b.$n}' is not an acceptable base type`);
    }
    const base = bases[0];
    const C = function () { return newInst(C, Array.prototype.slice.call(arguments)); };
    C.$t = true; C.$n = name; C.$q = qual || name; C.$bases = bases; C.$mod = (opts && opts.mod) || '__main__';
    C.$mro = c3(C, bases);
    const p = Object.create(base.$p);
    // 多继承：每个名字按 MRO 顺序取第一个
    if (bases.length > 1) {
      const names = new Set();
      for (let i = 1; i < C.$mro.length; i++) for (const k of Object.keys(C.$mro[i].$p)) if (!k.startsWith('$')) names.add(k);
      for (const k of names) for (let i = 1; i < C.$mro.length; i++) if (hasOwn(C.$mro[i].$p, k)) { p[k] = C.$mro[i].$p[k]; break; }
    }
    for (const k of Object.keys(ns)) {
      let v = ns[k];
      if ((k === '__init_subclass__' || k === '__class_getitem__') && typeof v === 'function' && v.$py) v = new PyClassM(v);
      if (k === '__new__' && typeof v === 'function' && v.$py) v = new PyStatic(v);
      p[k] = v;
    }
    if (hasOwn(ns, '__eq__') && !hasOwn(ns, '__hash__')) p.__hash__ = null;
    p.$c = C;
    C.$p = p;
    C.$exc = !!base.$exc;
    // 有 property 或 __setattr__ 就走慢路径
    let slow = typeof p.__setattr__ === 'function' && p.__setattr__ !== OBJ_SETATTR;
    if (!slow) for (let q = p; q && q !== objP; q = Object.getPrototypeOf(q)) { for (const k of Object.keys(q)) if (q[k] instanceof PyProperty) { slow = true; break; } if (slow) break; }
    if (slow) C.$sa = slowSet;
    if (p.__new__ instanceof PyStatic) C.$new = (K, args) => { const o = p.__new__.f(K, ...args); if (o instanceof Inst && isSub(o.$c, K)) { const init = K.$p.__init__; if (init !== OBJ_INIT) init(o, ...args); } return o; };
    const isub = p.__init_subclass__;
    if (isub instanceof PyClassM) { for (const b of bases) { if (b.$p.__init_subclass__ === isub && hasOwn(ns, '__init_subclass__')) continue; } }
    return C;
  };
  R.cls = (name, qual, bases, kws, body) => {
    const ns = Object.create(null), K = { c: null };
    body(ns, K);
    const opts = {};
    for (const [k, v] of kws) { if (k === 'metaclass') continue; }
    const C = R.mkClass(name, qual, bases, ns, opts);
    K.c = C;
    return C;
  };

  /* ---------- 异常 ---------- */
  function mkExc(name, base, extra) {
    const C = R.mkClass(name, name, [base], Object.create(null), { mod: 'builtins' });
    C.$exc = true; C.$bt = true; C.$mod = 'builtins';
    T[name] = C;
    if (extra) Object.assign(C.$p, extra);
    return C;
  }
  const BE = R.mkClass('BaseException', 'BaseException', [T.object], Object.create(null), { mod: 'builtins' });
  BE.$exc = true; BE.$bt = true; BE.$mod = 'builtins'; T.BaseException = BE;
  BE.$p.__init__ = function __init__(self, ...a) { self.args = tu(a.filter(x => !(x instanceof KW))); return null; };
  BE.$p.__init__.$meth = true;
  BE.$p.__str__ = function __str__(self) { const a = self.args ? self.args.a : []; return a.length === 0 ? '' : a.length === 1 ? R.str(a[0]) : R.repr(self.args); };
  BE.$p.__repr__ = function __repr__(self) { const a = self.args ? self.args.a : []; return `${self.$c.$n}(${a.map(R.repr).join(', ')})`; };
  BE.$p.with_traceback = function with_traceback(self) { return self; };
  BE.$p.add_note = function add_note(self) { return null; };
  for (const k of ['__str__', '__repr__', 'with_traceback', 'add_note']) BE.$p[k].$meth = true;
  const tree = [
    ['SystemExit', 'BaseException'], ['KeyboardInterrupt', 'BaseException'], ['GeneratorExit', 'BaseException'],
    ['TLE', 'BaseException'], ['StopTrace', 'BaseException'],
    ['Exception', 'BaseException'], ['StopIteration', 'Exception'], ['ArithmeticError', 'Exception'],
    ['FloatingPointError', 'ArithmeticError'], ['OverflowError', 'ArithmeticError'], ['ZeroDivisionError', 'ArithmeticError'],
    ['AssertionError', 'Exception'], ['AttributeError', 'Exception'], ['BufferError', 'Exception'], ['EOFError', 'Exception'],
    ['ImportError', 'Exception'], ['ModuleNotFoundError', 'ImportError'], ['LookupError', 'Exception'], ['IndexError', 'LookupError'],
    ['KeyError', 'LookupError'], ['MemoryError', 'Exception'], ['NameError', 'Exception'], ['UnboundLocalError', 'NameError'],
    ['OSError', 'Exception'], ['FileNotFoundError', 'OSError'], ['ReferenceError', 'Exception'], ['RuntimeError', 'Exception'],
    ['NotImplementedError', 'RuntimeError'], ['RecursionError', 'RuntimeError'], ['SyntaxError', 'Exception'], ['IndentationError', 'SyntaxError'],
    ['TabError', 'IndentationError'], ['SystemError', 'Exception'], ['TypeError', 'Exception'], ['ValueError', 'Exception'],
    ['UnicodeError', 'ValueError'], ['Warning', 'Exception'], ['UserWarning', 'Warning'], ['DeprecationWarning', 'Warning'], ['RuntimeWarning', 'Warning'],
  ];
  for (const [n, b] of tree) mkExc(n, T[b]);
  T.KeyError.$p.__str__ = function __str__(self) { const a = self.args ? self.args.a : []; return a.length === 1 ? R.repr(a[0]) : BE.$p.__str__(self); };
  T.KeyError.$p.__str__.$meth = true;
  T.SyntaxError.$p.__init__ = function __init__(self, ...a) { self.args = tu(a); self.msg = a.length ? a[0] : null; self.lineno = null; self.offset = null; self.text = null; return null; };
  T.SyntaxError.$p.__init__.$meth = true;
  T.SyntaxError.$p.__str__ = function __str__(self) { return R.str(self.msg) + (self.lineno !== null ? ` (line ${self.lineno})` : ''); };
  T.SyntaxError.$p.__str__.$meth = true;
  for (const n of ['IndexError', 'KeyError', 'TypeError', 'ValueError', 'NameError', 'AttributeError', 'ZeroDivisionError', 'RecursionError', 'StopIteration', 'RuntimeError', 'AssertionError', 'OverflowError', 'MemoryError', 'NotImplementedError', 'UnboundLocalError', 'SystemError', 'ImportError', 'ModuleNotFoundError', 'TLE', 'StopTrace', 'EOFError'])
    T[n].$fast = true;

  // JS 错误 → Python 异常
  const pe = R.pe = e => {
    if (e instanceof Inst) return e;
    if (e instanceof RangeError) {
      if (/call stack/i.test(e.message)) return E('RecursionError', 'maximum recursion depth exceeded');
      if (/array length|Invalid string length|BigInt|Maximum/i.test(e.message)) return E('MemoryError', '');
    }
    if (e instanceof PySyntaxErr) { const x = E(e.kind || 'SyntaxError', e.msg); x.lineno = e.ln; x.offset = (e.col || 0) + 1; return x; }
    if (e && e.$tle) return E('TLE');
    const x = E('SystemError', '解释器内部错误：' + (e && e.message ? e.message : String(e)));
    x.$js = e;
    return x;
  };
  R.tb = (e, ln, info) => {
    if (!(e instanceof Inst)) e = pe(e);
    let t = e.$tb;
    if (t === undefined) { t = []; Object.defineProperty(e, '$tb', { value: t, enumerable: false, writable: true }); }
    t.push(info.f, ln);
    return e;
  };
  R.em = (e, t) => {
    if (t instanceof PyTuple) { for (const x of t.a) if (R.em(e, x)) return true; return false; }
    if (typeof t !== 'function' || !t.$t || !t.$exc) throw E('TypeError', 'catching classes that do not inherit from BaseException is not allowed');
    return e.$c === t || e.$c.$mro.includes(t);
  };
  R.rz = (x, cause) => {
    let e = x;
    if (typeof x === 'function' && x.$t) { if (!x.$exc) throw E('TypeError', 'exceptions must derive from BaseException'); e = newInst(x, []); }
    else if (!(x instanceof Inst) || !x.$c.$exc) return E('TypeError', 'exceptions must derive from BaseException');
    if (cause !== undefined) e.__cause__ = cause;
    if (e.$tb) e.$tb = [];
    return e;
  };
  R.noexc = () => E('RuntimeError', 'No active exception to reraise');
  R.aerr = (...m) => m.length ? E('AssertionError', m[0]) : E('AssertionError');
  R.unb = (n, free) => { throw free ? E('NameError', `cannot access free variable '${n}' where it is not associated with a value in enclosing scope`) : E('UnboundLocalError', `cannot access local variable '${n}' where it is not associated with a value`); };
  R.nerr = n => { throw E('NameError', `name '${n}' is not defined`); };

  /* ---------- 超时 / 递归 ---------- */
  R.k = 0; R.d = 0; R.dl = 1000; R.deadline = Infinity; R.onTick = null;
  const now = typeof performance !== 'undefined' ? () => performance.now() : () => Date.now();
  R.now = now;
  R.tick = () => {
    R.k = 0;
    if (now() > R.deadline) throw E('TLE');
    if (R.onTick !== null) R.onTick();
  };
  R.recur = () => { R.d--; throw E('RecursionError', 'maximum recursion depth exceeded'); };

  /* ---------- 容器构造 ---------- */
  R.mkset = a => { const s = new PySet(); for (let i = 0; i < a.length; i++) s.add(a[i]); return s; };
  // 全是常量的集合字面量：CPython 先建 frozenset 常量再整体并进去
  R.mksetc = a => { const f = new PySet(true); for (let i = 0; i < a.length; i++) f.add(a[i]); const f2 = new PySet(true); for (const v of R.sorder(f)) f2.add(v); const s = new PySet(); for (const v of R.sorder(f2)) s.add(v); s.pre = s.presz = s.m.size; return s; };
  R.mkdict = a => { const d = new PyDict(); for (let i = 0; i < a.length; i += 2) d.set(a[i], a[i + 1]); return d; };
  const UNP = R.UNP = Symbol('unpack');
  R.mkdictx = pairs => {
    const d = new PyDict();
    for (const pr of pairs) {
      if (pr[0] === UNP) {
        const v = pr[1];
        if (v instanceof PyDict) { for (const [kk, vv] of v.items()) d.set(kk, vv); continue; }
        if (v instanceof Inst && typeof v.keys === 'function') { for (const kk of listOf(R.callm(v, 'keys'))) d.set(kk, R.gi(v, kk)); continue; }
        throw E('TypeError', `'${tn(v)}' object is not a mapping`);
      }
      d.set(pr[0], pr[1]);
    }
    return d;
  };

  /* ---------- import ---------- */
  R.MODS = Object.create(null);
  R.imp = (name, top) => {
    const m = R.MODS[name];
    if (!m) throw E('ModuleNotFoundError', `No module named '${name}'`);
    const mod = typeof m === 'function' ? (R.MODS[name] = m()) : m;
    if (top && name.includes('.')) return R.imp(name.split('.')[0]);
    return mod;
  };
  R.impf = (m, n, mod) => {
    const v = m.d[n];
    if (v === undefined) {
      if (R.MODS[mod + '.' + n]) return R.imp(mod + '.' + n);
      throw E('ImportError', `cannot import name '${n}' from '${mod}' (unknown location)`);
    }
    return v;
  };
  R.impall = (G, name) => { const m = R.imp(name); for (const k of Object.keys(m.d)) if (!k.startsWith('_')) G[k] = m.d[k]; };

  R.typeOf = typeOf;
  R.T.Inst = Inst;
  R.I = Inst;
  R.LIST_P = null;
  let LIST_P = Object.create(null), STR_P = Object.create(null);
  R.setFast = (lp, sp) => { LIST_P = lp; STR_P = sp; };
  return R;
}

;
/* ===== minipy · repr / str / format ===== */
function pyFmt(R) {
  const { PyFloat, PyTuple, PyDict, PySet, PyDeque, PyRange, PyCounter, PyDefaultDict, PyOrderedDict, Inst, PyModule, PySlice, PySuper, KW, E, tn, T, DictView, PyIter, GenIt, PyGen } = R;
  const RE_NOPRINT = /[\p{Cc}\p{Cf}\p{Cs}\p{Co}\p{Cn}\p{Zl}\p{Zp}\p{Zs}]/u;

  /* ---------- 浮点数 ---------- */
  const floatRepr = R.floatRepr = x => {
    if (x !== x) return 'nan';
    if (x === Infinity) return 'inf';
    if (x === -Infinity) return '-inf';
    if (x === 0) return Object.is(x, -0) ? '-0.0' : '0.0';
    let [mant, ex] = x.toExponential().split('e');
    let e = +ex;
    const neg = mant[0] === '-'; if (neg) mant = mant.slice(1);
    const d = mant.replace('.', '');
    let s;
    if (e >= -4 && e < 16) {
      if (e >= d.length - 1) s = d + '0'.repeat(e - d.length + 1) + '.0';
      else if (e >= 0) s = d.slice(0, e + 1) + '.' + d.slice(e + 1);
      else s = '0.' + '0'.repeat(-e - 1) + d;
    } else s = d[0] + (d.length > 1 ? '.' + d.slice(1) : '') + 'e' + (e < 0 ? '-' : '+') + String(Math.abs(e)).padStart(2, '0');
    return (neg ? '-' : '') + s;
  };
  // 精确十进制展开：|x| = N / 10^frac
  const dv = new DataView(new ArrayBuffer(8));
  function exactDec(x) {
    dv.setFloat64(0, x);
    const hi = dv.getUint32(0), lo = dv.getUint32(4);
    const ef = (hi >>> 20) & 0x7ff;
    let m = (BigInt(hi & 0xfffff) << 32n) | BigInt(lo);
    let e;
    if (ef === 0) e = -1074; else { m |= 1n << 52n; e = ef - 1075; }
    if (m === 0n) return [0n, 0];
    if (e >= 0) return [m << BigInt(e), 0];
    return [m * 5n ** BigInt(-e), -e];
  }
  const halfEven = (N, d) => { const q = N / d, r = N % d, t = r * 2n; return q + (t > d || (t === d && (q & 1n)) ? 1n : 0n); };
  const fixedStr = R.fixedStr = (x, p) => {
    const neg = x < 0 || Object.is(x, -0);
    const [N, frac] = exactDec(Math.abs(x));
    let M;
    if (frac <= p) M = N * 10n ** BigInt(p - frac);
    else M = halfEven(N, 10n ** BigInt(frac - p));
    let s = M.toString();
    if (p > 0) { s = s.padStart(p + 1, '0'); s = s.slice(0, -p) + '.' + s.slice(-p); }
    return (neg ? '-' : '') + s;
  };
  // 科学计数法：返回 [符号, 尾数数字串(p+1位), 指数]
  function sciParts(x, p) {
    const neg = x < 0 || Object.is(x, -0);
    if (x === 0) return [neg, '0'.repeat(p + 1), 0];
    const [N, frac] = exactDec(Math.abs(x));
    const s = N.toString(), L = s.length, keep = p + 1;
    let exp = L - 1 - frac;
    let M = L <= keep ? N * 10n ** BigInt(keep - L) : halfEven(N, 10n ** BigInt(L - keep));
    let ms = M.toString();
    if (ms.length > keep) { exp += 1; ms = ms.slice(0, keep); }
    return [neg, ms, exp];
  }
  const expStr = (e, up) => (up ? 'E' : 'e') + (e < 0 ? '-' : '+') + String(Math.abs(e)).padStart(2, '0');
  function sciStr(x, p, up, alt) {
    const [neg, ms, e] = sciParts(x, p);
    return (neg ? '-' : '') + ms[0] + (p > 0 || alt ? '.' : '') + ms.slice(1) + expStr(e, up);
  }
  function genStr(x, P, up, alt, noneType) {
    if (P === 0) P = 1;
    if (x === 0) {
      const neg = Object.is(x, -0) ? '-' : '';
      if (noneType) return neg + '0.0';
      return neg + (alt ? '0.' + '0'.repeat(P - 1) : '0');
    }
    const [, , e] = sciParts(x, P - 1);
    let s;
    const lim = noneType ? P - 1 : P;
    if (e >= -4 && e < lim) {
      s = fixedStr(x, P - 1 - e);
      if (!alt) { if (s.includes('.')) s = s.replace(/0+$/, '').replace(/\.$/, ''); }
      if (noneType && !s.includes('.')) s += '.0';
    } else {
      s = sciStr(x, P - 1, up, alt);
      if (!alt) { const k = s.indexOf(up ? 'E' : 'e'); let m = s.slice(0, k); if (m.includes('.')) m = m.replace(/0+$/, '').replace(/\.$/, ''); s = m + s.slice(k); }
    }
    return s;
  }
  R.pyRound = (x, nd) => {
    // round(float, n)
    if (!Number.isFinite(x)) return x;
    if (nd >= 0) { if (nd > 330) return x; return Number(fixedStr(x, nd)); }
    const p = 10 ** -nd; const q = x / p;
    const f = Math.floor(q), d = q - f;
    let r = d > 0.5 ? f + 1 : d < 0.5 ? f : (f % 2 === 0 ? f : f + 1);
    return r * p;
  };

  /* ---------- repr ---------- */
  const strRepr = R.strRepr = s => {
    const q = s.includes("'") && !s.includes('"') ? '"' : "'";
    let out = q;
    for (const ch of s) {
      const c = ch.codePointAt(0);
      if (ch === '\\') out += '\\\\';
      else if (ch === q) out += '\\' + q;
      else if (ch === '\n') out += '\\n';
      else if (ch === '\r') out += '\\r';
      else if (ch === '\t') out += '\\t';
      else if (c < 0x20 || c === 0x7f) out += '\\x' + c.toString(16).padStart(2, '0');
      else if (c < 0x7f) out += ch;
      else if (ch !== ' ' && RE_NOPRINT.test(ch)) out += c <= 0xff ? '\\x' + c.toString(16).padStart(2, '0') : c <= 0xffff ? '\\u' + c.toString(16).padStart(4, '0') : '\\U' + c.toString(16).padStart(8, '0');
      else out += ch;
    }
    return out + q;
  };
  const hexId = o => '0x' + R.idOf(o).toString(16).padStart(12, '0');
  const fnRepr = f => {
    if (f.$t) return `<class '${f.$bt || f.$mod === 'builtins' ? f.$n : (f.$mod || '__main__') + '.' + (f.$q || f.$n)}'>`;
    if (f.$self !== undefined) {
      const fn = f.$func;
      if (fn.$py || fn.$i) return `<bound method ${fn.$i ? fn.$i.q : fn.name} of ${R.repr(f.$self)}>`;
      return `<built-in method ${fn.$n || fn.name} of ${tn(f.$self)} object at ${hexId(f.$self)}>`;
    }
    if (f.$i) return `<function ${f.$i.q} at ${hexId(f)}>`;
    return `<built-in function ${f.$n || f.name}>`;
  };
  function rep(v, seen) {
    switch (typeof v) {
      case 'number': case 'bigint': return String(v);
      case 'string': return strRepr(v);
      case 'boolean': return v ? 'True' : 'False';
      case 'function': return fnRepr(v);
      case 'undefined': return 'None';
    }
    if (v === null) return 'None';
    if (v instanceof PyFloat) return floatRepr(v.v);
    if (Array.isArray(v)) {
      if (seen.has(v)) return '[...]';
      seen.add(v); const s = '[' + v.map(x => rep(x, seen)).join(', ') + ']'; seen.delete(v); return s;
    }
    if (v instanceof PyTuple) {
      if (seen.has(v)) return '(...)';
      seen.add(v); const a = v.a.map(x => rep(x, seen)); seen.delete(v);
      return a.length === 1 ? '(' + a[0] + ',)' : '(' + a.join(', ') + ')';
    }
    if (v instanceof Inst) {
      const f = v.__repr__;
      if (typeof f === 'function') {
        if (seen.has(v)) return '...';
        seen.add(v);
        try { const r = f(v); if (typeof r !== 'string') throw E('TypeError', `__repr__ returned non-string (type ${tn(r)})`); return r; } finally { seen.delete(v); }
      }
      return `<${v.$c.$n} object>`;
    }
    if (v instanceof PyDict) {
      if (seen.has(v)) return '{...}';
      seen.add(v);
      try {
        const body = () => '{' + [...v.items()].map(([k, x]) => rep(k, seen) + ': ' + rep(x, seen)).join(', ') + '}';
        if (v instanceof PyCounter) {
          if (!v.m.size) return 'Counter()';
          const items = [...v.items()].map((kv, i) => [kv, i]);
          items.sort((a, b) => { try { if (R.lt(b[0][1], a[0][1])) return -1; if (R.lt(a[0][1], b[0][1])) return 1; } catch (e) {} return a[1] - b[1]; });
          return 'Counter({' + items.map(([[k, x]]) => rep(k, seen) + ': ' + rep(x, seen)).join(', ') + '})';
        }
        if (v instanceof PyDefaultDict) return `defaultdict(${v.f === null ? 'None' : rep(v.f, seen)}, ${body()})`;
        if (v instanceof PyOrderedDict) return v.m.size ? `OrderedDict(${body()})` : 'OrderedDict()';
        return body();
      } finally { seen.delete(v); }
    }
    if (v instanceof PySet) {
      const items = R.sorder(v).map(x => rep(x, seen));
      if (v.fz) return items.length ? `frozenset({${items.join(', ')}})` : 'frozenset()';
      return items.length ? '{' + items.join(', ') + '}' : 'set()';
    }
    if (v instanceof PyDeque) return `deque([${v.arr().map(x => rep(x, seen)).join(', ')}]${v.ml !== null ? ', maxlen=' + v.ml : ''})`;
    if (v instanceof PyRange) return v.step === 1 ? `range(${v.start}, ${v.stop})` : `range(${v.start}, ${v.stop}, ${v.step})`;
    if (v instanceof PySlice) return `slice(${rep(v.start, seen)}, ${rep(v.stop, seen)}, ${rep(v.step, seen)})`;
    if (v instanceof DictView) {
      const name = v.kind === 'k' ? 'dict_keys' : v.kind === 'v' ? 'dict_values' : 'dict_items';
      return `${name}([${R.listOf(v).map(x => rep(x, seen)).join(', ')}])`;
    }
    if (v instanceof PyModule) return `<module '${v.name}' (built-in)>`;
    if (v === R.NotImplemented) return 'NotImplemented';
    if (v === R.ELL) return 'Ellipsis';
    if (v instanceof PySuper) return `<super: <class '${v.c.$n}'>, <${tn(v.o)} object>>`;
    if (v instanceof PyGen) return `<generator object ${v.info ? v.info.q : '?'} at ${hexId(v)}>`;
    if (v instanceof GenIt) return `<generator object <genexpr> at ${hexId(v)}>`;
    if (v instanceof PyIter) return `<${tn(v)} object at ${hexId(v)}>`;
    if (v && v.$alias) return v.$alias;
    if (v instanceof R.PyProperty) return `<property object at ${hexId(v)}>`;
    return `<${tn(v)} object at ${hexId(v)}>`;
  }
  R.repr = v => typeof v === 'number' ? String(v) : typeof v === 'string' ? strRepr(v) : rep(v, new Set());
  R.str = v => {
    if (typeof v === 'string') return v;
    if (typeof v === 'number') return String(v);
    if (v instanceof Inst) {
      const f = v.__str__;
      if (typeof f === 'function') { const r = f(v); if (typeof r !== 'string') throw E('TypeError', `__str__ returned non-string (type ${tn(r)})`); return r; }
    }
    return R.repr(v);
  };
  R.ascii = v => R.repr(v).replace(/[^\x00-\x7f]/gu, ch => { const c = ch.codePointAt(0); return c <= 0xff ? '\\x' + c.toString(16).padStart(2, '0') : c <= 0xffff ? '\\u' + c.toString(16).padStart(4, '0') : '\\U' + c.toString(16).padStart(8, '0'); });

  /* ---------- format() ---------- */
  const SPEC = /^(?:([\s\S])?([<>=^]))?([+\- ])?(z)?(#)?(0)?(\d+)?([,_])?(?:\.(\d+))?([bcdeEfFgGnosxX%])?$/;
  function parseSpec(spec, v) {
    const m = SPEC.exec(spec);
    if (!m) throw E('ValueError', 'Invalid format specifier');
    return { fill: m[1] === undefined ? (m[2] ? ' ' : null) : m[1], align: m[2] || null, sign: m[3] || '-', z: !!m[4], alt: !!m[5], zero: !!m[6], width: m[7] ? +m[7] : 0, group: m[8] || null, prec: m[9] !== undefined ? +m[9] : null, type: m[10] || null };
  }
  function pad(s, sp, defAlign, signLen) {
    let fill = sp.fill, align = sp.align;
    if (sp.zero && !align) { fill = '0'; align = '='; }
    if (fill === null) fill = ' ';
    if (!align) align = defAlign;
    const n = [...s].length;
    if (n >= sp.width) return s;
    const k = sp.width - n;
    if (align === '<') return s + fill.repeat(k);
    if (align === '>') return fill.repeat(k) + s;
    if (align === '^') return fill.repeat(Math.floor(k / 2)) + s + fill.repeat(k - Math.floor(k / 2));
    return s.slice(0, signLen) + fill.repeat(k) + s.slice(signLen);
  }
  const group = (digits, sep, every) => {
    let out = '';
    for (let i = 0; i < digits.length; i++) { if (i && (digits.length - i) % every === 0) out += sep; out += digits[i]; }
    return out;
  };
  function fmtInt(v, sp) {
    const t = sp.type || 'd';
    if ('eEfFgG%'.includes(t)) return fmtFloat(Number(v), sp);
    if (sp.prec !== null) throw E('ValueError', 'Precision not allowed in integer format specifier');
    let b = typeof v === 'bigint' ? v : BigInt(v);
    const neg = b < 0n; if (neg) b = -b;
    let digits, prefix = '';
    switch (t) {
      case 'd': case 'n': digits = b.toString(); break;
      case 'b': digits = b.toString(2); prefix = sp.alt ? '0b' : ''; break;
      case 'o': digits = b.toString(8); prefix = sp.alt ? '0o' : ''; break;
      case 'x': digits = b.toString(16); prefix = sp.alt ? '0x' : ''; break;
      case 'X': digits = b.toString(16).toUpperCase(); prefix = sp.alt ? '0X' : ''; break;
      case 'c': {
        if (sp.sign !== '-') throw E('ValueError', "Sign not allowed with integer format specifier 'c'");
        return pad(String.fromCodePoint(Number(v)), sp, '<', 0);
      }
      default: throw E('ValueError', `Unknown format code '${t}' for object of type 'int'`);
    }
    if (sp.group) digits = group(digits, sp.group, 'bxXo'.includes(t) ? 4 : 3);
    const sign = neg ? '-' : sp.sign === '+' ? '+' : sp.sign === ' ' ? ' ' : '';
    if ((sp.zero && !sp.align) || sp.align === '=') {
      const fill = sp.align === '=' ? (sp.fill === null ? ' ' : sp.fill) : '0';
      let body = digits;
      const need = sp.width - sign.length - prefix.length;
      if (need > body.length) {
        if (fill === '0' && sp.group) { while (body.replace(new RegExp('\\' + sp.group, 'g'), '').length < need && body.length < need) { const raw = body.replace(new RegExp('\\' + sp.group, 'g'), ''); body = group('0' + raw, sp.group, 'bxXo'.includes(t) ? 4 : 3); } }
        else body = fill.repeat(need - body.length) + body;
      }
      return sign + prefix + body;
    }
    return pad(sign + prefix + digits, sp, '>', 0);
  }
  function fmtFloat(x, sp) {
    let t = sp.type, s;
    const p = sp.prec;
    const neg0 = sp.z;
    if (!Number.isFinite(x)) {
      s = x !== x ? 'nan' : x > 0 ? 'inf' : '-inf';
      if (t && 'EFG'.includes(t)) s = s.toUpperCase();
    } else switch (t) {
      case 'f': case 'F': s = fixedStr(x, p === null ? 6 : p); if (sp.alt && !s.includes('.')) s += '.'; break;
      case 'e': case 'E': s = sciStr(x, p === null ? 6 : p, t === 'E', sp.alt); break;
      case 'g': case 'G': case 'n': s = genStr(x, p === null ? 6 : p, t === 'G', sp.alt, false); break;
      case '%': s = fixedStr(x * 100, p === null ? 6 : p) + '%'; break;
      case null: s = p === null ? floatRepr(x) : genStr(x, p, false, sp.alt, true); break;
      default: throw E('ValueError', `Unknown format code '${t}' for object of type 'float'`);
    }
    if (neg0 && /^-0\.?0*(e|%|$)/.test(s.replace(/[eE].*$/, ''))) s = s.slice(1);
    let sign = '';
    if (s[0] === '-') { sign = '-'; s = s.slice(1); }
    else if (sp.sign === '+') sign = '+'; else if (sp.sign === ' ') sign = ' ';
    if (sp.group && /^\d/.test(s)) { const k = s.search(/[^\d]/); const ip = k < 0 ? s : s.slice(0, k); s = group(ip, sp.group, 3) + (k < 0 ? '' : s.slice(k)); }
    if ((sp.zero && !sp.align) || sp.align === '=') {
      const fill = sp.align === '=' ? (sp.fill === null ? ' ' : sp.fill) : '0';
      const need = sp.width - sign.length;
      if (need > s.length) s = fill.repeat(need - s.length) + s;
      return sign + s;
    }
    return pad(sign + s, sp, '>', 0);
  }
  function fmtStr(s, sp) {
    if (sp.type && sp.type !== 's') throw E('ValueError', `Unknown format code '${sp.type}' for object of type 'str'`);
    if (sp.sign !== '-' || (sp.zero && false)) throw E('ValueError', 'Sign not allowed in string format specifier');
    if (sp.align === '=') throw E('ValueError', "'=' alignment not allowed in string format specifier");
    if (sp.prec !== null) s = [...s].slice(0, sp.prec).join('');
    return pad(s, { ...sp, zero: sp.zero && !sp.align ? false : sp.zero, fill: sp.zero && !sp.align && sp.fill === null ? '0' : sp.fill, align: sp.align || null }, '<', 0);
  }
  R.format = (v, spec) => {
    spec = spec || '';
    if (v instanceof Inst) {
      const f = v.__format__;
      if (typeof f === 'function') { const r = f(v, spec); if (typeof r !== 'string') throw E('TypeError', `__format__ must return a str, not ${tn(r)}`); return r; }
    }
    if (spec === '') return R.str(v);
    if (typeof v === 'string') return fmtStr(v, parseSpec(spec));
    if (typeof v === 'boolean' || typeof v === 'number' || typeof v === 'bigint') {
      const sp = parseSpec(spec);
      return fmtInt(typeof v === 'boolean' ? +v : v, sp);
    }
    if (v instanceof PyFloat) return fmtFloat(v.v, parseSpec(spec));
    throw E('TypeError', `unsupported format string passed to ${tn(v)}.__format__`);
  };
  R.ff = (v, conv, spec) => {
    if (conv === 'r') v = R.repr(v); else if (conv === 's') v = R.str(v); else if (conv === 'a') v = R.ascii(v);
    return R.format(v, spec === null ? '' : spec);
  };

  /* ---------- % 格式化 ---------- */
  R.pformat = (fmt, args) => {
    let list, map = null, ai = 0;
    if (args instanceof PyTuple) list = args.a;
    else { list = [args]; if (args instanceof PyDict) map = args; }
    const re = /%(?:\(([^)]*)\))?([-+ #0]*)(\*|\d+)?(?:\.(\*|\d+))?[hlL]?([diouxXeEfFgGcrsa%])?/g;
    let out = '', last = 0, m, usedMap = false;
    const next = () => { if (ai >= list.length) throw E('TypeError', 'not enough arguments for format string'); return list[ai++]; };
    while ((m = re.exec(fmt))) {
      out += fmt.slice(last, m.index); last = re.lastIndex;
      const [, key, flags, w, pr, t] = m;
      if (t === undefined) throw E('ValueError', `unsupported format character '${fmt[re.lastIndex] || '?'}' (0x${(fmt.charCodeAt(re.lastIndex) || 0).toString(16)}) at index ${re.lastIndex}`);
      if (t === '%') { out += '%'; continue; }
      let width = w === '*' ? R.asIdx(next()) : w ? +w : 0;
      let prec = pr === '*' ? R.asIdx(next()) : pr !== undefined ? +pr : null;
      let v;
      if (key !== undefined) { if (!map) { if (!(args instanceof PyDict)) throw E('TypeError', 'format requires a mapping'); } v = R.gi(args, key); usedMap = true; }
      else v = next();
      const sp = { fill: ' ', align: flags.includes('-') ? '<' : '>', sign: flags.includes('+') ? '+' : flags.includes(' ') ? ' ' : '-', alt: flags.includes('#'), zero: flags.includes('0') && !flags.includes('-'), width, group: null, prec, type: null, z: false };
      let s;
      if ('diu'.includes(t)) {
        if (v instanceof PyFloat) v = Math.trunc(v.v);
        else if (!R.isInt(v)) throw E('TypeError', `%${t} format: a real number is required, not ${tn(v)}`);
        s = fmtInt(typeof v === 'boolean' ? +v : v, { ...sp, prec: null, type: 'd', align: sp.zero ? null : sp.align, fill: sp.zero ? null : ' ' });
        if (prec !== null) { const neg = s.trim().startsWith('-'); let d = s.trim().replace(/^[-+ ]/, ''); d = d.padStart(prec, '0'); s = pad((neg ? '-' : sp.sign === '+' ? '+' : '') + d, { ...sp, zero: false, fill: ' ' }, '>', 0); }
      } else if ('oxX'.includes(t)) {
        if (!R.isInt(v)) throw E('TypeError', `%${t} format: an integer is required, not ${tn(v)}`);
        s = fmtInt(typeof v === 'boolean' ? +v : v, { ...sp, prec: null, type: t, align: sp.zero ? null : sp.align, fill: sp.zero ? null : ' ' });
      } else if ('eEfFgG'.includes(t)) {
        if (!(v instanceof PyFloat) && !R.isInt(v)) throw E('TypeError', `must be real number, not ${tn(v)}`);
        s = fmtFloat(R.tofl(v), { ...sp, type: t, prec: prec === null ? 6 : prec, align: sp.zero ? null : sp.align, fill: sp.zero ? null : ' ' });
      } else if (t === 'c') {
        s = pad(typeof v === 'string' ? v : String.fromCodePoint(Number(v)), sp, '>', 0);
      } else {
        s = t === 'r' ? R.repr(v) : t === 'a' ? R.ascii(v) : R.str(v);
        if (prec !== null) s = s.slice(0, prec);
        s = pad(s, { ...sp, zero: false }, '>', 0);
      }
      out += s;
    }
    out += fmt.slice(last);
    if (!usedMap && ai < list.length && !(args instanceof PyDict)) throw E('TypeError', 'not all arguments converted during string formatting');
    return out;
  };

  /* ---------- str.format ---------- */
  R.sformat = (fmt, pos, kw) => {
    let auto = 0, mode = null;
    const getField = name => {
      const m = /^([^.[]*)(.*)$/.exec(name);
      let head = m[1], rest = m[2], v;
      if (head === '') {
        if (mode === 'manual') throw E('ValueError', 'cannot switch from manual field specification to automatic field numbering');
        mode = 'auto'; const i = auto++;
        if (i >= pos.length) throw E('IndexError', `Replacement index ${i} out of range for positional args tuple`);
        v = pos[i];
      } else if (/^\d+$/.test(head)) {
        if (mode === 'auto') throw E('ValueError', 'cannot switch from automatic field numbering to manual field specification');
        mode = 'manual'; const i = +head;
        if (i >= pos.length) throw E('IndexError', `Replacement index ${i} out of range for positional args tuple`);
        v = pos[i];
      } else {
        if (!kw || !(head in kw)) throw R.KE(head);
        v = kw[head];
      }
      const re = /\.([^.[]+)|\[([^\]]*)\]/g; let mm;
      while ((mm = re.exec(rest))) {
        if (mm[1] !== undefined) v = R.ga(v, mm[1]);
        else v = R.gi(v, /^\d+$/.test(mm[2]) ? +mm[2] : mm[2]);
      }
      return v;
    };
    const render = s => {
      let out = '', i = 0;
      while (i < s.length) {
        const c = s[i];
        if (c === '{') {
          if (s[i + 1] === '{') { out += '{'; i += 2; continue; }
          let depth = 1, j = i + 1;
          while (j < s.length && depth) { if (s[j] === '{') depth++; else if (s[j] === '}') depth--; if (depth) j++; }
          if (depth) throw E('ValueError', "expected '}' before end of string");
          const body = s.slice(i + 1, j);
          i = j + 1;
          const m = /^([^!:]*)(?:!([rsa]))?(?::([\s\S]*))?$/.exec(body);
          if (!m) throw E('ValueError', 'Invalid format string');
          let v = getField(m[1]);
          if (m[2] === 'r') v = R.repr(v); else if (m[2] === 's') v = R.str(v); else if (m[2] === 'a') v = R.ascii(v);
          out += R.format(v, m[3] ? render(m[3]) : '');
          continue;
        }
        if (c === '}') { if (s[i + 1] === '}') { out += '}'; i += 2; continue; } throw E('ValueError', "Single '}' encountered in format string"); }
        out += c; i++;
      }
      return out;
    };
    return render(fmt);
  };
}

;
/* ===== minipy · 内置函数、内置类型的方法、标准库模块 ===== */
function pyLib(R) {
  const { T, E, tn, PyFloat, PyTuple, PyDict, PyDefaultDict, PyCounter, PyOrderedDict, PySet, PyDeque, PyRange, PySlice, PyIter, ArrIt, FnIt, GenIt, PyGen, MapIt, DictView, Inst, KW, PyModule, PyProperty, PyStatic, PyClassM, PySuper, MAXS } = R;
  const F = R.F, tu = R.tu, STOP = R.S, ET = R.ET, kws = R.kws, listOf = R.listOf, iter = R.iter, tr = R.tr, eq = R.eq, lt = R.lt, cf = R.cf, isInt = R.isInt, asIdx = R.asIdx, norm = R.norm, big = R.big, hasOwn = R.hasOwn;
  const repr = v => R.repr(v), str = v => R.str(v);

  const bf = (name, fn) => { fn.$n = name; fn.$b = true; return fn; };
  const meth = (p, name, fn) => { fn.$n = name; fn.$meth = true; p[name] = fn; return fn; };
  const argn = (name, args, lo, hi) => {
    const n = args.length;
    if (n < lo || n > hi) {
      if (lo === hi) throw E('TypeError', `${name}() takes exactly ${lo === 1 ? 'one argument' : lo + ' arguments'} (${n} given)`);
      if (n < lo) throw E('TypeError', `${name} expected at least ${lo} argument${lo === 1 ? '' : 's'}, got ${n}`);
      throw E('TypeError', `${name} expected at most ${hi} argument${hi === 1 ? '' : 's'}, got ${n}`);
    }
  };
  const noKw = (name, k) => { if (k) throw E('TypeError', `${name}() takes no keyword arguments`); };
  const kget = (k, name, d) => k && k[name] !== undefined ? k[name] : d;
  const ofType = (C, check, mro) => { C.$check = check; if (mro) C.$mro = [C, ...mro]; return C; };
  const OBJ = T.object;

  /* ---------- 基本类型 ---------- */
  const parseIntStr = (s0, base) => {
    let s = s0.trim().replace(/_(?=[0-9a-zA-Z])/g, m => m);
    let neg = false;
    if (s[0] === '+' || s[0] === '-') { neg = s[0] === '-'; s = s.slice(1); }
    let b = base;
    const pre = s.slice(0, 2).toLowerCase();
    if (b === 0) { b = pre === '0x' ? 16 : pre === '0o' ? 8 : pre === '0b' ? 2 : 10; if (b !== 10) s = s.slice(2); else if (/^0+[1-9]/.test(s)) b = -1; }
    else if ((b === 16 && pre === '0x') || (b === 8 && pre === '0o') || (b === 2 && pre === '0b')) s = s.slice(2);
    const ok = b >= 2 && b <= 36 && s.length && !/^_|_$|__/.test(s) && [...s.replace(/_/g, '')].every(ch => { const d = parseInt(ch, 36); return !isNaN(d) && d < b; });
    if (!ok) throw E('ValueError', `invalid literal for int() with base ${base}: ${repr(s0)}`);
    s = s.replace(/_/g, '');
    let v;
    if (b === 10) v = BigInt(s);
    else { v = 0n; const B = BigInt(b); for (const ch of s) v = v * B + BigInt(parseInt(ch, 36)); }
    return norm(neg ? -v : v);
  };
  R.parseIntStr = parseIntStr;
  const floatToInt = x => {
    if (x !== x) throw E('ValueError', 'cannot convert float NaN to integer');
    if (!Number.isFinite(x)) throw E('OverflowError', 'cannot convert float infinity to integer');
    const t = Math.trunc(x);
    return Math.abs(t) <= MAXS ? t || 0 : BigInt(t);
  };
  R.floatToInt = floatToInt;
  T.int = R.mkType('int', Object.create(null), { call: function int(...a) {
    const [p, k] = kws(a);
    if (k) { if (k.base !== undefined) p[1] = k.base; if (k.x !== undefined) p.unshift(k.x); }
    if (!p.length) return 0;
    const x = p[0];
    if (p.length > 1) { if (typeof x !== 'string') throw E('TypeError', "int() can't convert non-string with explicit base"); const b = asIdx(p[1]); if (b !== 0 && (b < 2 || b > 36)) throw E('ValueError', 'int() base must be >= 2 and <= 36, or 0'); return parseIntStr(x, b); }
    if (typeof x === 'number' || typeof x === 'bigint') return x;
    if (typeof x === 'boolean') return +x;
    if (x instanceof PyFloat) return floatToInt(x.v);
    if (typeof x === 'string') return parseIntStr(x, 10);
    if (x instanceof Inst) { for (const n of ['__int__', '__index__', '__trunc__']) if (typeof x[n] === 'function') return x[n](x); }
    throw E('TypeError', `int() argument must be a string, a bytes-like object or a real number, not '${tn(x)}'`);
  } });
  ofType(T.int, isInt, [OBJ]);
  T.bool = R.mkType('bool', Object.create(T.int.$p), { call: function bool(x) { return arguments.length ? tr(x) : false; } });
  ofType(T.bool, x => typeof x === 'boolean', [T.int, OBJ]);
  T.bool.$final = true;
  const parseFloat2 = s0 => {
    const s = s0.trim().toLowerCase().replace(/_(?=\d)/g, '');
    if (/^[+-]?(inf|infinity)$/.test(s)) return s[0] === '-' ? -Infinity : Infinity;
    if (/^[+-]?nan$/.test(s)) return NaN;
    if (/^[+-]?((\d+\.?\d*)|(\.\d+))(e[+-]?\d+)?$/.test(s)) return Number(s);
    throw E('ValueError', `could not convert string to float: ${repr(s0)}`);
  };
  T.float = R.mkType('float', Object.create(null), { call: function float(x) {
    if (!arguments.length) return F(0);
    if (x instanceof PyFloat) return x;
    if (typeof x === 'number' || typeof x === 'boolean' || typeof x === 'bigint') return F(R.tofl(x));
    if (typeof x === 'string') return F(parseFloat2(x));
    if (x instanceof Inst) { if (typeof x.__float__ === 'function') return x.__float__(x); if (typeof x.__index__ === 'function') return F(Number(x.__index__(x))); }
    throw E('TypeError', `float() argument must be a string or a real number, not '${tn(x)}'`);
  } });
  ofType(T.float, x => x instanceof PyFloat, [OBJ]);
  PyFloat.prototype.$type = T.float;
  T.str = R.mkType('str', Object.create(null), { call: function str_(...a) {
    const [p] = kws(a);
    if (p.length > 3) throw E('TypeError', `str expected at most 3 arguments, got ${p.length}`);
    return p.length ? str(p[0]) : '';
  } });
  ofType(T.str, x => typeof x === 'string', [OBJ]);
  T.list = R.mkType('list', Object.create(null), { call: function list(x) { if (arguments.length > 1) throw E('TypeError', `list expected at most 1 argument, got ${arguments.length}`); return arguments.length ? listOf(x) : []; } });
  ofType(T.list, Array.isArray, [OBJ]);
  T.tuple = R.mkType('tuple', Object.create(null), { call: function tuple(x) { if (!arguments.length) return ET; if (x instanceof PyTuple) return x; return tu(listOf(x)); } });
  ofType(T.tuple, x => x instanceof PyTuple, [OBJ]);
  PyTuple.prototype.$type = T.tuple;
  const dictInit = (d, a, isCounter) => {
    const [p, k] = kws(a);
    if (p.length > 1) throw E('TypeError', `dict expected at most 1 argument, got ${p.length}`);
    if (p.length) {
      const src = p[0];
      if (isCounter) counterAdd(d, src, 1);
      else if (src instanceof PyDict) { for (const [kk, vv] of src.items()) d.set(kk, vv); }
      else if (src instanceof Inst && typeof src.keys === 'function') { for (const kk of listOf(R.callm(src, 'keys'))) d.set(kk, R.gi(src, kk)); }
      else {
        const it = iter(src); let i = 0;
        for (let x; (x = it.nx()) !== STOP; i++) {
          let pr;
          try { pr = R.unpack(x, 2); } catch (e) {
            if (e instanceof Inst && e.$c === T.TypeError) throw E('TypeError', `cannot convert dictionary update sequence element #${i} to a sequence`);
            if (e instanceof Inst && e.$c === T.ValueError) throw E('ValueError', `dictionary update sequence element #${i} has length ${R.len(x)}; 2 is required`);
            throw e;
          }
          d.set(pr[0], pr[1]);
        }
      }
    }
    if (k) for (const kk of Object.keys(k)) { if (isCounter) d.set(kk, R.add(d.get(kk) ?? 0, k[kk])); else d.set(kk, k[kk]); }
    return d;
  };
  T.dict = R.mkType('dict', Object.create(null), { call: function dict(...a) { return dictInit(new PyDict(), a); } });
  ofType(T.dict, x => x instanceof PyDict, [OBJ]);
  PyDict.prototype.$type = T.dict;
  const exactDict = d => d instanceof PyDict && d.constructor === PyDict;
  // 把 src 的元素并进 s：集合 / 纯 dict 走 CPython 的“先预扩容再插入”
  const mergeInto = (s, src) => {
    if (src instanceof PySet) {
      if (!s.m.size && !s.marks) { for (const v of R.sorder(src)) s.add(v); s.pre = s.presz = s.m.size; return; }
      (s.marks || (s.marks = [])).push([s.m.size, src.m.size]); for (const v of R.sorder(src)) s.add(v); return;
    }
    if (exactDict(src)) {
      if (!s.m.size && !s.marks) { for (const k of src.keys()) s.add(k); s.pre = s.presz = s.m.size; return; }
      (s.marks || (s.marks = [])).push([s.m.size, src.m.size]); for (const k of src.keys()) s.add(k); return;
    }
    const x = iter(src); for (let v; (v = x.nx()) !== STOP;) s.add(v);
  };
  const setOf = (it, fz) => { const s = new PySet(fz); mergeInto(s, it); return s; };
  R.setOf = setOf;
  T.set = R.mkType('set', Object.create(null), { call: function set(x) { if (arguments.length > 1) throw E('TypeError', `set expected at most 1 argument, got ${arguments.length}`); return arguments.length ? setOf(x) : new PySet(); } });
  ofType(T.set, x => x instanceof PySet && !x.fz, [OBJ]);
  T.frozenset = R.mkType('frozenset', Object.create(null), { call: function frozenset(x) { return arguments.length ? setOf(x, true) : new PySet(true); } });
  ofType(T.frozenset, x => x instanceof PySet && x.fz, [OBJ]);
  Object.defineProperty(PySet.prototype, '$type', { get() { return this.fz ? T.frozenset : T.set; } });
  T.NoneType = R.mkType('NoneType', Object.create(null), { call: function NoneType() { return null; } });
  ofType(T.NoneType, x => x === null, [OBJ]);
  T.type = R.mkType('type', Object.create(null), { call: function type(...a) {
    const [p] = kws(a);
    if (p.length === 1) return R.typeOf(p[0]);
    if (p.length === 3) {
      const ns = Object.create(null);
      for (const [k, v] of p[2].items()) ns[k] = v;
      return R.mkClass(p[0], p[0], p[1].a, ns);
    }
    throw E('TypeError', 'type() takes 1 or 3 arguments');
  } });
  ofType(T.type, x => typeof x === 'function' && !!x.$t, [OBJ]);
  T.function = R.mkType('function'); ofType(T.function, x => typeof x === 'function' && !x.$t && !!x.$py && x.$self === undefined, [OBJ]);
  T.builtin_function_or_method = R.mkType('builtin_function_or_method'); ofType(T.builtin_function_or_method, x => typeof x === 'function' && !x.$t && !x.$py, [OBJ]);
  T.method = R.mkType('method'); ofType(T.method, x => typeof x === 'function' && x.$self !== undefined, [OBJ]);
  T.range = R.mkType('range', Object.create(null), { call: function range(...a) {
    const [p, k] = kws(a);
    noKw('range', k);
    if (!p.length) throw E('TypeError', 'range expected at least 1 argument, got 0');
    if (p.length > 3) throw E('TypeError', `range expected at most 3 arguments, got ${p.length}`);
    const n = p.map(x => asIdx(x));
    if (n.length === 1) return new PyRange(0, n[0], 1);
    if (n[2] === 0) throw E('ValueError', 'range() arg 3 must not be zero');
    return new PyRange(n[0], n[1], n.length > 2 ? n[2] : 1);
  } });
  ofType(T.range, x => x instanceof PyRange, [OBJ]);
  PyRange.prototype.$type = T.range;
  T.slice = R.mkType('slice', Object.create(null), { call: function slice(...a) { const p = a.length === 1 ? [null, a[0], null] : [a[0], a[1], a.length > 2 ? a[2] : null]; return new PySlice(...p); } });
  ofType(T.slice, x => x instanceof PySlice, [OBJ]);
  PySlice.prototype.$type = T.slice;
  T.module = R.mkType('module'); ofType(T.module, x => x instanceof PyModule, [OBJ]); PyModule.prototype.$type = T.module;
  T.property = R.mkType('property', Object.create(null), { call: function property(...a) { const [p, k] = kws(a); return new PyProperty(p[0] ?? kget(k, 'fget', null), p[1] ?? kget(k, 'fset', null), p[2] ?? kget(k, 'fdel', null)); } });
  ofType(T.property, x => x instanceof PyProperty, [OBJ]); PyProperty.prototype.$type = T.property;
  meth(T.property.$p, 'setter', (self, f) => new PyProperty(self.g, f, self.d));
  meth(T.property.$p, 'getter', (self, f) => new PyProperty(f, self.s, self.d));
  meth(T.property.$p, 'deleter', (self, f) => new PyProperty(self.g, self.s, f));
  T.staticmethod = R.mkType('staticmethod', Object.create(null), { call: function staticmethod(f) { return new PyStatic(f); } });
  ofType(T.staticmethod, x => x instanceof PyStatic, [OBJ]); PyStatic.prototype.$type = T.staticmethod;
  T.classmethod = R.mkType('classmethod', Object.create(null), { call: function classmethod(f) { return new PyClassM(f); } });
  ofType(T.classmethod, x => x instanceof PyClassM, [OBJ]); PyClassM.prototype.$type = T.classmethod;
  T.super = R.mkType('super', Object.create(null), { call: function super_(c, o) { if (arguments.length < 2) throw E('RuntimeError', 'super(): no arguments'); return new PySuper(c, o); } });
  PySuper.prototype.$type = T.super;
  T.object.$check = () => true;
  T.NotImplementedType = R.mkType('NotImplementedType'); R.NotImplemented.$type = T.NotImplementedType;
  T.ellipsis = R.mkType('ellipsis'); R.ELL.$type = T.ellipsis;
  for (const C of Object.values(T)) if (typeof C === 'function' && C.$t && C.$exc) C.$check = undefined;

  /* ---------- 迭代器类型 ---------- */
  const itType = (name, cls) => { const C = R.mkType(name); ofType(C, x => x instanceof cls, [OBJ]); cls.prototype.$type = C; return C; };
  itType('list_iterator', ArrIt); itType('range_iterator', R.RangeIt); itType('str_ascii_iterator', R.StrIt);
  itType('dict_keyiterator', MapIt); itType('_collections._deque_iterator', R.DequeIt); itType('callable_iterator', FnIt); itType('iterator', R.InstIt);
  T.generator = itType('generator', GenIt);
  class EnumIt extends PyIter { constructor(it, s) { super(); this.it = it; this.i = s; } nx() { const v = this.it.nx(); if (v === STOP) return STOP; const r = new PyTuple([this.i, v]); this.i = typeof this.i === 'number' && this.i < MAXS ? this.i + 1 : R.add(this.i, 1); return r; } }
  class ZipIt extends PyIter {
    constructor(its, strict) { super(); this.its = its; this.strict = strict; }
    nx() {
      const its = this.its; if (!its.length) return STOP;
      const out = new Array(its.length);
      for (let i = 0; i < its.length; i++) {
        const v = its[i].nx();
        if (v === STOP) {
          if (this.strict) { if (i > 0) throw E('ValueError', `zip() argument ${i + 1} is shorter than argument${i > 1 ? 's 1-' + i : ' 1'}`); for (let j = 1; j < its.length; j++) if (its[j].nx() !== STOP) throw E('ValueError', `zip() argument ${j + 1} is longer than argument${j > 1 ? 's 1-' + j : ' 1'}`); }
          this.its = []; return STOP;
        }
        out[i] = v;
      }
      return new PyTuple(out);
    }
  }
  class MapIt2 extends PyIter {
    constructor(f, its) { super(); this.f = f; this.its = its; }
    nx() {
      if (this.its.length === 1) { const v = this.its[0].nx(); return v === STOP ? STOP : this.f(v); }
      const a = [];
      for (const it of this.its) { const v = it.nx(); if (v === STOP) return STOP; a.push(v); }
      return this.f(...a);
    }
  }
  class FilterIt extends PyIter { constructor(f, it, neg) { super(); this.f = f; this.it = it; this.neg = neg; } nx() { for (;;) { const v = this.it.nx(); if (v === STOP) return STOP; const ok = this.f === null ? tr(v) : tr(this.f(v)); if (ok !== this.neg) return v; } } }
  class RevIt extends PyIter { constructor(get, n) { super(); this.get = get; this.i = n - 1; } nx() { if (this.i < 0) return STOP; return this.get(this.i--); } }
  T.enumerate = R.mkType('enumerate', Object.create(null), { call: function enumerate(...a) { const [p, k] = kws(a); const it = p.length ? p[0] : kget(k, 'iterable'); if (it === undefined) throw E('TypeError', "enumerate() missing required argument 'iterable'"); return new EnumIt(iter(it), p.length > 1 ? p[1] : kget(k, 'start', 0)); } });
  ofType(T.enumerate, x => x instanceof EnumIt, [OBJ]); EnumIt.prototype.$type = T.enumerate;
  T.zip = R.mkType('zip', Object.create(null), { call: function zip(...a) { const [p, k] = kws(a); return new ZipIt(p.map(x => iter(x)), tr(kget(k, 'strict', false))); } });
  ofType(T.zip, x => x instanceof ZipIt, [OBJ]); ZipIt.prototype.$type = T.zip;
  T.map = R.mkType('map', Object.create(null), { call: function map(f, ...its) { if (!its.length) throw E('TypeError', 'map() must have at least two arguments.'); const its2 = its.map(x => iter(x)); let g = null; return new MapIt2(function () { if (g === null) g = cf(f); return g.apply(null, arguments); }, its2); } });
  ofType(T.map, x => x instanceof MapIt2, [OBJ]); MapIt2.prototype.$type = T.map;
  T.filter = R.mkType('filter', Object.create(null), { call: function filter(f, it) { return new FilterIt(f === null ? null : cf(f), iter(it), false); } });
  ofType(T.filter, x => x instanceof FilterIt && !x.neg, [OBJ]); FilterIt.prototype.$type = T.filter;
  const reversedOf = x => {
    if (Array.isArray(x)) return new RevIt(i => x[i], x.length);
    if (typeof x === 'string') return new RevIt(i => x[i], x.length);
    if (x instanceof PyTuple) return new RevIt(i => x.a[i], x.a.length);
    if (x instanceof PyRange) return new RevIt(i => x.start + i * x.step, x.len);
    if (x instanceof PyDeque) { const a = x.arr(); return new RevIt(i => a[i], a.length); }
    if (x instanceof PyDict) { const a = listOf(x); return new RevIt(i => a[i], a.length); }
    if (x instanceof DictView) { const a = listOf(x); return new RevIt(i => a[i], a.length); }
    if (x instanceof Inst) {
      if (typeof x.__reversed__ === 'function') return iter(x.__reversed__(x));
      if (typeof x.__len__ === 'function' && typeof x.__getitem__ === 'function') return new RevIt(i => x.__getitem__(x, i), R.len(x));
    }
    throw E('TypeError', `'${tn(x)}' object is not reversible`);
  };
  T.reversed = R.mkType('reversed', Object.create(null), { call: function reversed(x) { return reversedOf(x); } });
  ofType(T.reversed, x => x instanceof RevIt, [OBJ]); RevIt.prototype.$type = T.reversed;
  Object.assign(R, { EnumIt, ZipIt, MapIt2, FilterIt, RevIt });

  // 迭代器通用方法
  const itP = Object.create(null);
  meth(itP, '__next__', self => { const v = self.nx(); if (v === STOP) throw E('StopIteration'); return v; });
  meth(itP, '__iter__', self => self);
  for (const C of [T.list_iterator, T.range_iterator, T.str_ascii_iterator, T.dict_keyiterator, T['_collections._deque_iterator'], T.iterator, T.callable_iterator, T.generator, T.enumerate, T.zip, T.map, T.filter, T.reversed]) if (C) Object.assign(C.$p, itP);
  meth(T.generator.$p, 'send', (self, v) => { if (self.done) throw E('StopIteration'); const r = self.g.next(v); if (r.done) { self.done = true; const e = E('StopIteration', ...(r.value !== null && r.value !== undefined ? [r.value] : [])); throw e; } return r.value; });
  meth(T.generator.$p, 'close', self => { if (!self.done) { self.done = true; try { self.g.return(null); } catch (e) {} } return null; });
  meth(T.generator.$p, 'throw', (self, e) => { const r = self.g.throw(R.rz(e)); if (r.done) { self.done = true; throw E('StopIteration'); } return r.value; });

  /* ---------- 排序 ---------- */
  const cmp3 = (a, b) => lt(a, b) ? -1 : lt(b, a) ? 1 : 0;
  const sortArr = (arr, key, rev) => {
    const n = arr.length;
    if (n < 2) return arr;
    let keys = arr;
    if (key !== null && key !== undefined) { const f = cf(key); keys = new Array(n); for (let i = 0; i < n; i++) keys[i] = f(arr[i]); }
    let allNum = true, allStr = true;
    for (let i = 0; i < n; i++) { const t = typeof keys[i]; if (t !== 'number') allNum = false; if (t !== 'string') allStr = false; if (!allNum && !allStr) break; }
    const cmp = allNum ? (a, b) => a - b : allStr ? (a, b) => a < b ? -1 : a > b ? 1 : 0 : cmp3;
    if (keys === arr && !rev) { arr.sort(cmp); return arr; }
    const idx = new Array(n); for (let i = 0; i < n; i++) idx[i] = i;
    if (rev) idx.sort((i, j) => cmp(keys[j], keys[i])); else idx.sort((i, j) => cmp(keys[i], keys[j]));
    const out = idx.map(i => arr[i]);
    for (let i = 0; i < n; i++) arr[i] = out[i];
    return arr;
  };
  R.sortArr = sortArr;

  /* ---------- list 方法 ---------- */
  const LP = T.list.$p;
  meth(LP, 'append', function append(self, x) { if (arguments.length !== 2) throw E('TypeError', `list.append() takes exactly one argument (${arguments.length - 1} given)`); self.push(x); return null; });
  meth(LP, 'extend', function extend(self, it) { if (arguments.length !== 2) throw E('TypeError', `list.extend() takes exactly one argument (${arguments.length - 1} given)`); const a = Array.isArray(it) ? it.slice() : listOf(it); for (let i = 0; i < a.length; i++) self.push(a[i]); return null; });
  meth(LP, 'insert', function insert(self, i, x) {
    if (arguments.length !== 3) throw E('TypeError', `insert expected 2 arguments, got ${arguments.length - 1}`);
    let k = asIdx(i); const n = self.length; if (k < 0) { k += n; if (k < 0) k = 0; } else if (k > n) k = n;
    if (k === n) self.push(x); else if (k === 0) self.unshift(x); else self.splice(k, 0, x);
    return null;
  });
  meth(LP, 'pop', function pop(self, i) {
    if (!self.length) throw E('IndexError', 'pop from empty list');
    if (arguments.length < 2) return self.pop();
    let k = asIdx(i); if (k < 0) k += self.length;
    if (k < 0 || k >= self.length) throw E('IndexError', 'pop index out of range');
    if (k === self.length - 1) return self.pop();
    if (k === 0) return self.shift();
    return self.splice(k, 1)[0];
  });
  meth(LP, 'remove', function remove(self, x) { for (let i = 0; i < self.length; i++) { const y = self[i]; if (y === x || eq(y, x)) { self.splice(i, 1); return null; } } throw E('ValueError', 'list.remove(x): x not in list'); });
  meth(LP, 'index', function index(self, x, s, e) {
    const n = self.length;
    let a = s === undefined ? 0 : asIdx(s), b = e === undefined ? n : asIdx(e);
    if (a < 0) a = Math.max(0, a + n); if (b < 0) b = Math.max(0, b + n); if (b > n) b = n;
    for (let i = a; i < b; i++) { const y = self[i]; if (y === x || eq(y, x)) return i; }
    throw E('ValueError', `${repr(x)} is not in list`);
  });
  meth(LP, 'count', function count(self, x) { let c = 0; for (const y of self) if (y === x || eq(y, x)) c++; return c; });
  meth(LP, 'sort', function sort(self, ...a) {
    const [p, k] = kws(a);
    if (p.length) throw E('TypeError', 'sort() takes no positional arguments');
    sortArr(self, kget(k, 'key', null), tr(kget(k, 'reverse', false)));
    return null;
  });
  meth(LP, 'reverse', self => { self.reverse(); return null; });
  meth(LP, 'copy', self => self.slice());
  meth(LP, 'clear', self => { self.length = 0; return null; });
  meth(LP, '__len__', self => self.length);
  meth(LP, '__getitem__', (self, i) => R.gi(self, i));
  meth(LP, '__setitem__', (self, i, v) => { R.si(self, i, v); return null; });
  meth(LP, '__contains__', (self, x) => R.inn(x, self));
  meth(LP, '__iter__', self => iter(self));
  meth(LP, '__add__', (self, o) => Array.isArray(o) ? self.concat(o) : R.NotImplemented);
  meth(LP, '__mul__', (self, n) => R.mul(self, n));
  meth(LP, '__eq__', (self, o) => eq(self, o));
  meth(LP, '__lt__', (self, o) => lt(self, o));
  meth(LP, '__reversed__', self => reversedOf(self));

  /* ---------- tuple 方法 ---------- */
  const TP = T.tuple.$p;
  meth(TP, 'count', (self, x) => { let c = 0; for (const y of self.a) if (y === x || eq(y, x)) c++; return c; });
  meth(TP, 'index', (self, x) => { for (let i = 0; i < self.a.length; i++) if (self.a[i] === x || eq(self.a[i], x)) return i; throw E('ValueError', 'tuple.index(x): x not in tuple'); });
  meth(TP, '__len__', self => self.a.length);
  meth(TP, '__getitem__', (self, i) => R.gi(self, i));
  meth(TP, '__iter__', self => iter(self));
  meth(TP, '__contains__', (self, x) => R.inn(x, self));

  /* ---------- str 方法 ---------- */
  const SP = T.str.$p;
  const WS = /[\s\u001c-\u001f\u0085]/;
  const needStr = (x, name) => { if (typeof x !== 'string') throw E('TypeError', `must be str, not ${tn(x)}`); return x; };
  const sub = (s, a, b) => { const n = s.length; let i = a === undefined || a === null ? 0 : asIdx(a), j = b === undefined || b === null ? n : asIdx(b); if (i < 0) i = Math.max(0, i + n); if (j < 0) j = Math.max(0, j + n); if (j > n) j = n; return [i, j]; };
  const splitWs = (s, max) => {
    const out = []; let i = 0, n = s.length;
    while (i < n && WS.test(s[i])) i++;
    while (i < n) {
      if (max >= 0 && out.length === max) { let e = n; while (e > i && WS.test(s[e - 1])) e--; out.push(s.slice(i, e)); return out; }
      let j = i; while (j < n && !WS.test(s[j])) j++;
      out.push(s.slice(i, j)); i = j;
      while (i < n && WS.test(s[i])) i++;
    }
    return out;
  };
  meth(SP, 'split', function split(self, ...a) {
    const [p, k] = kws(a);
    const sep = p.length ? p[0] : kget(k, 'sep', null), max = p.length > 1 ? asIdx(p[1]) : asIdx(kget(k, 'maxsplit', -1));
    if (sep === null) return splitWs(self, max);
    needStr(sep);
    if (sep === '') throw E('ValueError', 'empty separator');
    if (max < 0) return self.split(sep);
    const out = []; let i = 0;
    while (out.length < max) { const j = self.indexOf(sep, i); if (j < 0) break; out.push(self.slice(i, j)); i = j + sep.length; }
    out.push(self.slice(i)); return out;
  });
  meth(SP, 'rsplit', function rsplit(self, ...a) {
    const [p, k] = kws(a);
    const sep = p.length ? p[0] : kget(k, 'sep', null), max = p.length > 1 ? asIdx(p[1]) : asIdx(kget(k, 'maxsplit', -1));
    if (max < 0) return SP.split(self, sep);
    if (sep === null) {
      const out = []; let e = self.length;
      while (e > 0 && WS.test(self[e - 1])) e--;
      while (e > 0) {
        if (out.length === max) { let s = 0; while (s < e && WS.test(self[s])) s++; out.unshift(self.slice(s, e)); return out; }
        let j = e; while (j > 0 && !WS.test(self[j - 1])) j--;
        out.unshift(self.slice(j, e)); e = j;
        while (e > 0 && WS.test(self[e - 1])) e--;
      }
      return out;
    }
    if (sep === '') throw E('ValueError', 'empty separator');
    const out = []; let e = self.length;
    while (out.length < max) { const j = self.lastIndexOf(sep, e - sep.length); if (j < 0 || e - sep.length < 0) break; out.unshift(self.slice(j + sep.length, e)); e = j; }
    out.unshift(self.slice(0, e)); return out;
  });
  meth(SP, 'splitlines', (self, ke) => { const out = []; const re = /(\r\n|[\n\r\v\f\x1c\x1d\x1e\x85\u2028\u2029])/g; let last = 0, m; while ((m = re.exec(self))) { out.push(self.slice(last, ke && tr(ke) ? re.lastIndex : m.index)); last = re.lastIndex; } if (last < self.length) out.push(self.slice(last)); return out; });
  meth(SP, 'join', (self, it) => {
    const a = Array.isArray(it) ? it : listOf(it);
    for (let i = 0; i < a.length; i++) if (typeof a[i] !== 'string') throw E('TypeError', `sequence item ${i}: expected str instance, ${tn(a[i])} found`);
    return a.join(self);
  });
  const stripChars = (s, chars, l, r) => {
    let i = 0, j = s.length;
    const isS = chars === undefined || chars === null ? c => WS.test(c) : c => chars.includes(c);
    if (l) while (i < j && isS(s[i])) i++;
    if (r) while (j > i && isS(s[j - 1])) j--;
    return s.slice(i, j);
  };
  meth(SP, 'strip', (self, c) => stripChars(self, c, true, true));
  meth(SP, 'lstrip', (self, c) => stripChars(self, c, true, false));
  meth(SP, 'rstrip', (self, c) => stripChars(self, c, false, true));
  meth(SP, 'replace', function replace(self, old, nw, cnt) {
    needStr(old); needStr(nw);
    const n = cnt === undefined ? -1 : asIdx(cnt);
    if (old === '') { const chars = self.split(''); let out = '', k = 0; for (let i = 0; i <= chars.length; i++) { if (n < 0 || k < n) { out += nw; k++; } if (i < chars.length) out += chars[i]; } return out; }
    if (n < 0) return self.split(old).join(nw);
    let out = '', i = 0, k = 0;
    while (k < n) { const j = self.indexOf(old, i); if (j < 0) break; out += self.slice(i, j) + nw; i = j + old.length; k++; }
    return out + self.slice(i);
  });
  meth(SP, 'find', (self, x, a, b) => { needStr(x); const [i, j] = sub(self, a, b); if (j - i < x.length) return -1; const k = self.slice(0, j).indexOf(x, i); return k; });
  meth(SP, 'rfind', (self, x, a, b) => { needStr(x); const [i, j] = sub(self, a, b); const k = self.slice(0, j).lastIndexOf(x); return k >= i ? k : -1; });
  meth(SP, 'index', (self, x, a, b) => { const k = SP.find(self, x, a, b); if (k < 0) throw E('ValueError', 'substring not found'); return k; });
  meth(SP, 'rindex', (self, x, a, b) => { const k = SP.rfind(self, x, a, b); if (k < 0) throw E('ValueError', 'substring not found'); return k; });
  meth(SP, 'count', (self, x, a, b) => { needStr(x); const [i, j] = sub(self, a, b); const s = self.slice(i, j); if (x === '') return s.length + 1; let c = 0, k = 0; for (;;) { const f = s.indexOf(x, k); if (f < 0) break; c++; k = f + x.length; } return c; });
  const affix = (self, x, a, b, fn) => {
    const [i, j] = sub(self, a, b); const s = self.slice(i, j);
    if (x instanceof PyTuple) return x.a.some(y => fn(s, needStr(y)));
    if (typeof x !== 'string') throw E('TypeError', `${fn === startsW ? 'startswith' : 'endswith'} first arg must be str or a tuple of str, not ${tn(x)}`);
    if (i > self.length) return false;
    return fn(s, x);
  };
  const startsW = (s, x) => s.startsWith(x), endsW = (s, x) => s.endsWith(x);
  meth(SP, 'startswith', (self, x, a, b) => affix(self, x, a, b, startsW));
  meth(SP, 'endswith', (self, x, a, b) => affix(self, x, a, b, endsW));
  const RX = { digit: /^[\p{Nd}²³¹⁰-⁹₀-₉]+$/u, decimal: /^\p{Nd}+$/u, numeric: /^[\p{Nd}\p{Nl}\p{No}〇一二三四五六七八九十百千万]+$/u, alpha: /^[\p{L}\p{Nl}]+$/u, space: /^[\s\u001c-\u001f\u0085]+$/u };
  meth(SP, 'isdigit', self => RX.digit.test(self));
  meth(SP, 'isdecimal', self => RX.decimal.test(self));
  meth(SP, 'isnumeric', self => RX.numeric.test(self));
  meth(SP, 'isalpha', self => /^[\p{L}]+$/u.test(self));
  meth(SP, 'isalnum', self => self.length > 0 && [...self].every(c => /[\p{L}\p{Nd}\p{Nl}\p{No}]/u.test(c)));
  meth(SP, 'isspace', self => RX.space.test(self));
  meth(SP, 'isupper', self => /\p{Lu}|\p{Lt}/u.test(self) && !/\p{Ll}/u.test(self));
  meth(SP, 'islower', self => /\p{Ll}/u.test(self) && !/\p{Lu}|\p{Lt}/u.test(self));
  meth(SP, 'isascii', self => /^[\x00-\x7f]*$/.test(self));
  meth(SP, 'isidentifier', self => /^[\p{L}\p{Nl}_][\p{L}\p{Nl}\p{Mn}\p{Mc}\p{Nd}\p{Pc}_]*$/u.test(self));
  meth(SP, 'isprintable', self => { for (const c of self) if (c !== ' ' && /[\p{Cc}\p{Cf}\p{Cs}\p{Co}\p{Cn}\p{Zl}\p{Zp}\p{Zs}]/u.test(c)) return false; return true; });
  meth(SP, 'istitle', self => { let prev = false, any = false; for (const c of self) { const up = /\p{Lu}|\p{Lt}/u.test(c), low = /\p{Ll}/u.test(c); if (up) { if (prev) return false; prev = true; any = true; } else if (low) { if (!prev) return false; prev = true; any = true; } else prev = false; } return any; });
  meth(SP, 'upper', self => self.toUpperCase());
  meth(SP, 'lower', self => self.toLowerCase());
  meth(SP, 'casefold', self => self.toLowerCase());
  meth(SP, 'swapcase', self => [...self].map(c => c === c.toUpperCase() ? c.toLowerCase() : c.toUpperCase()).join(''));
  meth(SP, 'capitalize', self => self ? self[0].toUpperCase() + self.slice(1).toLowerCase() : '');
  meth(SP, 'title', self => { let out = '', prev = false; for (const c of self) { const cased = c.toLowerCase() !== c.toUpperCase(); out += cased ? (prev ? c.toLowerCase() : c.toUpperCase()) : c; prev = cased; } return out; });
  const padArgs = (name, w, f) => { const W = asIdx(w); const ch = f === undefined ? ' ' : f; if (typeof ch !== 'string' || [...ch].length !== 1) throw E('TypeError', 'The fill character must be exactly one character long'); return [W, ch]; };
  meth(SP, 'ljust', (self, w, f) => { const [W, c] = padArgs('ljust', w, f); return self.length >= W ? self : self + c.repeat(W - self.length); });
  meth(SP, 'rjust', (self, w, f) => { const [W, c] = padArgs('rjust', w, f); return self.length >= W ? self : c.repeat(W - self.length) + self; });
  meth(SP, 'center', (self, w, f) => { const [W, c] = padArgs('center', w, f); const n = self.length; if (n >= W) return self; const m = W - n, left = Math.floor(m / 2) + (m & W & 1); return c.repeat(left) + self + c.repeat(m - left); });
  meth(SP, 'zfill', (self, w) => { const W = asIdx(w); if (self.length >= W) return self; const s = self[0] === '-' || self[0] === '+' ? self[0] : ''; return s + '0'.repeat(W - self.length) + self.slice(s.length); });
  meth(SP, 'partition', (self, sep) => { needStr(sep); if (!sep) throw E('ValueError', 'empty separator'); const i = self.indexOf(sep); return i < 0 ? tu([self, '', '']) : tu([self.slice(0, i), sep, self.slice(i + sep.length)]); });
  meth(SP, 'rpartition', (self, sep) => { needStr(sep); if (!sep) throw E('ValueError', 'empty separator'); const i = self.lastIndexOf(sep); return i < 0 ? tu(['', '', self]) : tu([self.slice(0, i), sep, self.slice(i + sep.length)]); });
  meth(SP, 'format', (self, ...a) => { const [p, k] = kws(a); return R.sformat(self, p, k); });
  meth(SP, 'format_map', (self, m) => { const k = Object.create(null); for (const [kk, v] of m.items()) k[kk] = v; return R.sformat(self, [], k); });
  meth(SP, 'removeprefix', (self, p) => self.startsWith(p) ? self.slice(p.length) : self);
  meth(SP, 'removesuffix', (self, p) => p && self.endsWith(p) ? self.slice(0, -p.length) : self);
  meth(SP, 'expandtabs', (self, n) => { const t = n === undefined ? 8 : asIdx(n); let out = '', col = 0; for (const c of self) { if (c === '\t') { const k = t > 0 ? t - (col % t) : 0; out += ' '.repeat(k); col += k; } else { out += c; col = c === '\n' || c === '\r' ? 0 : col + 1; } } return out; });
  meth(SP, 'encode', self => { throw E('NotImplementedError', 'bytes 暂不支持（encode）'); });
  meth(SP, 'translate', (self, table) => { let out = ''; for (const c of self) { const code = c.codePointAt(0); let v; try { v = R.gi(table, code); } catch (e) { if (e instanceof Inst && (R.em(e, T.LookupError))) { out += c; continue; } throw e; } if (v === null) continue; out += typeof v === 'string' ? v : String.fromCodePoint(Number(v)); } return out; });
  const maketrans = (...a) => {
    const d = new PyDict();
    if (a.length === 1) { for (const [k, v] of a[0].items()) d.set(typeof k === 'string' ? k.codePointAt(0) : k, v); return d; }
    const [x, y, z] = a;
    if ([...x].length !== [...y].length) throw E('ValueError', 'the first two maketrans arguments must have equal length');
    const xs = [...x], ys = [...y];
    xs.forEach((c, i) => d.set(c.codePointAt(0), ys[i].codePointAt(0)));
    if (z !== undefined) for (const c of z) d.set(c.codePointAt(0), null);
    return d;
  };
  SP.maketrans = new PyStatic(bf('maketrans', maketrans));
  meth(SP, '__len__', self => self.length);
  meth(SP, '__getitem__', (self, i) => R.gi(self, i));
  meth(SP, '__contains__', (self, x) => R.inn(x, self));
  meth(SP, '__iter__', self => iter(self));
  meth(SP, '__add__', (self, o) => typeof o === 'string' ? self + o : R.NotImplemented);
  meth(SP, '__mul__', (self, n) => R.mul(self, n));
  meth(SP, '__eq__', (self, o) => self === o);
  meth(SP, '__lt__', (self, o) => typeof o === 'string' ? self < o : R.NotImplemented);
  meth(SP, '__hash__', self => pyHash(self));
  meth(SP, '__mod__', (self, a) => R.pformat(self, a));
  R.setFast(LP, SP);

  /* ---------- int / float 方法 ---------- */
  const IP = T.int.$p;
  meth(IP, 'bit_length', self => { const b = big(self); return (b < 0n ? -b : b).toString(2).replace(/^0$/, '').length; });
  meth(IP, 'bit_count', self => { const b = big(self); return [...(b < 0n ? -b : b).toString(2)].filter(c => c === '1').length; });
  meth(IP, 'conjugate', self => +self);
  meth(IP, 'as_integer_ratio', self => tu([+self, 1]));
  meth(IP, 'is_integer', () => true);
  meth(IP, '__index__', self => +self);
  meth(IP, '__int__', self => +self);
  meth(IP, '__add__', (a, b) => R.isInt(b) ? R.add(a, b) : R.NotImplemented);
  const FP = T.float.$p;
  meth(FP, 'is_integer', self => Number.isInteger(self.v));
  meth(FP, 'conjugate', self => self);
  meth(FP, 'as_integer_ratio', self => {
    let x = self.v; if (!Number.isFinite(x)) throw E(x !== x ? 'ValueError' : 'OverflowError', 'cannot convert ' + (x !== x ? 'NaN' : 'Infinity') + ' to integer ratio');
    let d = 1n; while (!Number.isInteger(x)) { x *= 2; d *= 2n; }
    let n = BigInt(x); const g = (a, b) => { while (b) [a, b] = [b, a % b]; return a < 0n ? -a : a; }; const k = g(n, d);
    return tu([norm(n / k), norm(d / k)]);
  });
  meth(FP, 'hex', self => { throw E('NotImplementedError', 'float.hex 暂不支持'); });
  meth(FP, '__int__', self => floatToInt(self.v));
  meth(FP, '__float__', self => self);
  meth(FP, '__round__', (self, n) => R.B.round(self, n));

  /* ---------- dict 方法 ---------- */
  const DP = T.dict.$p;
  meth(DP, 'get', function get(self, k, d) { if (arguments.length < 2) throw E('TypeError', 'get expected at least 1 argument, got 0'); const v = self.m.get(typeof k === 'number' || typeof k === 'string' ? k : R.hk(k)); return v !== undefined ? v : d === undefined ? null : d; });
  meth(DP, 'setdefault', (self, k, d) => { const v = self.get(k); if (v !== undefined) return v; const x = d === undefined ? null : d; self.set(k, x); return x; });
  meth(DP, 'pop', function pop(self, k, d) { const v = self.get(k); if (v !== undefined) { self.del(k); return v; } if (arguments.length > 2) return d; throw R.KE(k); });
  meth(DP, 'popitem', self => {
    if (!self.m.size) throw E('KeyError', 'popitem(): dictionary is empty');
    let last; for (const h of self.m.keys()) last = h;
    const k = self.keyOf(last), v = self.m.get(last); self.m.delete(last); if (self.k) self.k.delete(last);
    return tu([k, v]);
  });
  meth(DP, 'keys', self => new DictView(self, 'k'));
  meth(DP, 'values', self => new DictView(self, 'v'));
  meth(DP, 'items', self => new DictView(self, 'i'));
  meth(DP, 'update', (self, ...a) => { if (self instanceof PyCounter) { const [p, k] = kws(a); if (p.length) counterAdd(self, p[0], 1); if (k) for (const kk of Object.keys(k)) self.set(kk, R.add(self.get(kk) ?? 0, k[kk])); return null; } dictInit(self, a); return null; });
  meth(DP, 'clear', self => { self.clear(); return null; });
  meth(DP, 'copy', self => { const d = self instanceof PyDefaultDict ? new PyDefaultDict(self.f) : self instanceof PyCounter ? new PyCounter() : self instanceof PyOrderedDict ? new PyOrderedDict() : new PyDict(); return self.copyTo(d); });
  DP.fromkeys = new PyClassM(bf('fromkeys', (C, it, v) => { const d = C === T.Counter ? (() => { throw E('NotImplementedError', 'Counter.fromkeys() is undefined.  Use Counter(iterable) instead.'); })() : C(); for (const k of listOf(it)) d.set(k, v === undefined ? null : v); return d; }));
  meth(DP, '__len__', self => self.m.size);
  meth(DP, '__getitem__', (self, k) => R.gi(self, k));
  meth(DP, '__setitem__', (self, k, v) => { self.set(k, v); return null; });
  meth(DP, '__delitem__', (self, k) => { R.di(self, k); return null; });
  meth(DP, '__contains__', (self, k) => self.has(k));
  meth(DP, '__iter__', self => iter(self));
  meth(DP, '__or__', (self, o) => { if (!(o instanceof PyDict)) return R.NotImplemented; const d = DP.copy(self); for (const [k, v] of o.items()) d.set(k, v); return d; });
  meth(DP, '__ior__', (self, o) => { dictInit(self, [o]); return self; });
  meth(DP, '__eq__', (self, o) => eq(self, o));
  meth(DP, '__reversed__', self => reversedOf(self));

  /* ---------- 字典视图 ---------- */
  T.dict_keys = R.mkType('dict_keys'); T.dict_values = R.mkType('dict_values'); T.dict_items = R.mkType('dict_items');
  Object.defineProperty(DictView.prototype, '$type', { get() { return this.kind === 'k' ? T.dict_keys : this.kind === 'v' ? T.dict_values : T.dict_items; } });
  for (const C of [T.dict_keys, T.dict_items]) {
    const P = C.$p;
    meth(P, '__and__', (self, o) => R.band(setOf(self), setOf(o)));
    meth(P, '__or__', (self, o) => R.bor(setOf(self), setOf(o)));
    meth(P, '__sub__', (self, o) => R.sub(setOf(self), setOf(o)));
    meth(P, '__xor__', (self, o) => R.bxor(setOf(self), setOf(o)));
    meth(P, 'isdisjoint', (self, o) => { const s = setOf(o); for (const x of listOf(self)) if (s.has(x)) return false; return true; });
  }
  for (const C of [T.dict_keys, T.dict_items, T.dict_values]) { meth(C.$p, '__len__', self => self.d.m.size); meth(C.$p, '__iter__', self => iter(self)); meth(C.$p, '__contains__', (self, x) => R.inn(x, self)); meth(C.$p, '__reversed__', self => reversedOf(listOf(self))); }

  /* ---------- set 方法 ---------- */
  const STP = T.set.$p, FSP = T.frozenset.$p;
  const isSet = x => x instanceof PySet;
  const same = (self, s) => setOf(s, self.fz);
  const sord = s => R.sorder(s);
  const setOps = {
    union: (self, ...its) => { const o = same(self, self); for (const it of its) mergeInto(o, it); return o; },
    intersection: (self, ...its) => {
      if (its.length === 0) return same(self, self);
      let cur = self;
      for (const it of its) {
        const o = new PySet(self.fz);
        if (isSet(it)) { let big = cur, small = it; if (it.m.size > cur.m.size) { big = it; small = cur; } for (const v of sord(small)) if (big.has(v)) o.add(v); }
        else { const x = iter(it); for (let v; (v = x.nx()) !== STOP;) if (cur.has(v)) o.add(v); }
        cur = o;
      }
      return cur;
    },
    difference: (self, ...its) => {
      if (its.length === 1) {
        const it = its[0], osz = isSet(it) ? it.m.size : exactDict(it) ? it.m.size : -1;
        if (osz >= 0 && (self.m.size >> 2) <= osz) { const o = new PySet(self.fz); for (const v of sord(self)) if (!(isSet(it) ? it.has(v) : it.has(v))) o.add(v); return o; }
      }
      const o = same(self, self), sz = o.m.size;
      for (const it of its) { if (isSet(it)) { for (const h of it.m.keys()) o.delh(h); } else for (const x of listOf(it)) o.del(x); }
      o.presz = sz; o.pre = o.m.size;
      return o;
    },
    symmetric_difference: (self, it) => {
      const o = setOf(it, self.fz), sz = o.m.size;
      for (const v of sord(self)) { if (o.has(v)) o.del(v); else o.add(v); }
      if (isSet(it) || exactDict(it)) { o.presz = sz; }
      return o;
    },
    issubset: (self, it) => { const s = isSet(it) ? it : setOf(it); for (const h of self.m.keys()) if (!s.m.has(h)) return false; return true; },
    issuperset: (self, it) => { for (const x of listOf(it)) if (!self.has(x)) return false; return true; },
    isdisjoint: (self, it) => { for (const x of listOf(it)) if (self.has(x)) return false; return true; },
    copy: self => same(self, self),
    __len__: self => self.m.size, __contains__: (self, x) => self.has(x), __iter__: self => iter(self),
    __or__: (self, o) => isSet(o) ? setOps.union(self, o) : R.NotImplemented,
    __and__: (self, o) => isSet(o) ? setOps.intersection(self, o) : R.NotImplemented,
    __sub__: (self, o) => isSet(o) ? setOps.difference(self, o) : R.NotImplemented,
    __xor__: (self, o) => isSet(o) ? setOps.symmetric_difference(self, o) : R.NotImplemented,
  };
  for (const [k, f] of Object.entries(setOps)) { meth(STP, k, f); meth(FSP, k, f); }
  meth(FSP, '__hash__', self => pyHash(self));
  meth(STP, 'add', function add(self, x) { if (arguments.length !== 2) throw E('TypeError', `set.add() takes exactly one argument (${arguments.length - 1} given)`); self.add(x); return null; });
  meth(STP, 'remove', (self, x) => { if (!self.del(x)) throw R.KE(x); return null; });
  meth(STP, 'discard', (self, x) => { self.del(x); return null; });
  meth(STP, 'pop', self => { if (!self.m.size) throw E('KeyError', 'pop from an empty set'); const v = sord(self)[0]; self.del(v); return v; });
  meth(STP, 'clear', self => { self.clear(); return null; });
  meth(STP, 'update', (self, ...its) => { for (const it of its) mergeInto(self, it); return null; });
  const inplace = op => (self, ...a) => { const r = setOps[op](self, ...a); self.m = r.m; self.pre = r.pre; self.presz = r.presz; self.marks = r.marks; self.ver++; return null; };
  meth(STP, 'intersection_update', inplace('intersection'));
  meth(STP, 'difference_update', (self, ...its) => { for (const it of its) for (const x of listOf(it)) self.del(x); return null; });
  meth(STP, 'symmetric_difference_update', (self, it) => { const src = isSet(it) ? it : setOf(it); for (const v of sord(src)) { if (self.has(v)) self.del(v); else self.add(v); } return null; });
  meth(STP, '__ior__', (self, o) => { if (!isSet(o)) return R.NotImplemented; STP.update(self, o); return self; });
  meth(STP, '__iand__', (self, o) => { if (!isSet(o)) return R.NotImplemented; inplace('intersection')(self, o); return self; });
  meth(STP, '__isub__', (self, o) => { if (!isSet(o)) return R.NotImplemented; for (const h of [...o.m.keys()]) self.delh(h); return self; });
  meth(STP, '__ixor__', (self, o) => { if (!isSet(o)) return R.NotImplemented; STP.symmetric_difference_update(self, o); return self; });

  /* ---------- collections ---------- */
  T.deque = R.mkType('deque', Object.create(null), { call: function deque(...a) {
    const [p, k] = kws(a);
    let ml = p.length > 1 ? p[1] : kget(k, 'maxlen', null);
    if (ml !== null) { ml = asIdx(ml); if (ml < 0) throw E('ValueError', 'maxlen must be non-negative'); }
    const d = new PyDeque(ml);
    const src = p.length ? p[0] : kget(k, 'iterable', null);
    if (src !== null) for (const x of listOf(src)) d.push(x);
    return d;
  } });
  T.deque.$n = 'deque'; T.deque.$mod = 'collections';
  ofType(T.deque, x => x instanceof PyDeque, [OBJ]); PyDeque.prototype.$type = T.deque;
  const QP = T.deque.$p;
  meth(QP, 'append', (self, x) => { self.push(x); return null; });
  meth(QP, 'appendleft', (self, x) => { self.unshift(x); return null; });
  meth(QP, 'pop', self => self.pop());
  meth(QP, 'popleft', self => self.shift());
  meth(QP, 'extend', (self, it) => { for (const x of listOf(it)) self.push(x); return null; });
  meth(QP, 'extendleft', (self, it) => { for (const x of listOf(it)) self.unshift(x); return null; });
  meth(QP, 'rotate', (self, n) => { let k = n === undefined ? 1 : asIdx(n); const len = self.n; if (len < 2) return null; k %= len; if (k < 0) k += len; for (let i = 0; i < k; i++) self.unshift(self.pop()); return null; });
  meth(QP, 'clear', self => { self.b = new Array(8); self.h = 0; self.n = 0; self.ver++; return null; });
  meth(QP, 'copy', self => { const d = new PyDeque(self.ml); for (const x of self.arr()) d.push(x); return d; });
  meth(QP, 'count', (self, x) => self.arr().filter(y => eq(y, x)).length);
  meth(QP, 'index', (self, x) => { const a = self.arr(); for (let i = 0; i < a.length; i++) if (eq(a[i], x)) return i; throw E('ValueError', `${repr(x)} is not in deque`); });
  meth(QP, 'insert', (self, i, x) => { if (self.ml !== null && self.n >= self.ml) throw E('IndexError', 'deque already at its maximum size'); const a = self.arr(); let k = asIdx(i); if (k < 0) k = Math.max(0, k + a.length); a.splice(Math.min(k, a.length), 0, x); self.setArr(a); return null; });
  meth(QP, 'remove', (self, x) => { const a = self.arr(); for (let i = 0; i < a.length; i++) if (eq(a[i], x)) { a.splice(i, 1); self.setArr(a); return null; } throw E('ValueError', 'deque.remove(x): x not in deque'); });
  meth(QP, 'reverse', self => { self.setArr(self.arr().reverse()); return null; });
  meth(QP, '__len__', self => self.n);
  meth(QP, '__iter__', self => iter(self));
  meth(QP, '__getitem__', (self, i) => R.gi(self, i));
  meth(QP, '__add__', (self, o) => { if (!(o instanceof PyDeque)) return R.NotImplemented; const d = QP.copy(self); for (const x of o.arr()) d.push(x); return d; });
  meth(QP, '__iadd__', (self, o) => { QP.extend(self, o); return self; });
  meth(QP, '__reversed__', self => reversedOf(self));
  meth(QP, '__contains__', (self, x) => R.inn(x, self));

  T.defaultdict = R.mkType('defaultdict', Object.create(DP), { call: function defaultdict(...a) {
    const [p, k] = kws(a);
    const f = p.length ? p[0] : null;
    if (f !== null && !R.callable(f)) throw E('TypeError', 'first argument must be callable or None');
    const d = new PyDefaultDict(f);
    dictInit(d, p.slice(1).concat(k ? [new KW(k)] : []));
    return d;
  } });
  T.defaultdict.$mod = 'collections';
  ofType(T.defaultdict, x => x instanceof PyDefaultDict, [T.dict, OBJ]); PyDefaultDict.prototype.$type = T.defaultdict;
  meth(T.defaultdict.$p, '__missing__', (self, k) => self.missing(k));
  const counterAdd = (c, src, sign) => {
    if (src instanceof PyDict) { for (const [k, v] of src.items()) c.set(k, sign > 0 ? R.add(c.get(k) ?? 0, v) : R.sub(c.get(k) ?? 0, v)); return; }
    if (typeof src === 'string') { for (let i = 0; i < src.length; i++) { const ch = src[i]; const v = c.m.get(ch); c.m.set(ch, (v === undefined ? 0 : v) + sign); } return; }
    if (Array.isArray(src)) { for (const x of src) { const v = c.get(x); c.set(x, R.add(v === undefined ? 0 : v, sign)); } return; }
    const it = iter(src); for (let x; (x = it.nx()) !== STOP;) { const v = c.get(x); c.set(x, R.add(v === undefined ? 0 : v, sign)); }
  };
  T.Counter = R.mkType('Counter', Object.create(DP), { call: function Counter(...a) { return dictInit(new PyCounter(), a, true); } });
  T.Counter.$mod = 'collections';
  ofType(T.Counter, x => x instanceof PyCounter, [T.dict, OBJ]); PyCounter.prototype.$type = T.Counter;
  const CP = T.Counter.$p;
  const mostCommon = c => { const items = [...c.items()].map((kv, i) => [kv, i]); items.sort((a, b) => { if (lt(b[0][1], a[0][1])) return -1; if (lt(a[0][1], b[0][1])) return 1; return a[1] - b[1]; }); return items.map(x => tu(x[0])); };
  meth(CP, 'most_common', (self, n) => { const all = mostCommon(self); return n === undefined || n === null ? all : all.slice(0, Math.max(0, asIdx(n))); });
  meth(CP, 'elements', self => { const out = []; for (const [k, v] of self.items()) for (let i = 0; i < v; i++) out.push(k); return new ArrIt(out); });
  meth(CP, 'total', self => { let s = 0; for (const v of self.m.values()) s = R.add(s, v); return s; });
  meth(CP, 'subtract', (self, ...a) => { const [p, k] = kws(a); if (p.length) counterAdd(self, p[0], -1); if (k) for (const kk of Object.keys(k)) self.set(kk, R.sub(self.get(kk) ?? 0, k[kk])); return null; });
  const cOp = (f, keepAll) => (self, o) => {
    if (!(o instanceof PyCounter)) return R.NotImplemented;
    const r = new PyCounter();
    const keys = [...self.keys()]; for (const k of o.keys()) if (!self.has(k)) keys.push(k);
    for (const k of keys) { const v = f(self.get(k) ?? 0, o.get(k) ?? 0); if (R.gt(v, 0)) r.set(k, v); }
    return r;
  };
  meth(CP, '__add__', cOp((a, b) => R.add(a, b)));
  meth(CP, '__sub__', cOp((a, b) => R.sub(a, b)));
  meth(CP, '__or__', cOp((a, b) => R.lt(a, b) ? b : a));
  meth(CP, '__and__', cOp((a, b) => R.lt(a, b) ? a : b));
  meth(CP, '__pos__', self => { const r = new PyCounter(); for (const [k, v] of self.items()) if (R.gt(v, 0)) r.set(k, v); return r; });
  meth(CP, '__neg__', self => { const r = new PyCounter(); for (const [k, v] of self.items()) if (R.lt(v, 0)) r.set(k, R.neg(v)); return r; });
  const cIop = op => (self, o) => { const r = CP[op](self, o); if (r === R.NotImplemented) return r; self.m = r.m; self.k = r.k; return self; };
  meth(CP, '__iadd__', cIop('__add__')); meth(CP, '__isub__', cIop('__sub__')); meth(CP, '__ior__', cIop('__or__')); meth(CP, '__iand__', cIop('__and__'));
  meth(CP, '__missing__', () => 0);
  T.OrderedDict = R.mkType('OrderedDict', Object.create(DP), { call: function OrderedDict(...a) { return dictInit(new PyOrderedDict(), a); } });
  T.OrderedDict.$mod = 'collections';
  ofType(T.OrderedDict, x => x instanceof PyOrderedDict, [T.dict, OBJ]); PyOrderedDict.prototype.$type = T.OrderedDict;
  meth(T.OrderedDict.$p, 'move_to_end', (self, k, last) => {
    const h = R.hk(k); if (!self.m.has(h)) throw R.KE(k);
    const v = self.m.get(h); self.m.delete(h);
    if (last === undefined || tr(last)) self.m.set(h, v);
    else { const rest = [...self.m]; self.m.clear(); self.m.set(h, v); for (const [kk, vv] of rest) self.m.set(kk, vv); }
    return null;
  });
  meth(T.OrderedDict.$p, 'popitem', (self, ...a) => {
    const [p, k] = kws(a); const last = p.length ? tr(p[0]) : tr(kget(k, 'last', true));
    if (!self.m.size) throw E('KeyError', 'dictionary is empty');
    let h; if (last) { for (const x of self.m.keys()) h = x; } else h = self.m.keys().next().value;
    const kk = self.keyOf(h), v = self.m.get(h); self.m.delete(h); if (self.k) self.k.delete(h);
    return tu([kk, v]);
  });
  const namedtuple = bf('namedtuple', (...a) => {
    const [p, k] = kws(a);
    const name = p[0]; let fields = p.length > 1 ? p[1] : kget(k, 'field_names');
    fields = typeof fields === 'string' ? fields.replace(/,/g, ' ').split(/\s+/).filter(Boolean) : listOf(fields);
    const defs = kget(k, 'defaults', null), dl = defs === null ? [] : listOf(defs);
    const ns = Object.create(null);
    const info = { n: '__new__', q: name + '.__init__', a: ['self', ...fields], d: dl, va: null, ko: [], kd: [], kw: null, po: 0, ln: 0, f: '<namedtuple>' };
    ns.__init__ = R.fn(info, function (...args) { const v = R.bind(info, args); const self = v[0]; self.$v = v.slice(1); fields.forEach((f, i) => { self[f] = v[i + 1]; }); return null; });
    ns.__repr__ = R.fn({ ...info, n: '__repr__' }, self => `${name}(${fields.map((f, i) => f + '=' + repr(self.$v[i])).join(', ')})`);
    ns.__iter__ = R.fn({ ...info, n: '__iter__' }, self => new ArrIt(self.$v));
    ns.__len__ = R.fn({ ...info, n: '__len__' }, self => self.$v.length);
    ns.__getitem__ = R.fn({ ...info, n: '__getitem__' }, (self, i) => R.gi(self.$v, i));
    ns.__eq__ = R.fn({ ...info, n: '__eq__' }, (self, o) => o instanceof Inst && o.$v ? eq(self.$v, o.$v) : o instanceof PyTuple ? eq(self.$v, o.a) : false);
    ns.__lt__ = R.fn({ ...info, n: '__lt__' }, (self, o) => lt(self.$v, o.$v || (o instanceof PyTuple ? o.a : [])));
    ns.__hash__ = R.fn({ ...info, n: '__hash__' }, self => pyHash(tu(self.$v)));
    ns._asdict = R.fn({ ...info, n: '_asdict' }, self => { const d = new PyDict(); fields.forEach((f, i) => d.set(f, self.$v[i])); return d; });
    ns._replace = R.fn({ ...info, n: '_replace' }, (self, kw) => { const o = Object.create(self.$c.$p); o.$v = self.$v.slice(); if (kw instanceof KW) for (const f of Object.keys(kw.o)) { const i = fields.indexOf(f); o.$v[i] = kw.o[f]; } fields.forEach((f, i) => { o[f] = o.$v[i]; }); return o; });
    ns._fields = tu(fields);
    return R.mkClass(name, name, [], ns);
  });
  mod('collections', { deque: T.deque, defaultdict: T.defaultdict, Counter: T.Counter, OrderedDict: T.OrderedDict, namedtuple });

  /* ---------- 内置函数 ---------- */
  const B = R.B = Object.create(null);
  const def = (name, fn) => { B[name] = bf(name, fn); return B[name]; };
  def('print', (...a) => {
    const [p, k] = kws(a);
    const sep = kget(k, 'sep', ' '), end = kget(k, 'end', '\n');
    if (sep !== null && typeof sep !== 'string') throw E('TypeError', `sep must be None or a string, not ${tn(sep)}`);
    if (end !== null && typeof end !== 'string') throw E('TypeError', `end must be None or a string, not ${tn(end)}`);
    const file = kget(k, 'file', null);
    const s = p.map(str).join(sep === null ? ' ' : sep) + (end === null ? '\n' : end);
    if (file !== null && file !== R.stdout && file !== R.stderr) { R.callm(file, 'write', s); return null; }
    R.write(s); return null;
  });
  R.outBuf = []; R.outLen = 0; R.outCap = 1e6;
  R.write = s => { if (R.outLen < R.outCap) R.outBuf.push(s); R.outLen += s.length; };
  R.takeOut = () => { const s = R.outBuf.join(''); R.outBuf = []; R.outLen = 0; return s; };
  def('len', function len(x) { if (arguments.length !== 1) throw E('TypeError', `len() takes exactly one argument (${arguments.length} given)`); return R.len(x); });
  def('abs', x => { if (typeof x === 'number') return Math.abs(x); if (typeof x === 'boolean') return +x; if (typeof x === 'bigint') return x < 0n ? norm(-x) : x; if (x instanceof PyFloat) return F(Math.abs(x.v)); const f = R.dunder(x, '__abs__'); if (f) return f(x); throw E('TypeError', `bad operand type for abs(): '${tn(x)}'`); });
  const minmax = (name, isMax) => (...a) => {
    const [p, k] = kws(a);
    const key = kget(k, 'key', null), hasDef = k && k.default !== undefined;
    let items;
    if (p.length === 0) throw E('TypeError', `${name} expected at least 1 argument, got 0`);
    if (p.length === 1) items = Array.isArray(p[0]) ? p[0] : listOf(p[0]);
    else { if (hasDef) throw E('TypeError', `Cannot specify a default for ${name}() with multiple positional arguments`); items = p; }
    if (!items.length) { if (hasDef) return k.default; throw E('ValueError', `${name}() iterable argument is empty`); }
    const f = key === null ? null : cf(key);
    let best = items[0], bk = f ? f(best) : best;
    for (let i = 1; i < items.length; i++) {
      const x = items[i], xk = f ? f(x) : x;
      if (isMax ? lt(bk, xk) : lt(xk, bk)) { best = x; bk = xk; }
    }
    return best;
  };
  def('max', minmax('max', true));
  def('min', minmax('min', false));
  def('sum', (...a) => {
    const [p, k] = kws(a);
    if (!p.length) throw E('TypeError', 'sum() takes at least 1 positional argument (0 given)');
    let acc = p.length > 1 ? p[1] : kget(k, 'start', 0);
    if (typeof acc === 'string') throw E('TypeError', "sum() can't sum strings [use ''.join(seq) instead]");
    const it = Array.isArray(p[0]) ? null : iter(p[0]);
    const arr = it === null ? p[0] : null;
    let i = 0;
    const next = () => arr !== null ? (i < arr.length ? arr[i++] : STOP) : it.nx();
    // 整数快速路径
    let x;
    while ((x = next()) !== STOP) {
      if (typeof acc === 'number' && typeof x === 'number') { const r = acc + x; acc = (r <= MAXS && r >= -MAXS) ? r : norm(BigInt(acc) + BigInt(x)); continue; }
      if (x instanceof PyFloat && (typeof acc === 'number' || typeof acc === 'boolean' || acc instanceof PyFloat)) {
        // Neumaier 补偿求和（和 CPython 3.12 一样）
        let f = R.tofl(acc), c = 0;
        let y = x;
        for (;;) {
          if (y instanceof PyFloat) { const v = y.v, t = f + v; if (Math.abs(f) >= Math.abs(v)) c += (f - t) + v; else c += (v - t) + f; f = t; }
          else if (typeof y === 'number' || typeof y === 'boolean') f += +y;
          else { if (c && Number.isFinite(c)) f += c; acc = R.add(F(f), y); break; }
          y = next();
          if (y === STOP) { if (c && Number.isFinite(c)) f += c; return F(f); }
        }
        continue;
      }
      acc = R.add(acc, x);
    }
    return acc;
  });
  def('sorted', (...a) => { const [p, k] = kws(a); if (p.length !== 1) throw E('TypeError', `sorted expected 1 argument, got ${p.length}`); const arr = listOf(p[0]); return sortArr(arr, kget(k, 'key', null), tr(kget(k, 'reverse', false))); });
  def('any', x => { if (Array.isArray(x)) { for (const v of x) if (tr(v)) return true; return false; } const it = iter(x); for (let v; (v = it.nx()) !== STOP;) if (tr(v)) return true; return false; });
  def('all', x => { if (Array.isArray(x)) { for (const v of x) if (!tr(v)) return false; return true; } const it = iter(x); for (let v; (v = it.nx()) !== STOP;) if (!tr(v)) return false; return true; });
  def('round', function round(x, n) {
    const hasN = n !== undefined && n !== null;
    if (isInt(x)) {
      if (!hasN) return typeof x === 'boolean' ? +x : x;
      const k = asIdx(n); if (k >= 0) return typeof x === 'boolean' ? +x : x;
      const p = 10n ** BigInt(-k), v = big(x), q = v / p, r = v % p;
      let lo = v - r; if (r < 0n) lo -= p;
      const rem = v - lo; const twice = rem * 2n;
      let res = twice > p || (twice === p && ((lo / p) % 2n !== 0n)) ? lo + p : lo;
      return norm(res);
    }
    if (x instanceof PyFloat) {
      const v = x.v;
      if (!hasN) {
        if (!Number.isFinite(v)) throw E(v !== v ? 'ValueError' : 'OverflowError', v !== v ? 'cannot convert float NaN to integer' : 'cannot convert float infinity to integer');
        const f = Math.floor(v), d = v - f;
        const r = d > 0.5 ? f + 1 : d < 0.5 ? f : (f % 2 === 0 ? f : f + 1);
        return floatToInt(r);
      }
      return F(R.pyRound(v, asIdx(n)));
    }
    if (x instanceof Inst && typeof x.__round__ === 'function') return hasN ? x.__round__(x, n) : x.__round__(x);
    throw E('TypeError', `type ${tn(x)} doesn't define __round__ method`);
  });
  const modpow = (b, e, m) => {
    b = big(b); e = big(e); m = big(m);
    if (m === 0n) throw E('ValueError', 'pow() 3rd argument cannot be 0');
    if (e < 0n) { // 模逆
      const inv = (a, n) => { let [t, nt, r, nr] = [0n, 1n, n < 0n ? -n : n, ((a % n) + n) % n]; while (nr) { const q = r / nr; [t, nt] = [nt, t - q * nt]; [r, nr] = [nr, r - q * nr]; } if (r !== 1n) throw E('ValueError', 'base is not invertible for the given modulus'); return t < 0n ? t + (n < 0n ? -n : n) : t; };
      b = inv(b, m); e = -e;
    }
    let r = 1n % m; b %= m; if (b < 0n) b += m < 0n ? -m : m;
    while (e > 0n) { if (e & 1n) r = r * b % m; b = b * b % m; e >>= 1n; }
    if (r !== 0n && (r < 0n) !== (m < 0n)) r += m;
    return norm(r);
  };
  def('pow', (...a) => {
    const [p, k] = kws(a);
    const b = p.length ? p[0] : kget(k, 'base'), e = p.length > 1 ? p[1] : kget(k, 'exp'), m = p.length > 2 ? p[2] : kget(k, 'mod', null);
    if (m !== null && m !== undefined) { if (!isInt(b) || !isInt(e) || !isInt(m)) throw E('TypeError', 'pow() 3rd argument not allowed unless all arguments are integers'); return modpow(b, e, m); }
    return R.pow(b, e);
  });
  def('divmod', (a, b) => {
    if ((R.nk(a) && R.nk(b))) return tu([R.fdiv(a, b), R.mod(a, b)]);
    const f = R.dunder(a, '__divmod__'); if (f) return f(a, b);
    throw E('TypeError', `unsupported operand type(s) for divmod(): '${tn(a)}' and '${tn(b)}'`);
  });
  // 哈希
  const M61 = (1n << 61n) - 1n;
  const pyHash = R.pyHash = v => norm(R.hashB(v));
  def('hash', x => pyHash(x));
  def('id', x => (typeof x === 'object' && x !== null) || typeof x === 'function' ? R.idOf(x) : typeof x === 'number' ? 0x55c0000 + x * 32 : 0x7f0000 + (pyHash(x) & 0xffff) * 16);
  def('chr', x => { const n = asIdx(x); if (n < 0 || n > 0x10ffff) throw E('ValueError', 'chr() arg not in range(0x110000)'); return String.fromCodePoint(n); });
  def('ord', x => { if (typeof x !== 'string') throw E('TypeError', `ord() expected string of length 1, but ${tn(x)} found`); const cs = [...x]; if (cs.length !== 1) throw E('TypeError', `ord() expected a character, but string of length ${x.length} found`); return cs[0].codePointAt(0); });
  const radix = (x, b, pre) => { if (!isInt(x)) throw E('TypeError', `'${tn(x)}' object cannot be interpreted as an integer`); const v = big(x); return (v < 0n ? '-' : '') + pre + (v < 0n ? -v : v).toString(b); };
  def('hex', x => radix(x, 16, '0x')); def('oct', x => radix(x, 8, '0o')); def('bin', x => radix(x, 2, '0b'));
  def('repr', x => repr(x)); def('ascii', x => R.ascii(x));
  def('format', (x, s) => R.format(x, s === undefined ? '' : s));
  const isinst = R.isinst = (x, c) => {
    if (c instanceof PyTuple) { for (const t of c.a) if (isinst(x, t)) return true; return false; }
    if (typeof c !== 'function' || !c.$t) throw E('TypeError', 'isinstance() arg 2 must be a type, a tuple of types, or a union');
    if (c.$check) return c.$check(x);
    if (x instanceof Inst) return x.$c === c || x.$c.$mro.includes(c);
    return false;
  };
  def('isinstance', (x, c) => isinst(x, c));
  def('issubclass', (c, b) => {
    if (typeof c !== 'function' || !c.$t) throw E('TypeError', 'issubclass() arg 1 must be a class');
    if (b instanceof PyTuple) return b.a.some(t => R.isSub(c, t));
    return R.isSub(c, b);
  });
  def('callable', x => R.callable(x));
  def('getattr', function getattr(o, n, d) {
    if (typeof n !== 'string') throw E('TypeError', `attribute name must be string, not '${tn(n)}'`);
    if (arguments.length < 3) return R.ga(o, n);
    try { return R.ga(o, n); } catch (e) { if (e instanceof Inst && R.em(e, T.AttributeError)) return d; throw e; }
  });
  def('setattr', (o, n, v) => { R.sa(o, n, v); return null; });
  def('hasattr', (o, n) => { try { R.ga(o, n); return true; } catch (e) { if (e instanceof Inst && R.em(e, T.AttributeError)) return false; throw e; } });
  def('delattr', (o, n) => { R.da(o, n); return null; });
  def('vars', o => { if (o instanceof Inst) return R.ga(o, '__dict__'); if (typeof o === 'function' && o.$t) return R.clsAttr(o, '__dict__'); throw E('TypeError', 'vars() argument must have __dict__ attribute'); });
  def('dir', o => { const s = new Set(); if (o instanceof Inst) { for (let q = o; q; q = Object.getPrototypeOf(q)) for (const k of Object.keys(q)) if (!k.startsWith('$')) s.add(k); } else if (o !== undefined) { const t = R.typeOf(o); for (let q = t.$p; q; q = Object.getPrototypeOf(q)) for (const k of Object.keys(q)) if (!k.startsWith('$')) s.add(k); } return [...s].sort(); });
  def('iter', function iter_(o, sentinel) {
    if (arguments.length > 1) { const f = cf(o); let done = false; return new FnIt(() => { if (done) return STOP; const v = f(); if (eq(v, sentinel)) { done = true; return STOP; } return v; }, 'callable_iterator'); }
    return iter(o);
  });
  def('next', function next(it, d) {
    if (!(it instanceof PyIter)) { if (it instanceof Inst && typeof it.__next__ === 'function') { try { return it.__next__(it); } catch (e) { if (arguments.length > 1 && e instanceof Inst && R.em(e, T.StopIteration)) return d; throw e; } } throw E('TypeError', `'${tn(it)}' object is not an iterator`); }
    const v = it.nx();
    if (v === STOP) { if (arguments.length > 1) return d; if (it instanceof GenIt && it.rv !== null && it.rv !== undefined) throw E('StopIteration', it.rv); throw E('StopIteration'); }
    return v;
  });
  def('input', () => { throw E('EOFError', 'EOF when reading a line（这里没有键盘输入：把数据直接写在代码里）'); });
  def('open', () => { throw E('OSError', '这里不能读写文件'); });
  def('exit', c => { throw E('SystemExit', c === undefined ? null : c); });
  B.quit = B.exit;
  def('globals', () => { throw E('NotImplementedError', 'globals() 暂不支持'); });
  def('locals', () => { throw E('NotImplementedError', 'locals() 暂不支持'); });
  def('__import__', n => R.imp(n, 1));
  def('eval', (src, g) => R.evalExpr(src, g));
  def('exec', (src, g) => R.execStr(src, g));
  def('breakpoint', () => null);
  for (const n of ['int', 'float', 'str', 'bool', 'list', 'tuple', 'dict', 'set', 'frozenset', 'type', 'object', 'range', 'slice', 'enumerate', 'zip', 'map', 'filter', 'reversed', 'property', 'staticmethod', 'classmethod', 'super']) B[n] = T[n];
  for (const C of Object.values(T)) if (typeof C === 'function' && C.$t && C.$exc && C.$n !== 'TLE' && C.$n !== 'StopTrace') B[C.$n] = C;
  B.NotImplemented = R.NotImplemented; B.Ellipsis = R.ELL; B.__name__ = '__main__'; B.__build_class__ = undefined;
  delete B.__build_class__;
  const BO = R.BO = Object.create(null);
  for (const k of Object.keys(B)) BO[k] = B[k];

  /* ---------- 模块 ---------- */
  function mod(name, d) { const m = new PyModule(name, Object.create(null)); for (const [k, v] of Object.entries(d)) { m.d[k] = typeof v === 'function' && !v.$t && !v.$n ? bf(k, v) : v; } R.MODS[name] = m; return m; }
  R.defmod = mod;

  // heapq：和 CPython 一模一样的上浮 / 下沉，保证出堆顺序一致
  const needList = (h, fn) => { if (!Array.isArray(h)) throw E('TypeError', `${fn}() argument 1 must be list, not ${tn(h)}`); };
  const siftdown = (h, start, pos) => {
    const item = h[pos];
    while (pos > start) {
      const pp = (pos - 1) >> 1, par = h[pp];
      if (typeof item === 'number' && typeof par === 'number' ? item < par : lt(item, par)) { h[pos] = par; pos = pp; continue; }
      break;
    }
    h[pos] = item;
  };
  const siftup = (h, pos) => {
    const end = h.length, start = pos, item = h[pos];
    let child = 2 * pos + 1;
    while (child < end) {
      const right = child + 1;
      if (right < end) { const a = h[child], b = h[right]; if (!(typeof a === 'number' && typeof b === 'number' ? a < b : lt(a, b))) child = right; }
      h[pos] = h[child]; pos = child; child = 2 * pos + 1;
    }
    h[pos] = item;
    siftdown(h, start, pos);
  };
  const heappush = (h, x) => { needList(h, 'heappush'); h.push(x); siftdown(h, 0, h.length - 1); return null; };
  const heappop = h => { needList(h, 'heappop'); if (!h.length) throw E('IndexError', 'index out of range'); const last = h.pop(); if (h.length) { const r = h[0]; h[0] = last; siftup(h, 0); return r; } return last; };
  const heapify = h => { needList(h, 'heapify'); for (let i = (h.length >> 1) - 1; i >= 0; i--) siftup(h, i); return null; };
  const heapreplace = (h, x) => { needList(h, 'heapreplace'); if (!h.length) throw E('IndexError', 'index out of range'); const r = h[0]; h[0] = x; siftup(h, 0); return r; };
  const heappushpop = (h, x) => { needList(h, 'heappushpop'); if (h.length && lt(h[0], x)) { const r = h[0]; h[0] = x; siftup(h, 0); return r; } return x; };
  const nbest = big => (...a) => { const [p, k] = kws(a); const n = asIdx(p[0]); if (n <= 0) return []; const arr = sortArr(listOf(p[1]), kget(k, 'key', null), big); return arr.slice(0, n); };
  mod('heapq', { heappush, heappop, heapify, heapreplace, heappushpop, nlargest: nbest(true), nsmallest: nbest(false),
    merge: (...a) => { const [p, k] = kws(a); const all = []; for (const it of p) all.push(...listOf(it)); return new ArrIt(sortArr(all, kget(k, 'key', null), tr(kget(k, 'reverse', false)))); } });
  for (const n of ['heappush', 'heappop', 'heapify', 'heapreplace', 'heappushpop']) R.MODS.heapq.d[n].$n = n;

  const bisector = right => (...a) => {
    const [p, k] = kws(a);
    const arr = p[0], x = p[1];
    let lo = p.length > 2 ? asIdx(p[2]) : asIdx(kget(k, 'lo', 0)), hi = p.length > 3 ? p[3] : kget(k, 'hi', null);
    if (lo < 0) throw E('ValueError', 'lo must be non-negative');
    hi = hi === null ? R.len(arr) : asIdx(hi);
    const key = kget(k, 'key', null), f = key === null ? null : cf(key);
    const get = Array.isArray(arr) ? i => arr[i] : i => R.gi(arr, i);
    while (lo < hi) {
      const mid = (lo + hi) >> 1, v = f ? f(get(mid)) : get(mid);
      if (right ? (typeof x === 'number' && typeof v === 'number' ? x < v : lt(x, v)) : (typeof x === 'number' && typeof v === 'number' ? v < x : lt(v, x))) { if (right) hi = mid; else lo = mid + 1; }
      else { if (right) lo = mid + 1; else hi = mid; }
    }
    return lo;
  };
  const bl = bisector(false), br = bisector(true);
  const insort = b => (...a) => { const [p, k] = kws(a); const key = kget(k, 'key', null); const kx = key === null ? p[1] : cf(key)(p[1]); const i = b(p[0], kx, ...p.slice(2), ...(k ? [new KW(k)] : [])); R.lm(p[0], 'insert')(p[0], i, p[1]); return null; };
  mod('bisect', { bisect_left: bl, bisect_right: br, bisect: br, insort_left: insort(bl), insort_right: insort(br), insort: insort(br) });

  // math
  const num = (x, fn) => { if (x instanceof PyFloat) return x.v; if (typeof x === 'number' || typeof x === 'boolean') return +x; if (typeof x === 'bigint') return R.tofl(x); if (x instanceof Inst && typeof x.__float__ === 'function') return x.__float__(x).v; throw E('TypeError', `must be real number, not ${tn(x)}`); };
  const dom = v => { if (v !== v) throw E('ValueError', 'math domain error'); return F(v); };
  const toInt = v => Math.abs(v) <= MAXS ? v || 0 : BigInt(v);
  const bigAbs = b => b < 0n ? -b : b;
  const gcd2 = (a, b) => { if (typeof a === 'number' && typeof b === 'number') { a = Math.abs(a); b = Math.abs(b); while (b) { const t = a % b; a = b; b = t; } return a; } a = bigAbs(big(a)); b = bigAbs(big(b)); while (b) [a, b] = [b, a % b]; return norm(a); };
  const intArg = (x, fn) => { if (!isInt(x)) throw E('TypeError', `'${tn(x)}' object cannot be interpreted as an integer`); return typeof x === 'boolean' ? +x : x; };
  const isqrt = n => { n = intArg(n); if (n < 0) throw E('ValueError', 'isqrt() argument must be nonnegative'); if (typeof n === 'number' && n < 2 ** 52) { let r = Math.floor(Math.sqrt(n)); while (r * r > n) r--; while ((r + 1) * (r + 1) <= n) r++; return r; } let x = big(n); if (x < 2n) return norm(x); let r = BigInt(Math.floor(Math.sqrt(Number(x)))); for (;;) { const y = (r + x / r) >> 1n; if (y >= r) { if (r * r <= x && (r + 1n) * (r + 1n) > x) break; } r = y; if (r * r <= x && (r + 1n) * (r + 1n) > x) break; } while (r * r > x) r--; while ((r + 1n) * (r + 1n) <= x) r++; return norm(r); };
  const factorial = n => { n = intArg(n); if (n < 0) throw E('ValueError', 'factorial() not defined for negative values'); let r = 1n; for (let i = 2n; i <= BigInt(n); i++) r *= i; return norm(r); };
  const comb = (n, k) => { n = big(intArg(n)); k = big(intArg(k)); if (n < 0n || k < 0n) throw E('ValueError', `${n < 0n ? 'n' : 'k'} must be a non-negative integer`); if (k > n) return 0; if (k > n - k) k = n - k; let r = 1n; for (let i = 1n; i <= k; i++) r = r * (n - k + i) / i; return norm(r); };
  const perm = (n, k) => { n = big(intArg(n)); if (k === undefined || k === null) return factorial(norm(n)); k = big(intArg(k)); if (n < 0n || k < 0n) throw E('ValueError', 'must be non-negative'); if (k > n) return 0; let r = 1n; for (let i = 0n; i < k; i++) r *= n - i; return norm(r); };
  const logOf = x => { if (typeof x === 'bigint') { if (x <= 0n) throw E('ValueError', 'math domain error'); const s = x.toString(); const lead = Number('0.' + s.slice(0, 17)); return Math.log(lead) + s.length * Math.LN10; } const v = num(x); if (v <= 0) throw E('ValueError', 'math domain error'); return Math.log(v); };
  mod('math', {
    pi: F(Math.PI), e: F(Math.E), tau: F(2 * Math.PI), inf: F(Infinity), nan: F(NaN),
    sqrt: x => { const v = num(x); if (v < 0) throw E('ValueError', 'math domain error'); return F(Math.sqrt(v)); },
    isqrt, factorial, comb, perm,
    floor: x => { if (isInt(x)) return typeof x === 'boolean' ? +x : x; if (x instanceof Inst && typeof x.__floor__ === 'function') return x.__floor__(x); const v = num(x); if (!Number.isFinite(v)) throw E(v !== v ? 'ValueError' : 'OverflowError', 'cannot convert float ' + (v !== v ? 'NaN' : 'infinity') + ' to integer'); return toInt(Math.floor(v)); },
    ceil: x => { if (isInt(x)) return typeof x === 'boolean' ? +x : x; if (x instanceof Inst && typeof x.__ceil__ === 'function') return x.__ceil__(x); const v = num(x); if (!Number.isFinite(v)) throw E(v !== v ? 'ValueError' : 'OverflowError', 'cannot convert float ' + (v !== v ? 'NaN' : 'infinity') + ' to integer'); return toInt(Math.ceil(v)); },
    trunc: x => isInt(x) ? +x : toInt(Math.trunc(num(x))),
    log: (x, b) => { const l = logOf(x); if (b === undefined) return F(l); const lb = logOf(b); if (lb === 0) throw E('ZeroDivisionError', 'float division by zero'); return F(l / lb); },
    log2: x => { if (typeof x === 'bigint') return F(logOf(x) / Math.LN2); const v = num(x); if (v <= 0) throw E('ValueError', 'math domain error'); return F(Math.log2(v)); },
    log10: x => { if (typeof x === 'bigint') return F(logOf(x) / Math.LN10); const v = num(x); if (v <= 0) throw E('ValueError', 'math domain error'); return F(Math.log10(v)); },
    log1p: x => { const v = num(x); if (v <= -1) throw E('ValueError', 'math domain error'); return F(Math.log1p(v)); },
    exp: x => { const r = Math.exp(num(x)); if (!Number.isFinite(r)) throw E('OverflowError', 'math range error'); return F(r); },
    exp2: x => F(2 ** num(x)), expm1: x => F(Math.expm1(num(x))), cbrt: x => F(Math.cbrt(num(x))),
    pow: (a, b) => { const x = num(a), y = num(b); if (x === 0 && y < 0) throw E('ValueError', 'math domain error'); const r = x ** y; if (r !== r && x === x && y === y) throw E('ValueError', 'math domain error'); if (!Number.isFinite(r) && Number.isFinite(x) && Number.isFinite(y)) throw E('OverflowError', 'math range error'); return F(r); },
    fabs: x => F(Math.abs(num(x))), fmod: (a, b) => { const y = num(b); if (y === 0) throw E('ValueError', 'math domain error'); return F(num(a) % y); },
    copysign: (a, b) => { const x = Math.abs(num(a)), y = num(b); return F(y < 0 || Object.is(y, -0) ? -x : x); },
    gcd: (...a) => a.reduce((x, y) => gcd2(intArg(x), intArg(y)), 0),
    hypot: (...a) => F(Math.hypot(...a.map(x => num(x)))),
    dist: (p, q) => { const a = listOf(p).map(x => num(x)), b = listOf(q).map(x => num(x)); if (a.length !== b.length) throw E('ValueError', 'both points must have the same number of dimensions'); return F(Math.hypot(...a.map((x, i) => x - b[i]))); },
    sin: x => dom(Math.sin(num(x))), cos: x => dom(Math.cos(num(x))), tan: x => dom(Math.tan(num(x))),
    asin: x => dom(Math.asin(num(x))), acos: x => dom(Math.acos(num(x))), atan: x => F(Math.atan(num(x))), atan2: (y, x) => F(Math.atan2(num(y), num(x))),
    sinh: x => F(Math.sinh(num(x))), cosh: x => F(Math.cosh(num(x))), tanh: x => F(Math.tanh(num(x))),
    degrees: x => F(num(x) * 180 / Math.PI), radians: x => F(num(x) * Math.PI / 180),
    isinf: x => { const v = num(x); return v === Infinity || v === -Infinity; }, isnan: x => { const v = num(x); return v !== v; }, isfinite: x => Number.isFinite(num(x)),
    isclose: (...a) => { const [p, k] = kws(a); const x = num(p[0]), y = num(p[1]), rt = num(kget(k, 'rel_tol', F(1e-9))), at = num(kget(k, 'abs_tol', F(0))); if (x === y) return true; if (!Number.isFinite(x) || !Number.isFinite(y)) return false; const d = Math.abs(x - y); return d <= Math.abs(rt * y) || d <= Math.abs(rt * x) || d <= at; },
    prod: (...a) => { const [p, k] = kws(a); let r = kget(k, 'start', 1); for (const x of listOf(p[0])) r = R.mul(r, x); return r; },
    fsum: it => { let s = 0, c = 0; for (const x of listOf(it)) { const v = num(x), t = s + v; if (Math.abs(s) >= Math.abs(v)) c += (s - t) + v; else c += (v - t) + s; s = t; } return F(s + c); },
    modf: x => { const v = num(x); const i = Math.trunc(v); return tu([F(v - i), F(i)]); },
    frexp: x => { let v = num(x); if (v === 0 || !Number.isFinite(v)) return tu([F(v), 0]); let e = Math.max(-1073, Math.floor(Math.log2(Math.abs(v))) + 1); let m = v * 2 ** -e; while (Math.abs(m) < 0.5) { m *= 2; e--; } while (Math.abs(m) >= 1) { m /= 2; e++; } return tu([F(m), e]); },
    ldexp: (m, e) => F(num(m) * 2 ** asIdx(e)),
    erf: x => { const v = num(x), t = 1 / (1 + 0.3275911 * Math.abs(v)); const y = 1 - (((((1.061405429 * t - 1.453152027) * t) + 1.421413741) * t - 0.284496736) * t + 0.254829592) * t * Math.exp(-v * v); return F(v >= 0 ? y : -y); },
    gamma: x => { let v = num(x); const g = 7, c = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059, 12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7]; const G = z => { if (z < 0.5) return Math.PI / (Math.sin(Math.PI * z) * G(1 - z)); z -= 1; let a = c[0]; const t = z + g + 0.5; for (let i = 1; i < 9; i++) a += c[i] / (z + i); return Math.sqrt(2 * Math.PI) * t ** (z + 0.5) * Math.exp(-t) * a; }; return F(G(v)); },
  });
  R.MODS.math.d.lcm = bf('lcm', (...a) => { let r = 1n; for (let x of a) { x = big(intArg(x)); if (x === 0n) return 0; const g = big(gcd2(norm(r), norm(x))); r = bigAbs(r / g * x); } return norm(r); });

  // itertools
  const gen = (name, g) => bf(name, function () { return new GenIt(g.apply(null, arguments), name); });
  const accumulate = gen('accumulate', function* (...a) { const [p, k] = kws(a); const it = iter(p[0]); const f = p.length > 1 && p[1] !== null ? cf(p[1]) : kget(k, 'func', null) !== null ? cf(k.func) : null; let acc = kget(k, 'initial', null); let first = acc === null; if (!first) yield acc; for (let x; (x = it.nx()) !== STOP;) { if (first) { acc = x; first = false; } else acc = f ? f(acc, x) : R.add(acc, x); yield acc; } });
  const permutations = gen('permutations', function* (it, r) {
    const pool = listOf(it), n = pool.length; r = r === undefined || r === null ? n : asIdx(r);
    if (r > n) return;
    const idx = [...Array(n).keys()], cyc = Array.from({ length: r }, (_, i) => n - i);
    yield tu(idx.slice(0, r).map(i => pool[i]));
    while (n) {
      let i;
      for (i = r - 1; i >= 0; i--) {
        cyc[i]--;
        if (cyc[i] === 0) { idx.push(idx.splice(i, 1)[0]); cyc[i] = n - i; }
        else { const j = n - cyc[i]; [idx[i], idx[j]] = [idx[j], idx[i]]; yield tu(idx.slice(0, r).map(k => pool[k])); break; }
      }
      if (i < 0) return;
    }
  });
  const combinations = gen('combinations', function* (it, r) {
    const pool = listOf(it), n = pool.length; r = asIdx(r);
    if (r < 0) throw E('ValueError', 'r must be non-negative');
    if (r > n) return;
    const idx = [...Array(r).keys()];
    yield tu(idx.map(i => pool[i]));
    for (;;) {
      let i; for (i = r - 1; i >= 0; i--) if (idx[i] !== i + n - r) break;
      if (i < 0) return;
      idx[i]++; for (let j = i + 1; j < r; j++) idx[j] = idx[j - 1] + 1;
      yield tu(idx.map(k => pool[k]));
    }
  });
  const cwr = gen('combinations_with_replacement', function* (it, r) {
    const pool = listOf(it), n = pool.length; r = asIdx(r);
    if (!n && r) return;
    const idx = Array(r).fill(0);
    yield tu(idx.map(i => pool[i]));
    for (;;) {
      let i; for (i = r - 1; i >= 0; i--) if (idx[i] !== n - 1) break;
      if (i < 0) return;
      const v = idx[i] + 1; for (let j = i; j < r; j++) idx[j] = v;
      yield tu(idx.map(k => pool[k]));
    }
  });
  const product = gen('product', function* (...a) {
    const [p, k] = kws(a); const rep = asIdx(kget(k, 'repeat', 1));
    let pools = p.map(x => listOf(x)); const base = pools; pools = []; for (let i = 0; i < rep; i++) pools.push(...base);
    let res = [[]];
    for (const pool of pools) { const nr = []; for (const x of res) for (const y of pool) nr.push([...x, y]); res = nr; if (res.length > 5e6) throw E('MemoryError', ''); }
    for (const x of res) yield tu(x);
  });
  const groupby = bf('groupby', (...a) => {
    const [p, k] = kws(a);
    const it = iter(p[0]); const key = p.length > 1 ? p[1] : kget(k, 'key', null); const f = key === null ? null : cf(key);
    let cur = STOP, ck, started = false, exhausted = false, gid = 0;
    const adv = () => { cur = it.nx(); if (cur === STOP) exhausted = true; else ck = f ? f(cur) : cur; };
    return new GenIt((function* () {
      adv();
      while (!exhausted) {
        const tk = ck, my = ++gid;
        const grp = new GenIt((function* () { while (!exhausted && my === gid && eq(ck, tk)) { yield cur; adv(); } })(), '_grouper');
        yield tu([tk, grp]);
        while (!exhausted && eq(ck, tk)) adv();
      }
    })(), 'groupby');
  });
  const chain = gen('chain', function* (...its) { for (const x of its) { const it = iter(x); for (let v; (v = it.nx()) !== STOP;) yield v; } });
  chain.from_iterable = gen('from_iterable', function* (its) { const o = iter(its); for (let x; (x = o.nx()) !== STOP;) { const it = iter(x); for (let v; (v = it.nx()) !== STOP;) yield v; } });
  const zipLongest = gen('zip_longest', function* (...a) { const [p, k] = kws(a); const fill = kget(k, 'fillvalue', null); const its = p.map(x => iter(x)); let live = its.length; const done = its.map(() => false); if (!its.length) return; for (;;) { const row = []; for (let i = 0; i < its.length; i++) { let v = done[i] ? STOP : its[i].nx(); if (v === STOP) { if (!done[i]) { done[i] = true; live--; } v = fill; } row.push(v); } if (!live) return; yield tu(row); } });
  const pairwise = gen('pairwise', function* (x) { const it = iter(x); let a = it.nx(); if (a === STOP) return; for (let b; (b = it.nx()) !== STOP;) { yield tu([a, b]); a = b; } });
  const islice = gen('islice', function* (x, ...a) {
    let start = 0, stop, step = 1;
    if (a.length === 1) stop = a[0]; else { start = a[0] === null ? 0 : asIdx(a[0]); stop = a[1]; step = a.length > 2 && a[2] !== null ? asIdx(a[2]) : 1; }
    stop = stop === null || stop === undefined ? Infinity : asIdx(stop);
    if (start < 0 || stop < 0) throw E('ValueError', 'Indices for islice() must be None or an integer: 0 <= x <= sys.maxsize.');
    const it = iter(x); let i = 0, nexti = start;
    for (let v; i < stop && (v = it.nx()) !== STOP; i++) { if (i === nexti) { yield v; nexti += step; } }
  });
  const count = gen('count', function* (s, st) { let v = s === undefined ? 0 : s; const d = st === undefined ? 1 : st; for (;;) { yield v; v = R.add(v, d); } });
  const repeatF = gen('repeat', function* (x, n) { if (n === undefined || n === null) for (;;) yield x; for (let i = 0; i < Number(n); i++) yield x; });
  const cycle = gen('cycle', function* (x) { const saved = []; const it = iter(x); for (let v; (v = it.nx()) !== STOP;) { saved.push(v); yield v; } if (!saved.length) return; for (;;) for (const v of saved) yield v; });
  const starmap = gen('starmap', function* (f, x) { const g = cf(f), it = iter(x); for (let v; (v = it.nx()) !== STOP;) yield g(...listOf(v)); });
  const takewhile = gen('takewhile', function* (f, x) { const g = cf(f), it = iter(x); for (let v; (v = it.nx()) !== STOP;) { if (!tr(g(v))) return; yield v; } });
  const dropwhile = gen('dropwhile', function* (f, x) { const g = cf(f), it = iter(x); let drop = true; for (let v; (v = it.nx()) !== STOP;) { if (drop && tr(g(v))) continue; drop = false; yield v; } });
  const compress = gen('compress', function* (d, s) { const a = iter(d), b = iter(s); for (let x, y; (x = a.nx()) !== STOP && (y = b.nx()) !== STOP;) if (tr(y)) yield x; });
  const filterfalse = bf('filterfalse', (f, it) => new FilterIt(f === null ? null : cf(f), iter(it), true));
  const tee = bf('tee', (x, n) => { const a = listOf(x); return tu(Array.from({ length: n === undefined ? 2 : asIdx(n) }, () => new ArrIt(a.slice()))); });
  const batched = gen('batched', function* (x, n) { const k = asIdx(n); if (k < 1) throw E('ValueError', 'n must be at least one'); const it = iter(x); for (;;) { const b = []; for (let v; b.length < k && (v = it.nx()) !== STOP;) b.push(v); if (!b.length) return; yield tu(b); } });
  mod('itertools', { accumulate, permutations, combinations, combinations_with_replacement: cwr, product, groupby, chain, zip_longest: zipLongest, pairwise, islice, count, repeat: repeatF, cycle, starmap, takewhile, dropwhile, compress, filterfalse, tee, batched });

  // functools
  const cachedFn = (f, maxsize) => {
    f = cf(f);
    const memo = new Map(); let hits = 0, misses = 0;
    const keyOf = args => {
      const n = args.length;
      if (n === 1) { const a = args[0]; if (typeof a === 'number' || typeof a === 'string') return a; if (a instanceof KW) return '\u0001K' + Object.keys(a.o).map(k => k + '=' + R.hk(a.o[k])).join(','); return R.hk(tu([a])) + '\u0001'; }
      return R.hk(tu(Array.from(args, x => x instanceof KW ? tu(Object.keys(x.o).flatMap(k => [k, x.o[k]])) : x)));
    };
    const w = function () {
      const key = keyOf(arguments);
      let v = memo.get(key);
      if (v !== undefined) { hits++; if (maxsize !== null) { memo.delete(key); memo.set(key, v); } return v; }
      misses++;
      v = f.apply(null, arguments);
      memo.set(key, v);
      if (maxsize !== null && memo.size > maxsize) memo.delete(memo.keys().next().value);
      return v;
    };
    w.$i = f.$i; w.$py = f.$py ? 1 : undefined; w.$wrapped = f;
    w.cache_clear = bf('cache_clear', () => { memo.clear(); hits = misses = 0; return null; });
    w.cache_info = bf('cache_info', () => tu([hits, misses, maxsize, memo.size]));
    if (f.$i) w.$i = f.$i;
    return w;
  };
  const lru_cache = bf('lru_cache', (...a) => {
    const [p, k] = kws(a);
    if (p.length && typeof p[0] === 'function') return cachedFn(p[0], 128);
    let ms = p.length ? p[0] : kget(k, 'maxsize', 128);
    ms = ms === null ? null : asIdx(ms);
    if (ms !== null && ms < 0) ms = 0;
    return bf('decorating_function', f => cachedFn(f, ms));
  });
  const cmpKey = bf('cmp_to_key', f => {
    const g = cf(f);
    const K = function K(x) { const o = Object.create(K.$p); o.obj = x; return o; };
    const ns = Object.create(null);
    const mk = (n, fn) => { const ff = (self, o) => fn(R.tofl(g(self.obj, o.obj))); ff.$n = n; ff.$meth = true; ns[n] = ff; };
    mk('__lt__', v => v < 0); mk('__gt__', v => v > 0); mk('__le__', v => v <= 0); mk('__ge__', v => v >= 0); mk('__eq__', v => v === 0);
    const C = R.mkClass('K', 'functools.KeyWrapper', [], ns);
    return bf('K', x => { const o = Object.create(C.$p); o.obj = x; return o; });
  });
  const partial = bf('partial', (f, ...pre) => {
    const g = cf(f);
    const [p0, k0] = kws(pre);
    const w = function () { const [p, k] = kws(arguments); const kk = k0 || k ? new KW(Object.assign(Object.create(null), k0 || {}, k || {})) : null; return g(...p0, ...p, ...(kk ? [kk] : [])); };
    w.func = g; w.args = tu(p0);
    return bf('partial', w);
  });
  const reduce = bf('reduce', function reduce(f, it, init) {
    const g = cf(f), x = iter(it);
    let acc = arguments.length > 2 ? init : x.nx();
    if (acc === STOP) throw E('TypeError', 'reduce() of empty iterable with no initial value');
    for (let v; (v = x.nx()) !== STOP;) acc = g(acc, v);
    return acc;
  });
  const totalOrdering = bf('total_ordering', C => {
    const p = C.$p, has = n => typeof p[n] === 'function' && p[n] !== T.object.$p[n];
    const mk = (n, f) => { if (!has(n)) { const ff = (s, o) => f(s, o); ff.$n = n; ff.$meth = true; p[n] = ff; } };
    if (has('__lt__')) { mk('__gt__', (s, o) => !tr(p.__lt__(s, o)) && !eq(s, o)); mk('__le__', (s, o) => tr(p.__lt__(s, o)) || eq(s, o)); mk('__ge__', (s, o) => !tr(p.__lt__(s, o))); }
    else if (has('__gt__')) { mk('__lt__', (s, o) => !tr(p.__gt__(s, o)) && !eq(s, o)); mk('__ge__', (s, o) => tr(p.__gt__(s, o)) || eq(s, o)); mk('__le__', (s, o) => !tr(p.__gt__(s, o))); }
    else if (has('__le__')) { mk('__lt__', (s, o) => tr(p.__le__(s, o)) && !eq(s, o)); mk('__ge__', (s, o) => !tr(p.__le__(s, o)) || eq(s, o)); mk('__gt__', (s, o) => !tr(p.__le__(s, o))); }
    else if (has('__ge__')) { mk('__gt__', (s, o) => tr(p.__ge__(s, o)) && !eq(s, o)); mk('__le__', (s, o) => !tr(p.__ge__(s, o)) || eq(s, o)); mk('__lt__', (s, o) => !tr(p.__ge__(s, o))); }
    return C;
  });
  mod('functools', { lru_cache, cache: bf('cache', f => cachedFn(f, null)), cmp_to_key: cmpKey, partial, reduce, total_ordering: totalOrdering, wraps: bf('wraps', () => bf('decorator', f => f)) });

  // random：可设种子的伪随机数（序列和 CPython 不同，但同一个种子结果固定）
  const mkRng = seed => {
    let s = [0x9e3779b9, 0x243f6a88, 0xb7e15162, 0xdeadbeef];
    const setSeed = x => {
      let str0 = x === null || x === undefined ? String(Date.now() + Math.random()) : typeof x === 'string' ? 's' + x : String(typeof x === 'object' && x instanceof PyFloat ? x.v : x);
      let h = 1779033703 ^ str0.length;
      for (let i = 0; i < str0.length; i++) { h = Math.imul(h ^ str0.charCodeAt(i), 3432918353); h = (h << 13) | (h >>> 19); }
      const nx = () => { h = Math.imul(h ^ (h >>> 16), 2246822507); h = Math.imul(h ^ (h >>> 13), 3266489909); return (h ^= h >>> 16) >>> 0; };
      s = [nx(), nx(), nx(), nx()];
      if (!(s[0] | s[1] | s[2] | s[3])) s[0] = 1;
    };
    const u32 = () => { const r = Math.imul(rotl(Math.imul(s[1], 5), 7), 9) >>> 0; const t = s[1] << 9; s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = rotl(s[3], 11); return r; };
    const rotl = (x, k) => (x << k) | (x >>> (32 - k));
    const rnd = () => ((u32() >>> 5) * 67108864 + (u32() >>> 6)) / 9007199254740992;
    const below = n => { if (n <= 0) throw E('ValueError', 'empty range for randrange()'); if (n <= 4294967296) return Math.floor(rnd() * n); const b = big(n); let r; do { r = (BigInt(u32()) << 32n | BigInt(u32())) << 32n | BigInt(u32()); r %= b; } while (false); return norm(r); };
    setSeed(seed);
    const rr = (...a) => {
      let [start, stop, step] = a;
      if (stop === undefined || stop === null) { const n = asIdx(start); if (n <= 0) throw E('ValueError', 'empty range for randrange()'); return below(n); }
      start = asIdx(start); stop = asIdx(stop); step = step === undefined ? 1 : asIdx(step);
      const n = step > 0 ? Math.ceil((stop - start) / step) : Math.ceil((start - stop) / -step);
      if (n <= 0) throw E('ValueError', `empty range in randrange(${start}, ${stop})`);
      return start + step * below(n);
    };
    const seqAcc = x => {
      if (Array.isArray(x) || typeof x === 'string') return [x.length, i => x[i]];
      if (x instanceof PyTuple) return [x.a.length, i => x.a[i]];
      if (x instanceof PyRange) return [x.len, i => x.start + i * x.step];
      if (x instanceof PySet || x instanceof PyDict) throw E('TypeError', 'Population must be a sequence.  For dicts or sets, use sorted(d).');
      if (x instanceof PyDeque) return [x.n, i => x.at(i)];
      const a = listOf(x); return [a.length, i => a[i]];
    };
    const seq = x => { const [n, get] = seqAcc(x); return Array.from({ length: n }, (_, i) => get(i)); };
    return {
      seed: x => { setSeed(x); return null; },
      random: () => F(rnd()),
      randint: (a, b) => rr(a, R.add(b, 1)),
      randrange: rr,
      getrandbits: k => { k = asIdx(k); let r = 0n; for (let i = 0; i < k; i += 32) r = (r << 32n) | BigInt(u32()); return norm(r & ((1n << BigInt(k)) - 1n)); },
      choice: x => { const [n, get] = seqAcc(x); if (!n) throw E('IndexError', 'Cannot choose from an empty sequence'); return get(below(n)); },
      choices: (...a) => {
        const [p, k] = kws(a); const pop = seq(p[0]); const n = asIdx(kget(k, 'k', 1));
        let w = p.length > 1 ? p[1] : kget(k, 'weights', null), cw = kget(k, 'cum_weights', null);
        if (w === null && cw === null) return Array.from({ length: n }, () => pop[below(pop.length)]);
        if (cw === null) { let s = 0; cw = listOf(w).map(x => (s += R.tofl(x))); } else cw = listOf(cw).map(x => R.tofl(x));
        const tot = cw[cw.length - 1];
        return Array.from({ length: n }, () => { const r = rnd() * tot; let lo = 0, hi = cw.length - 1; while (lo < hi) { const m = (lo + hi) >> 1; if (r < cw[m]) hi = m; else lo = m + 1; } return pop[lo]; });
      },
      shuffle: x => { if (!Array.isArray(x)) throw E('TypeError', `'${tn(x)}' object does not support item assignment`); for (let i = x.length - 1; i > 0; i--) { const j = below(i + 1); const t = x[i]; x[i] = x[j]; x[j] = t; } return null; },
      sample: (...a) => {
        const [p, k] = kws(a); const [n, get] = seqAcc(p[0]); const kk = asIdx(p.length > 1 ? p[1] : kget(k, 'k'));
        if (kk < 0 || kk > n) throw E('ValueError', 'Sample larger than population or is negative');
        if (n <= 4 * kk + 21) { const pool = Array.from({ length: n }, (_, i) => i); for (let i = 0; i < kk; i++) { const j = i + below(n - i); const t = pool[i]; pool[i] = pool[j]; pool[j] = t; } return pool.slice(0, kk).map(get); }
        const sel = new Set(), out = [];
        for (let i = 0; i < kk; i++) { let j; do { j = below(n); } while (sel.has(j)); sel.add(j); out.push(get(j)); }
        return out;
      },
      uniform: (a, b) => { const x = R.tofl(a), y = R.tofl(b); return F(x + (y - x) * rnd()); },
      triangular: (lo, hi, mode) => { let l = lo === undefined ? 0 : R.tofl(lo), h = hi === undefined ? 1 : R.tofl(hi); const c = mode === undefined || mode === null ? 0.5 : (R.tofl(mode) - l) / (h - l); let u = rnd(); if (u > c) { u = 1 - u; [l, h] = [h, l]; return F(l + (h - l) * Math.sqrt(u * (1 - c))); } return F(l + (h - l) * Math.sqrt(u * c)); },
      gauss: (mu, sig) => { const m = mu === undefined ? 0 : R.tofl(mu), sd = sig === undefined ? 1 : R.tofl(sig); let u = 0; while (!u) u = rnd(); return F(m + sd * Math.sqrt(-2 * Math.log(u)) * Math.cos(2 * Math.PI * rnd())); },
      normalvariate: (mu, sig) => { const m = mu === undefined ? 0 : R.tofl(mu), sd = sig === undefined ? 1 : R.tofl(sig); let u = 0; while (!u) u = rnd(); return F(m + sd * Math.sqrt(-2 * Math.log(u)) * Math.cos(2 * Math.PI * rnd())); },
      expovariate: l => F(-Math.log(1 - rnd()) / (l === undefined ? 1 : R.tofl(l))),
      paretovariate: a => F(1 / (1 - rnd()) ** (1 / R.tofl(a))),
      betavariate: (a, b) => { const g = k => { let s = 0; for (let i = 0; i < 12; i++) s += rnd(); return Math.max(1e-9, k + Math.sqrt(k) * (s - 6)); }; const x = g(R.tofl(a)); return F(x / (x + g(R.tofl(b)))); },
    };
  };
  const RandomCls = R.mkClass('Random', 'Random', [], Object.create(null), { mod: 'random' });
  RandomCls.$new = (C, args) => { const o = Object.create(C.$p); o.$r = mkRng(args.length ? args[0] : null); return o; };
  const RNG_METHODS = Object.keys(mkRng(1));
  for (const n of RNG_METHODS) { const f = (self, ...a) => self.$r[n](...a); f.$n = n; f.$meth = true; RandomCls.$p[n] = f; }
  const defRng = mkRng(null);
  const rmod = { Random: RandomCls };
  for (const n of RNG_METHODS) rmod[n] = bf(n, (...a) => defRng[n](...a));
  mod('random', rmod);

  mod('string', { ascii_lowercase: 'abcdefghijklmnopqrstuvwxyz', ascii_uppercase: 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', ascii_letters: 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ', digits: '0123456789', hexdigits: '0123456789abcdefABCDEF', octdigits: '01234567', punctuation: '!"#$%&\'()*+,-./:;<=>?@[\\]^_`{|}~', whitespace: ' \t\n\r\x0b\x0c', printable: '0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ!"#$%&\'()*+,-./:;<=>?@[\\]^_`{|}~ \t\n\r\x0b\x0c' });

  // sys
  const StdCls = R.mkClass('TextIOWrapper', 'TextIOWrapper', [], Object.create(null), { mod: 'io' });
  const wr = (self, s) => { if (typeof s !== 'string') throw E('TypeError', `write() argument must be str, not ${tn(s)}`); R.write(s); return s.length; };
  wr.$meth = true; StdCls.$p.write = wr;
  const fl = () => null; fl.$meth = true; StdCls.$p.flush = fl;
  const rl = () => { throw E('EOFError', 'EOF when reading a line（这里没有键盘输入）'); }; rl.$meth = true; StdCls.$p.readline = rl; StdCls.$p.read = rl; StdCls.$p.readlines = rl;
  R.stdout = Object.create(StdCls.$p); R.stderr = Object.create(StdCls.$p); const stdin = Object.create(StdCls.$p);
  mod('sys', {
    setrecursionlimit: n => { const k = asIdx(n); if (k < 1) throw E('ValueError', 'recursion limit must be greater or equal than 1'); R.dl = Math.min(k, 200000); return null; },
    getrecursionlimit: () => R.dl, maxsize: 9223372036854775807n, stdout: R.stdout, stderr: R.stderr, stdin, argv: [''], version: '3.12.7 (minipy)', version_info: tu([3, 12, 7, 'final', 0]),
    exit: c => { throw E('SystemExit', c === undefined ? null : c); }, platform: 'emscripten', float_info: null, getsizeof: () => 64, intern: s => s, setswitchinterval: () => null,
  });
  // copy
  const shallow = x => {
    if (Array.isArray(x)) return x.slice();
    if (x instanceof PyDict) return DP.copy(x);
    if (x instanceof PySet) return x.fz ? x : setOps.copy(x);
    if (x instanceof PyDeque) return QP.copy(x);
    if (x instanceof Inst) { if (typeof x.__copy__ === 'function') return x.__copy__(x); const o = Object.create(Object.getPrototypeOf(x)); Object.assign(o, x); return o; }
    return x;
  };
  const deep = (x, memo) => {
    if (x === null || typeof x !== 'object') return x;
    if (x instanceof PyFloat) return x;
    const m = memo.get(x); if (m !== undefined) return m;
    if (Array.isArray(x)) { const o = []; memo.set(x, o); for (const v of x) o.push(deep(v, memo)); return o; }
    if (x instanceof PyTuple) { const o = tu(x.a.map(v => deep(v, memo))); memo.set(x, o); return o; }
    if (x instanceof PyDict) { const o = x instanceof PyDefaultDict ? new PyDefaultDict(x.f) : x instanceof PyCounter ? new PyCounter() : x instanceof PyOrderedDict ? new PyOrderedDict() : new PyDict(); memo.set(x, o); for (const [k, v] of x.items()) o.set(deep(k, memo), deep(v, memo)); return o; }
    if (x instanceof PySet) { const o = new PySet(x.fz); memo.set(x, o); for (const v of R.sorder(x)) o.add(deep(v, memo)); o.pre = x.pre; o.presz = x.presz; o.marks = x.marks; return o; }
    if (x instanceof PyDeque) { const o = new PyDeque(x.ml); memo.set(x, o); for (const v of x.arr()) o.push(deep(v, memo)); return o; }
    if (x instanceof Inst) {
      if (typeof x.__deepcopy__ === 'function') return x.__deepcopy__(x, new PyDict());
      if (x.$c.$exc || x.$v) { const o = Object.create(Object.getPrototypeOf(x)); memo.set(x, o); for (const k of Object.keys(x)) o[k] = deep(x[k], memo); if (x.$v) o.$v = x.$v.map(v => deep(v, memo)); return o; }
      const o = Object.create(Object.getPrototypeOf(x)); memo.set(x, o);
      for (const k of Object.keys(x)) o[k] = deep(x[k], memo);
      return o;
    }
    return x;
  };
  R.deepcopy = x => deep(x, new Map());
  mod('copy', { copy: shallow, deepcopy: (x, memo) => deep(x, new Map()) });

  // typing：只要能 import、能写注解就行
  const alias = name => ({ $alias: name });
  const typing = {};
  for (const n of ['List', 'Dict', 'Set', 'Tuple', 'Optional', 'Union', 'Any', 'Callable', 'Deque', 'DefaultDict', 'Iterable', 'Iterator', 'Generator', 'Sequence', 'Mapping', 'FrozenSet', 'Type', 'Hashable', 'Sized', 'MutableMapping', 'MutableSequence', 'AbstractSet', 'MutableSet', 'NoReturn', 'ClassVar', 'Final', 'Literal', 'Self', 'OrderedDict', 'ChainMap', 'Awaitable', 'Coroutine', 'Reversible', 'Collection', 'Container', 'SupportsInt', 'Annotated']) typing[n] = alias('typing.' + n);
  typing.Counter = alias('typing.Counter');
  Object.assign(typing, { TypeVar: (n) => alias(n), cast: (t, v) => v, overload: f => f, final: f => f, NamedTuple: alias('typing.NamedTuple'), TYPE_CHECKING: false, get_type_hints: () => new PyDict(), Protocol: alias('typing.Protocol'), TypedDict: alias('typing.TypedDict'), NewType: (n, t) => bf(n, x => x) });
  mod('typing', typing);
  mod('collections.abc', { Iterable: alias('Iterable'), Iterator: alias('Iterator'), Mapping: alias('Mapping'), Sequence: alias('Sequence'), Callable: alias('Callable'), Hashable: alias('Hashable') });
  R.MODS.collections.d.abc = R.MODS['collections.abc'];

  // operator
  const itemgetter = bf('itemgetter', (...ks) => bf('itemgetter', o => ks.length === 1 ? R.gi(o, ks[0]) : tu(ks.map(k => R.gi(o, k)))));
  const attrgetter = bf('attrgetter', (...ns) => { const get = (o, n) => n.split('.').reduce((v, p) => R.ga(v, p), o); return bf('attrgetter', o => ns.length === 1 ? get(o, ns[0]) : tu(ns.map(n => get(o, n)))); });
  const methodcaller = bf('methodcaller', (n, ...args) => bf('methodcaller', o => R.callm(o, n, ...args)));
  mod('operator', { itemgetter, attrgetter, methodcaller, add: R.add, sub: R.sub, mul: R.mul, truediv: R.div, floordiv: R.fdiv, mod: R.mod, pow: R.pow, neg: R.neg, pos: R.pos, abs: B.abs, lt: R.lt, le: R.le, gt: R.gt, ge: R.ge, eq: R.eq, ne: R.ne, not_: x => !tr(x), truth: x => tr(x), and_: R.band, or_: R.bor, xor: R.bxor, invert: R.inv, lshift: R.lsh, rshift: R.rsh, getitem: R.gi, setitem: (o, k, v) => { R.si(o, k, v); return null; }, delitem: (o, k) => { R.di(o, k); return null; }, contains: (a, b) => R.inn(b, a), index: x => asIdx(x), is_: (a, b) => a === b, is_not: (a, b) => a !== b, concat: R.add, iadd: R.iadd });
  for (const [k, v] of Object.entries(R.MODS.operator.d)) if (typeof v === 'function' && !v.$n) bf(k, v);

  // time
  mod('time', { time: () => F(Date.now() / 1000), perf_counter: () => F(R.now() / 1000), perf_counter_ns: () => Math.round(R.now() * 1e6), monotonic: () => F(R.now() / 1000), process_time: () => F(R.now() / 1000), sleep: () => null, time_ns: () => norm(BigInt(Date.now()) * 1000000n) });

  // json
  const toJson = (v, o, lvl) => {
    const ind = o.indent, nl = ind !== null ? '\n' + ' '.repeat(ind * (lvl + 1)) : '', end = ind !== null ? '\n' + ' '.repeat(ind * lvl) : '';
    const item = o.sep[0], kv = o.sep[1];
    if (v === null) return 'null'; if (v === true) return 'true'; if (v === false) return 'false';
    if (typeof v === 'number' || typeof v === 'bigint') return String(v);
    if (v instanceof PyFloat) { const x = v.v; if (x !== x) return 'NaN'; if (!Number.isFinite(x)) return x > 0 ? 'Infinity' : '-Infinity'; return R.floatRepr(x); }
    if (typeof v === 'string') { const s = JSON.stringify(v); return o.ascii ? s.replace(/[\u007f-￿]/g, c => '\\u' + c.charCodeAt(0).toString(16).padStart(4, '0')) : s; }
    if (Array.isArray(v) || v instanceof PyTuple) { const a = Array.isArray(v) ? v : v.a; if (!a.length) return '[]'; return '[' + nl + a.map(x => toJson(x, o, lvl + 1)).join(item + nl) + end + ']'; }
    if (v instanceof PyDict) {
      let items = [...v.items()];
      if (o.sort) items.sort((a, b) => R.lt(a[0], b[0]) ? -1 : 1);
      if (!items.length) return '{}';
      return '{' + nl + items.map(([k, x]) => { const ks = typeof k === 'string' ? k : k === null ? 'null' : k === true ? 'true' : k === false ? 'false' : isInt(k) ? String(k) : k instanceof PyFloat ? R.floatRepr(k.v) : (() => { throw E('TypeError', `keys must be str, int, float, bool or None, not ${tn(k)}`); })(); return toJson(ks, o, lvl + 1) + kv + toJson(x, o, lvl + 1); }).join(item + nl) + end + '}';
    }
    if (o.def) return toJson(o.def(v), o, lvl);
    throw E('TypeError', `Object of type ${tn(v)} is not JSON serializable`);
  };
  const fromJs = v => { if (v === null || typeof v === 'boolean' || typeof v === 'string') return v; if (typeof v === 'number') return Number.isInteger(v) && !Object.is(v, -0) ? v : F(v); if (Array.isArray(v)) return v.map(fromJs); const d = new PyDict(); for (const k of Object.keys(v)) d.set(k, fromJs(v[k])); return d; };
  mod('json', {
    dumps: (...a) => { const [p, k] = kws(a); const indent = kget(k, 'indent', null); const seps = kget(k, 'separators', null); return toJson(p[0], { indent: indent === null ? null : asIdx(indent), sort: tr(kget(k, 'sort_keys', false)), ascii: tr(kget(k, 'ensure_ascii', true)), sep: seps !== null ? listOf(seps) : indent !== null ? [',', ': '] : [', ', ': '], def: kget(k, 'default', null) !== null ? cf(k.default) : null }, 0); },
    loads: s => { try { return fromJs(JSON.parse(s, (k, v) => v)); } catch (e) { throw E('ValueError', 'Expecting value: ' + e.message); } },
  });

  // statistics（常用的几个）
  mod('statistics', {
    mean: it => { const a = listOf(it); if (!a.length) throw E('ValueError', 'mean requires at least one data point'); const s = a.reduce((x, y) => R.add(x, y), 0); return a.every(isInt) && R.mod(s, a.length) === 0 ? R.fdiv(s, a.length) : R.div(s, a.length); },
    median: it => { const a = sortArr(listOf(it)); if (!a.length) throw E('ValueError', 'no median for empty data'); const n = a.length; return n % 2 ? a[n >> 1] : R.div(R.add(a[n / 2 - 1], a[n / 2]), 2); },
    mode: it => { const c = new PyCounter(); counterAdd(c, it, 1); if (!c.m.size) throw E('ValueError', 'no mode for empty data'); return mostCommon(c)[0].a[0]; },
    pstdev: it => { const a = listOf(it).map(x => R.tofl(x)); const m = a.reduce((x, y) => x + y, 0) / a.length; return F(Math.sqrt(a.reduce((s, x) => s + (x - m) ** 2, 0) / a.length)); },
    stdev: it => { const a = listOf(it).map(x => R.tofl(x)); const m = a.reduce((x, y) => x + y, 0) / a.length; return F(Math.sqrt(a.reduce((s, x) => s + (x - m) ** 2, 0) / (a.length - 1))); },
  });

  // re：Python 正则 → JS 正则（常用写法）
  const reCls = R.mkClass('Pattern', 're.Pattern', [], Object.create(null), { mod: 're' });
  const matchCls = R.mkClass('Match', 're.Match', [], Object.create(null), { mod: 're' });
  const FLAGS = { I: 2, IGNORECASE: 2, M: 8, MULTILINE: 8, S: 16, DOTALL: 16, X: 64, VERBOSE: 64, A: 256, ASCII: 256 };
  const toJsRe = (pat, flags) => {
    if (pat instanceof Inst && pat.$re) return { src: pat.$src, fl: pat.$fl, groups: pat.$groups };
    let p = String(pat), fl = flags ? Number(flags) : 0;
    const inl = /^\(\?([aiLmsux]+)\)/.exec(p);
    if (inl) { for (const c of inl[1]) fl |= { i: 2, m: 8, s: 16, x: 64, a: 256 }[c] || 0; p = p.slice(inl[0].length); }
    if (fl & 64) p = p.replace(/\\#/g, '\u0000').replace(/#.*$/gm, '').replace(/\s+/g, '').replace(/\u0000/g, '\\#');
    p = p.replace(/\(\?P<(\w+)>/g, '(?<$1>').replace(/\(\?P=(\w+)\)/g, '\\k<$1>').replace(/\\A/g, '^').replace(/\\Z/g, '$(?![\\s\\S])');
    let jf = 'u'; if (fl & 2) jf += 'i'; if (fl & 8) jf += 'm'; if (fl & 16) jf += 's';
    if (!(fl & 256)) p = p.replace(/\\w/g, '[\\p{L}\\p{N}_]').replace(/\\W/g, '[^\\p{L}\\p{N}_]').replace(/\\d/g, '\\p{Nd}').replace(/\\D/g, '\\P{Nd}');
    return { src: p, fl: jf, orig: String(pat) };
  };
  const compileRe = (pat, flags) => {
    if (pat instanceof Inst && pat.$re) return pat;
    const r = toJsRe(pat, flags);
    let re; try { re = new RegExp(r.src, r.fl + 'g'); } catch (e) { throw E('ValueError', '正则写法不支持或有误: ' + e.message); }
    const o = Object.create(reCls.$p); o.$re = re; o.$src = r.src; o.$fl = r.fl; o.pattern = String(pat); o.flags = flags ? Number(flags) : 0; o.groups = (new RegExp(r.src + '|', r.fl)).exec('').length - 1;
    return o;
  };
  const mkMatch = (m, s, pat) => { const o = Object.create(matchCls.$p); o.$m = m; o.string = s; o.re = pat; o.pos = 0; o.endpos = s.length; return o; };
  const grp = (self, g) => { const m = self.$m; if (typeof g === 'string') { if (!m.groups || !(g in m.groups)) throw E('IndexError', 'no such group'); const v = m.groups[g]; return v === undefined ? null : v; } const i = asIdx(g); if (i < 0 || i >= m.length) throw E('IndexError', 'no such group'); const v = m[i]; return v === undefined ? null : v; };
  const MP = matchCls.$p;
  const mm = (n, f) => { f.$n = n; f.$meth = true; MP[n] = f; };
  mm('group', (self, ...g) => g.length === 0 ? grp(self, 0) : g.length === 1 ? grp(self, g[0]) : tu(g.map(x => grp(self, x))));
  mm('groups', (self, d) => tu([...self.$m].slice(1).map(v => v === undefined ? (d === undefined ? null : d) : v)));
  mm('groupdict', (self, d) => { const o = new PyDict(); const g = self.$m.groups || {}; for (const k of Object.keys(g)) o.set(k, g[k] === undefined ? (d === undefined ? null : d) : g[k]); return o; });
  const gpos = (self, g) => { const i = g === undefined ? 0 : asIdx(g); if (i === 0) return [self.$m.index, self.$m.index + self.$m[0].length]; const v = self.$m[i]; if (v === undefined) return [-1, -1]; const idx = self.$m.indices ? self.$m.indices[i] : null; if (idx) return idx; const k = self.string.indexOf(v, self.$m.index); return [k, k + v.length]; };
  mm('start', (self, g) => gpos(self, g)[0]); mm('end', (self, g) => gpos(self, g)[1]); mm('span', (self, g) => tu(gpos(self, g)));
  mm('__getitem__', (self, g) => grp(self, g)); mm('__bool__', () => true);
  mm('__repr__', self => `<re.Match object; span=(${gpos(self)[0]}, ${gpos(self)[1]}), match=${R.repr(self.$m[0])}>`);
  const reExec = (p, s, pos, mode) => {
    const src = mode === 'full' ? `^(?:${p.$src})$` : mode === 'match' ? `^(?:${p.$src})` : p.$src;
    const re = new RegExp(src, p.$fl + 'd' + (mode === 'search' ? 'g' : ''));
    if (mode === 'search') { re.lastIndex = pos || 0; const m = re.exec(s); return m ? mkMatch(m, s, p) : null; }
    const sub2 = s.slice(pos || 0); const m = re.exec(sub2);
    if (!m) return null; if (pos) m.index += pos; return mkMatch(m, s, p);
  };
  const replFn = (repl, p) => {
    if (typeof repl === 'string') {
      return m => repl.replace(/\\(\d+)|\\g<(\w+)>|\\(.)/g, (all, d, n, c) => { if (d !== undefined) return m[+d] ?? ''; if (n !== undefined) return (/^\d+$/.test(n) ? m[+n] : m.groups[n]) ?? ''; return { n: '\n', t: '\t', '\\': '\\', r: '\r' }[c] ?? '\\' + c; });
    }
    const f = cf(repl); return (m, s) => { const r = f(mkMatch(m, s, p)); if (typeof r !== 'string') throw E('TypeError', `expected str instance, ${tn(r)} found`); return r; };
  };
  const reSub = (p, repl, s, count) => {
    const f = replFn(repl, p); const re = new RegExp(p.$src, p.$fl + 'g'); let n = 0, out = '', last = 0, m;
    const lim = count === undefined || count === 0 ? Infinity : asIdx(count);
    while (n < lim && (m = re.exec(s))) { out += s.slice(last, m.index) + f(m, s); last = m.index + m[0].length; n++; if (m[0] === '') re.lastIndex++; }
    return [out + s.slice(last), n];
  };
  const PP = reCls.$p;
  const pm = (n, f) => { f.$n = n; f.$meth = true; PP[n] = f; };
  pm('match', (self, s, pos) => reExec(self, s, pos, 'match'));
  pm('fullmatch', (self, s, pos) => reExec(self, s, pos, 'full'));
  pm('search', (self, s, pos) => reExec(self, s, pos, 'search'));
  pm('findall', (self, s) => { const re = new RegExp(self.$src, self.$fl + 'g'); const out = []; let m; while ((m = re.exec(s))) { out.push(m.length === 1 ? m[0] : m.length === 2 ? (m[1] ?? '') : tu([...m].slice(1).map(v => v ?? ''))); if (m[0] === '') re.lastIndex++; } return out; });
  pm('finditer', (self, s) => { const re = new RegExp(self.$src, self.$fl + 'gd'); const out = []; let m; while ((m = re.exec(s))) { out.push(mkMatch(m, s, self)); if (m[0] === '') re.lastIndex++; } return new ArrIt(out); });
  pm('sub', (self, repl, s, count) => reSub(self, repl, s, count)[0]);
  pm('subn', (self, repl, s, count) => tu(reSub(self, repl, s, count)));
  pm('split', (self, s, max) => { const re = new RegExp(self.$src, self.$fl + 'g'); const out = []; let last = 0, m, n = 0; const lim = max === undefined || max === 0 ? Infinity : asIdx(max); while (n < lim && (m = re.exec(s))) { if (m[0] === '' && m.index === last && m.index !== 0 && false) { re.lastIndex++; continue; } out.push(s.slice(last, m.index), ...[...m].slice(1).map(v => v ?? null)); last = m.index + m[0].length; n++; if (m[0] === '') re.lastIndex++; } out.push(s.slice(last)); return out; });
  const reF = n => (pat, ...a) => { const fl = n === 'sub' || n === 'subn' ? a[3] : n === 'split' ? a[2] : a[1]; const p = compileRe(pat, n === 'sub' || n === 'subn' || n === 'split' ? fl : a[a.length - 1] !== undefined && a.length > 1 ? a[1] : undefined); return PP[n](p, ...(n === 'sub' || n === 'subn' ? a.slice(0, 3) : n === 'split' ? a.slice(0, 2) : [a[0]])); };
  const remod = { compile: (p, f) => compileRe(p, f), escape: s => s.replace(/[.*+?^${}()|[\]\\\-#&~\s]/g, '\\$&'), error: T.ValueError, Pattern: reCls, Match: matchCls };
  for (const n of ['match', 'fullmatch', 'search', 'findall', 'finditer', 'sub', 'subn', 'split']) remod[n] = reF(n);
  Object.assign(remod, FLAGS);
  mod('re', remod);

  // dataclasses 等不支持的模块给明确提示
  for (const n of ['numpy', 'pandas', 'sortedcontainers', 'dataclasses', 'decimal', 'fractions', 'os', 'io', 'array', 'threading', 'asyncio']) {
    R.MODS[n] = () => { throw E('ModuleNotFoundError', `No module named '${n}'（这个在线环境只带常用标准库）`); };
  }
}

;
/* ===== minipy · 判题内核（对应原来的 judge.py，输入输出格式不变） ===== */
function pyHarness(R) {
  const { T, E, tn, PyFloat, PyTuple, PyDict, PySet, PyDeque, Inst, KW } = R;
  const F = R.F, tu = R.tu, STOP = R.S;

  const PRELUDE = `class ListNode:
    def __init__(self, val=0, next=None):
        self.val = val
        self.next = next
    def __repr__(self):
        return 'ListNode(%r)' % (self.val,)

class TreeNode:
    def __init__(self, val=0, left=None, right=None):
        self.val = val
        self.left = left
        self.right = right
    def __repr__(self):
        return 'TreeNode(%r)' % (self.val,)

class Node:
    def __init__(self, val=0, neighbors=None, next=None, random=None):
        self.val = val
        self.neighbors = neighbors if neighbors is not None else []
        self.next = next
        self.random = random
    def __repr__(self):
        return 'Node(%r)' % (self.val,)

class UserErr(Exception):
    pass
`;
  const PG = R.newNS();
  R.compileMod(PRELUDE, '<prelude>')(R, PG);
  const { ListNode, TreeNode, Node, UserErr } = PG;
  const uerr = msg => R.newInst(UserErr, [msg]);
  const ga = R.ga, has = (o, n) => { try { ga(o, n); return true; } catch (e) { if (e instanceof Inst && R.em(e, T.AttributeError)) return false; throw e; } };

  // PRE_FULL：题目环境默认帮你 import 好的名字
  const PRE = Object.create(null), PRE_OA = Object.create(null);
  const take = (modName, names, dst) => { const m = R.imp(modName); for (const n of names) dst[n] = m.d[n]; };
  const typing = R.imp('typing');
  for (const k of Object.keys(typing.d)) { PRE[k] = typing.d[k]; PRE_OA[k] = typing.d[k]; }
  for (const m of ['collections', 'heapq', 'bisect', 'math', 'itertools', 'functools', 'string', 're', 'random']) PRE[m] = R.imp(m);
  take('collections', ['Counter', 'defaultdict', 'deque', 'OrderedDict', 'namedtuple'], PRE);
  take('heapq', ['heappush', 'heappop', 'heapify', 'heappushpop', 'heapreplace', 'nlargest', 'nsmallest'], PRE);
  take('bisect', ['bisect_left', 'bisect_right', 'insort', 'bisect'], PRE);
  take('functools', ['lru_cache', 'cache', 'reduce', 'cmp_to_key', 'partial'], PRE);
  take('itertools', ['accumulate', 'permutations', 'combinations', 'product', 'groupby', 'chain', 'zip_longest', 'pairwise', 'islice'], PRE);
  take('math', ['inf', 'gcd', 'sqrt', 'ceil', 'floor', 'log', 'log2', 'comb', 'factorial', 'isqrt', 'prod'], PRE);
  const freshNs = oa => { const g = R.newNS(); g.ListNode = ListNode; g.TreeNode = TreeNode; g.Node = Node; Object.assign(g, oa ? PRE_OA : PRE); return g; };
  R.freshNs = freshNs;

  // JSON → Python 值
  const py = v => {
    if (v === null || typeof v === 'boolean' || typeof v === 'string') return v;
    if (typeof v === 'number') return Number.isInteger(v) ? (Math.abs(v) <= R.MAXS ? v : BigInt(v)) : F(v);
    if (Array.isArray(v)) return v.map(py);
    if (typeof v === 'object') { const d = new PyDict(); for (const k of Object.keys(v)) d.set(k, py(v[k])); return d; }
    return v;
  };

  /* ---------- 数据结构转换 ---------- */
  const mk_ll = a => { a = R.listOf(a); let h = null; for (let i = a.length - 1; i >= 0; i--) h = ListNode(a[i], h); return h; };
  const ll_list = (h, cap = 200000) => { const out = []; let n = 0; while (h !== null) { out.push(ga(h, 'val')); h = ga(h, 'next'); if (++n > cap) throw uerr('返回的链表成环了（或者长得离谱）：检查有没有把某个 next 指回前面的节点'); } return out; };
  const mk_cycle = (a, pos) => { const h = mk_ll(a); if (pos >= 0 && h) { const nodes = []; for (let t = h; t !== null; t = t.next) nodes.push(t); nodes[nodes.length - 1].next = nodes[pos]; } return h; };
  const mk_tree = a => {
    a = R.listOf(a);
    if (!a.length || a[0] === null) return null;
    const root = TreeNode(a[0]); const q = [root]; let qi = 0, i = 1;
    while (qi < q.length && i < a.length) {
      const n = q[qi++];
      if (i < a.length && a[i] !== null) { n.left = TreeNode(a[i]); q.push(n.left); } i++;
      if (i < a.length && a[i] !== null) { n.right = TreeNode(a[i]); q.push(n.right); } i++;
    }
    return root;
  };
  const tree_list = (r, cap = 300000) => {
    if (r === null) return [];
    const out = [], q = [r]; let qi = 0, n = 0;
    while (qi < q.length) {
      const x = q[qi++];
      if (x === null) { out.push(null); continue; }
      if (++n > cap) throw uerr('返回的树里有环（某个节点被挂了两次）');
      out.push(ga(x, 'val')); q.push(ga(x, 'left')); q.push(ga(x, 'right'));
    }
    while (out.length && out[out.length - 1] === null) out.pop();
    return out;
  };
  const find_node = (root, v) => { const st = [root]; while (st.length) { const x = st.pop(); if (x === null) continue; if (R.eq(ga(x, 'val'), v)) return x; st.push(ga(x, 'right')); st.push(ga(x, 'left')); } return null; };
  const mk_graph = adj => { adj = R.listOf(adj); if (!adj.length) return null; const nodes = adj.map((_, i) => Node(i + 1)); adj.forEach((nb, i) => { nodes[i].neighbors = R.listOf(nb).map(j => nodes[j - 1]); }); return nodes[0]; };
  const graph_adj = (n0, orig) => {
    if (n0 === null) return [];
    const seen = new Map(); const q = [n0]; let qi = 0; seen.set(R.idOf(n0), n0);
    while (qi < q.length) { const x = q[qi++]; for (const y of R.listOf(ga(x, 'neighbors'))) { const k = R.idOf(y); if (!seen.has(k)) { seen.set(k, y); q.push(y); } } }
    if (orig && orig !== null && [...seen.keys()].some(i => orig.has(i))) throw uerr('克隆图里混进了原图的节点：要 new 新节点，不能直接复用原节点');
    const nodes = R.sortArr([...seen.values()], z => ga(z, 'val'), false);
    return nodes.map(x => R.listOf(ga(x, 'neighbors')).map(y => ga(y, 'val')));
  };
  const mk_rand_list = pairs => { pairs = R.listOf(pairs).map(p => R.listOf(p)); const nodes = pairs.map(([v]) => Node(v)); pairs.forEach(([, r], i) => { if (i + 1 < nodes.length) nodes[i].next = nodes[i + 1]; nodes[i].random = r !== null ? nodes[r] : null; }); return nodes.length ? nodes[0] : null; };
  const rand_list_pairs = (h, orig) => {
    const nodes = []; let t = h;
    while (t !== null) { if (orig && orig !== null && orig.has(R.idOf(t))) throw uerr('复制出来的链表里混进了原链表的节点：每个节点都要新建'); nodes.push(t); t = ga(t, 'next'); if (nodes.length > 100000) throw uerr('链表成环了'); }
    const idx = new Map(nodes.map((x, i) => [x, i]));
    return nodes.map(x => { const r = ga(x, 'random'); if (r !== null && !idx.has(r)) throw uerr('random 指向了原链表的节点：random 也要指向新节点'); return [ga(x, 'val'), r !== null ? idx.get(r) : null]; });
  };
  const CONV = { '': v => v, L: v => mk_ll(v), T: v => mk_tree(v), G: v => mk_graph(v), R: v => mk_rand_list(v), LL: v => R.listOf(v).map(x => mk_ll(x)) };
  const conv_args = (raw, conv) => {
    raw = R.deepcopy(raw);
    if (!conv || !conv.length) return raw;
    const out = [];
    raw.forEach((v, i) => {
      const c = i < conv.length ? conv[i] : '';
      if (c.startsWith('N')) out.push(find_node(out[+(c.slice(1) || 0)], v));
      else out.push(CONV[c](v));
    });
    return out;
  };
  const isTree = v => v instanceof Inst && has(v, 'left') && has(v, 'right') && has(v, 'val');
  const isLL = v => v instanceof Inst && has(v, 'next') && has(v, 'val') && !has(v, 'neighbors');
  const norm = (v, d = 0) => {
    if (d > 60) return v;
    if (Array.isArray(v)) return v.map(x => norm(x, d + 1));
    if (v instanceof PyTuple) return v.a.map(x => norm(x, d + 1));
    if (v instanceof Inst) { if (isTree(v)) return tree_list(v); if (isLL(v)) return ll_list(v); return v; }
    if (v instanceof PySet) return R.sortArr([...v.m.values()].map(x => norm(x, d + 1)), kfn, false);
    if (v instanceof PyDeque) return v.arr().map(x => norm(x, d + 1));
    if (v instanceof PyDict) { const o = new PyDict(); for (const [k, x] of v.items()) o.set(k, norm(x, d + 1)); return o; }
    return v;
  };
  // _k：排序 / 比较用的稳定字符串
  const jkey = v => {
    if (v === null) return 'null';
    if (v === true) return 'true'; if (v === false) return 'false';
    if (typeof v === 'number' || typeof v === 'bigint') return String(v);
    if (v instanceof PyFloat) return Number.isFinite(v.v) ? R.floatRepr(v.v) : v.v !== v.v ? 'NaN' : v.v > 0 ? 'Infinity' : '-Infinity';
    if (typeof v === 'string') return JSON.stringify(v).replace(/[\u007f-￿]/g, c => '\\u' + c.charCodeAt(0).toString(16).padStart(4, '0'));
    if (Array.isArray(v)) return '[' + v.map(jkey).join(', ') + ']';
    if (v instanceof PyTuple) return '[' + v.a.map(jkey).join(', ') + ']';
    if (v instanceof PyDict) { const items = [...v.items()].map(([k, x]) => [typeof k === 'string' ? k : jkey(k), x]).sort((a, b) => a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0); return '{' + items.map(([k, x]) => JSON.stringify(k) + ': ' + jkey(x)).join(', ') + '}'; }
    return JSON.stringify(R.str(v));
  };
  const kfn = R.fn({ n: '_k', q: '_k', a: ['v'], d: [], va: null, ko: [], kd: [], kw: null, po: 0, ln: 0, f: '<harness>' }, v => { try { return jkey(v); } catch (e) { return R.repr(v); } });
  const feq = (a, b) => {
    const na = (typeof a === 'number' || typeof a === 'bigint' || a instanceof PyFloat), nb = (typeof b === 'number' || typeof b === 'bigint' || b instanceof PyFloat);
    if (na && nb) {
      const x = R.tofl(a), y = R.tofl(b);
      if (!Number.isFinite(x) || !Number.isFinite(y)) return x === y;
      return Math.abs(x - y) <= 1e-5 * Math.max(1, Math.abs(y));
    }
    if (Array.isArray(a) && Array.isArray(b)) return a.length === b.length && a.every((x, i) => feq(x, b[i]));
    return R.eq(a, b);
  };
  const sortK = a => R.sortArr(a.slice(), kfn, false);
  const compare = (cmp, got, exp) => {
    if (cmp === 'float') return feq(got, exp);
    if (cmp === 'sort') { if (!Array.isArray(got)) return false; return R.eq(sortK(got), sortK(R.listOf(exp))); }
    if (cmp === 'sort2') { if (!Array.isArray(got) || !got.every(Array.isArray)) return false; const f = L => sortK(L.map(x => sortK(R.listOf(x)))); return R.eq(f(got), f(R.listOf(exp))); }
    if (cmp === 'sortin') { if (!Array.isArray(got) || got.length !== R.len(exp)) return false; const e = R.listOf(exp); return got.every((g, i) => Array.isArray(g) && R.eq(sortK(g), sortK(R.listOf(e[i])))); }
    return R.eq(got, exp);
  };

  /* ---------- 显示 ---------- */
  const rep = v => { let s; try { s = R.repr(v); } catch (e) { s = '<?>'; } return s.length <= 100 ? s : s.slice(0, 100) + '…'; };
  const J = (v, d = 0) => {
    if (v === null || v === undefined || typeof v === 'boolean') return v === undefined ? null : v;
    if (typeof v === 'number') return v;
    if (typeof v === 'bigint') return { __r: String(v) };
    if (v instanceof PyFloat) return Number.isFinite(v.v) ? v.v : { __r: R.floatRepr(v.v) };
    if (typeof v === 'string') return v.length <= 120 ? v : v.slice(0, 120) + '…';
    if (d > 3) return { __r: rep(v) };
    if (Array.isArray(v)) { const r = v.slice(0, 48).map(x => J(x, d + 1)); if (v.length > 48) r.push({ __r: `…共 ${v.length} 项` }); return r; }
    if (v instanceof PyTuple) return { __tu: v.a.slice(0, 24).map(x => J(x, d + 1)) };
    if (v instanceof PyDeque) return { __dq: v.arr().slice(0, 40).map(x => J(x, d + 1)) };
    if (v instanceof PySet) { let items = [...v.m.values()]; try { items = R.sortArr(items.slice(), null, false); } catch (e) {} return { __s: items.slice(0, 40).map(x => J(x, d + 1)), n: v.m.size }; }
    if (v instanceof PyDict) return { __d: [...v.items()].slice(0, 30).map(([a, b]) => [J(a, d + 1), J(b, d + 1)]), n: v.m.size };
    if (v instanceof Inst) {
      if (has(v, 'left') && has(v, 'right') && has(v, 'val')) return { __tn: J(ga(v, 'val'), 9) };
      if (has(v, 'val') && has(v, 'next')) {
        const vals = [], ids = new Set(); let t = v, cyc = false;
        while (t !== null && t !== undefined && vals.length < 24) {
          if (!(t instanceof Inst)) break;
          if (ids.has(t)) { cyc = true; break; }
          ids.add(t); vals.push(J(has(t, 'val') ? ga(t, 'val') : null, 9)); t = has(t, 'next') ? ga(t, 'next') : null;
        }
        return { __ll: vals, cyc, more: t !== null && t !== undefined && !cyc };
      }
    }
    return { __r: rep(v) };
  };
  R.J = J;
  // json.dumps(..., ensure_ascii=False, separators=(', ', ': '), default=_rep)
  const jdump = v => {
    if (v === null) return 'null'; if (v === true) return 'true'; if (v === false) return 'false';
    if (typeof v === 'number' || typeof v === 'bigint') return String(v);
    if (v instanceof PyFloat) return v.v !== v.v ? 'NaN' : v.v === Infinity ? 'Infinity' : v.v === -Infinity ? '-Infinity' : R.floatRepr(v.v);
    if (typeof v === 'string') return JSON.stringify(v);
    if (Array.isArray(v)) return '[' + v.map(jdump).join(', ') + ']';
    if (v instanceof PyTuple) return '[' + v.a.map(jdump).join(', ') + ']';
    if (v instanceof PyDict) return '{' + [...v.items()].map(([k, x]) => { let ks; if (typeof k === 'string') ks = k; else if (k === null) ks = 'null'; else if (k === true) ks = 'true'; else if (k === false) ks = 'false'; else if (typeof k === 'number' || typeof k === 'bigint') ks = String(k); else if (k instanceof PyFloat) ks = R.floatRepr(k.v); else throw new Error('bad key'); return JSON.stringify(ks) + ': ' + jdump(x); }).join(', ') + '}';
    return JSON.stringify(rep(v));
  };
  const short = (v, n = 360) => {
    let s;
    try { s = jdump(v instanceof PyDict ? v : norm(v)); } catch (e) { s = rep(v); }
    s = s.replace(/NaN/g, 'nan').replace(/Infinity/g, 'inf');
    return s.length <= n ? s : s.slice(0, n) + ` …（共 ${s.length} 字符）`;
  };

  /* ---------- 报错翻译 ---------- */
  const syn_hint = (m, t) => {
    m = m || ''; t = t || '';
    if ([...'，：（）；【】“”‘’'].some(c => t.includes(c))) return '这一行用了中文标点（，：（）；“”），全部改成英文半角符号。';
    if (m.includes("expected ':'")) return '这一行末尾少了冒号 :（if / for / while / def / else / elif 后面都要冒号）。';
    if (m.includes("Maybe you meant '==' or ':='") || (t.includes('=') && /^\s*(if |while |elif )/.test(t))) return '条件里判断相等要用 ==；一个 = 是赋值。';
    if (m.includes('unexpected indent')) return '这一行缩进多了：和同一层的代码对齐（每层 4 个空格）。';
    if (m.includes('expected an indented block')) return 'if / for / def 的下一行必须缩进（至少写一个 pass 占位）。';
    if (m.includes('unindent does not match') || m.includes('inconsistent use of tabs')) return '缩进对不齐：同一层必须用一样多的空格，别混用 Tab 和空格。';
    if (m.includes('was never closed')) return '括号没关上：数一数 ( [ { 和 ) ] } 是不是一样多。';
    if (m.includes('unmatched') || m.includes('does not match opening')) return '括号配对错了：多了一个右括号，或者 ( ] 这种配错。';
    if (m.includes('unterminated string') || m.includes('EOL while scanning')) return '字符串的引号没关上。';
    if (m.includes("'return' outside function")) return 'return 跑到函数外面去了：检查缩进，return 要在 def 的代码块里。';
    if (m.includes('cannot assign to')) return '等号左边不能是表达式。如果你想比较，用 ==。';
    if (m.includes('invalid character')) return '有非法字符（常见：中文标点、全角空格）。';
    if (m.includes('invalid decimal literal')) return '数字和字母连在一起了（比如 2n）：乘法要写 2 * n。';
    if (m.includes('Perhaps you forgot a comma')) return '这里好像少了逗号。';
    if (m.includes("'break' outside loop") || m.includes("'continue' not properly in loop")) return 'break / continue 只能写在循环里面：检查缩进。';
    if (m.includes('暂不支持') || m.includes('不支持')) return '这是在线环境暂不支持的写法，换一种常规写法就行。';
    return '语法错误：仔细看这一行和它上一行（经常是上一行少了括号或冒号）。';
  };
  const NEED_IMPORT = ['heappush', 'heappop', 'heapify', 'deque', 'Counter', 'defaultdict', 'bisect_left', 'bisect_right', 'heapq', 'collections', 'bisect', 'OrderedDict', 'inf', 'lru_cache', 'cache', 'math', 'List', 'Optional'];
  const rt_hint = (name, m, lt, oa) => {
    m = m || ''; lt = lt || '';
    const q1 = () => m.includes("'") ? m.split("'")[1] : '';
    switch (name) {
      case 'IndexError':
        if (m.includes('pop from empty list') || m.includes('pop from an empty deque')) return '对空的栈 / 队列 pop 了：pop 之前先判断 if stack: 或 while q:。';
        if (m.includes('index out of range') && lt.includes('heap')) return '堆是空的还在取 heap[0] / heappop：先判断 if heap:。';
        if (m.includes('string index')) return '字符串下标越界：看看 i 的范围，尤其是 i + 1、i - 1。';
        return '下标越界：访问了不存在的位置。检查 range 的上界、while 里的 < 和 <=、i+1 / i-1，还有空数组。';
      case 'KeyError': return `字典里没有键 ${m}：用 d.get(k, 0)，或者 defaultdict(int)，或者先 if k in d。`;
      case 'UnboundLocalError': { const v = q1() || '它'; return `${v} 在赋值之前就被读了：函数里对外层变量做 +=，Python 会把它当成局部变量。用 nonlocal ${v}，或者改成 self.${v}。`; }
      case 'NameError': {
        const v = q1();
        if (['true', 'false', 'null', 'none', 'nil'].includes(v)) return 'Python 里是 True / False / None（首字母大写）。';
        if (NEED_IMPORT.includes(v)) return oa ? 'OA 环境不会帮你 import：自己在最上面写 import（比如 import heapq / from collections import deque）。' : `${v} 需要先 import。`;
        if (v === 'length' || v === 'size') return 'Python 里取长度用 len(x)。';
        if (['i', 'j', 'l', 'r', 'left', 'right', 'ans', 'res'].includes(v)) return `变量 ${v} 没定义：是不是在循环外面用了循环变量，或者忘了初始化？`;
        if (v === 'self') return '用到了 self 但这里没有 self：方法的第一个参数要写 self，或者这不是类里的方法。';
        return `${v} 没有定义：拼写错误？忘了先赋值？还是定义在了别的函数里？`;
      }
      case 'AttributeError':
        if (m.includes("'NoneType'")) return '你在 None 上取了 .next / .val / .left：指针已经走到头了。访问前先判断 if node:，或者检查 while 条件（比如 while fast and fast.next）。';
        if (m.includes("'list' object has no attribute 'push'")) return 'Python 列表用 append()，不是 push()。';
        if (m.includes("has no attribute 'length'") || m.includes("has no attribute 'size'")) return 'Python 里取长度用 len(x)。';
        if (m.includes("'list' object has no attribute 'add'")) return '列表用 append()，集合 set 才用 add()。';
        if (m.includes("'set' object has no attribute 'append'")) return '集合 set 用 add()，列表才用 append()。';
        if (m.includes("'str' object has no attribute 'append'")) return '字符串不能 append（不可变）：先用列表收集，最后 "".join(列表)。';
        if (m.includes("'dict' object has no attribute 'append'")) return '字典没有 append：想要“一个键对应一串值”，用 defaultdict(list)，然后 d[k].append(x)。';
        if (m.includes("'list' object has no attribute 'popleft'")) return 'popleft 是 deque 的方法：q = deque()，不是 q = []。';
        if (m.includes("'Solution' object has no attribute")) return '你用了 self.xxx 但从没给它赋值：先在方法里写 self.xxx = 初始值。';
        return '这个对象没有这个方法 / 属性：变量的类型可能和你以为的不一样。';
      case 'TypeError':
        if (m.includes("'NoneType' object is not subscriptable")) return '你对 None 用了 [ ]：某个变量是 None。注意 list.sort() 返回 None（要新列表用 sorted(x)）；或者某个函数忘了 return。';
        if (m.includes("'NoneType' object is not iterable")) return '你在遍历 None：是不是函数忘了 return，或者用了 x = x.sort()？';
        if (m.includes("not supported between instances of 'ListNode'") || m.includes("not supported between instances of 'TreeNode'") || m.includes("not supported between instances of 'Node'")) return '堆 / 排序里直接比较了节点对象：放 (node.val, i, node) 进堆，用编号 i 打破平局。';
        if (m.includes("'NoneType' and") || m.includes("and 'NoneType'")) return '有个值是 None 参与了运算：递归函数是不是有一条分支忘了 return？';
        if (m.includes('list indices must be integers')) return '下标不是整数：除法要用 // 整除（mid = (lo + hi) // 2）。';
        if (m.includes('unhashable type')) return '列表 / 字典不能当字典的键，也不能放进 set：转成 tuple(...)，或者用字符串当键。';
        if (m.includes('positional argument') || (m.includes('takes') && m.includes('given'))) return '参数个数对不上：类里的方法第一个参数必须是 self；调用时参数数量也要对。';
        if (m.includes('can only concatenate str')) return '字符串和数字不能直接相加：用 str(x) 转一下。';
        if (m.includes('object is not iterable') && m.includes("'int'")) return 'for x in n 不行：要遍历 0..n-1 写 for x in range(n)。';
        if (m.includes('has no len()')) return '对数字用了 len()：len 只能用在列表 / 字符串 / 字典上。';
        if (m.includes('object is not callable')) return '把一个值当函数调用了：是不是变量名和函数名撞了（比如把 max、len、sum 当变量名）？';
        if (m.includes("'str' object does not support item assignment")) return '字符串不能原地修改：转成列表 list(s)，改完再 "".join()。';
        if (m.includes("'tuple' object does not support item assignment")) return '元组不能修改：用列表。';
        return '类型不对：检查参与运算的变量是不是你以为的类型。';
      case 'RecursionError': return '递归太深 / 无限递归：检查递归出口（base case）有没有写、参数有没有在变小；网格 DFS 记得先标记已访问。';
      case 'ZeroDivisionError': return '除以 0 了：先判断分母。';
      case 'ValueError':
        if (m.includes('empty') && (m.includes('max') || m.includes('min'))) return '对空序列求 max / min：先判断非空，或者写 max(x, default=0)。';
        if (m.includes('not in list')) return 'list.remove / index 的元素不在列表里。';
        if (m.includes('unpack')) return '解包的个数对不上：a, b = x 要求 x 恰好两个元素。';
        if (m.includes('invalid literal for int')) return 'int() 转换失败：字符串里有非数字。';
        return '值不合法：看看报错那一行的参数。';
      case 'MemoryError': return '内存爆了：是不是在无限往列表里加东西？';
      case 'OverflowError': return '数字太大溢出了（一般是浮点数）：能用整数就用整数。';
      case 'SystemError': return '在线解释器内部出错了（不是你的问题）。换个写法试试，或者点“看答案”对照。';
      case 'NotImplementedError': case 'ModuleNotFoundError': return m.includes('不支持') || m.includes('在线环境') ? '这个写法在线环境暂不支持，换常规写法。' : '';
    }
    return '';
  };
  const err_info = (e, lines, oa) => {
    let line = null;
    const tb = e.$tb || [];
    for (let i = 0; i < tb.length; i += 2) if (tb[i] === '<user>') { line = tb[i + 1]; break; }
    const name = e.$c.$n;
    let msg; try { msg = R.str(e); } catch (x) { msg = '?'; }
    const lt = line && line > 0 && line <= lines.length ? lines[line - 1] : '';
    if (e.$c === UserErr) return { err: msg, line, hint: '' };
    if (name === 'RecursionError') msg = 'maximum recursion depth exceeded';
    if (name === 'SystemError' && e.$js && R.debug) msg += '\n' + (e.$js.stack || '');
    return { err: `${name}: ${msg}`, line, hint: rt_hint(name, msg, lt, oa) };
  };
  const synErr = (e, lines) => {
    const ln = e.ln || 1, text = lines[ln - 1] || '';
    return { status: 'CE', line: ln, col: (e.col || 0) + 1, err: `${e.kind === 'SyntaxError' ? 'SyntaxError' : e.kind}: ${e.msg}`.replace(/^(IndentationError|TabError)/, 'SyntaxError'), hint: syn_hint(e.msg, text) };
  };

  /* ---------- 运行 ---------- */
  const compileUser = (code, trace) => R.compileMod(code, '<user>', trace);
  const runCode = (fn, ns) => { R.G = ns; return fn(R, ns); };
  const withLimit = (sec, f) => {
    const old = R.deadline; R.deadline = R.now() + sec * 1000; R.k = 0;
    try { return f(); } finally { R.deadline = old; }
  };
  const nsDict = ns => { const d = new PyDict(); for (const k of Object.keys(ns)) d.set(k, ns[k]); return d; };
  const target = (ns, spec) => {
    const fn = spec.fn, S = ns.Solution;
    if (typeof S === 'function' && S.$t && fn && has(S, fn)) return (...a) => { const o = S(); return R.lm(o, fn)(o, ...a); };
    const f = fn ? ns[fn] : undefined;
    if (typeof f === 'function' && !f.$t) return f;
    if (typeof S === 'function' && S.$t) throw uerr(`class Solution 里找不到 def ${fn}：函数名要和题目给的一模一样（大小写也算）。`);
    throw uerr(`找不到 ${fn}：请保留题目给的 class Solution 和函数名。`);
  };
  const targetPy = R.fn({ n: 'target', q: 'target', a: ['ns', 'spec'], d: [], va: null, ko: [], kd: [], kw: null, po: 0, ln: 0, f: '<harness>' }, (nsd, spec) => {
    const ns = Object.create(null); for (const [k, v] of nsd.items()) ns[k] = v;
    const sp = spec instanceof PyDict ? { fn: spec.get('fn') } : spec;
    const t = target(ns, sp);
    return R.fn({ n: 'call', q: 'call', a: [], d: [], va: 'a', ko: [], kd: [], kw: null, po: 0, ln: 0, f: '<harness>' }, (...a) => t(...a.filter(x => !(x instanceof KW))));
  });
  const call_case = (ns, spec, raw) => {
    const kind = spec.kind || 'fn';
    if (spec.drive) return ns.__drive__(nsDict(ns), raw);
    if (kind === 'design') {
      const [ops, params] = raw;
      const C = ns[ops[0]];
      if (typeof C !== 'function' || !C.$t) throw uerr(`找不到类 ${ops[0]}：类名要和题目一模一样。`);
      const obj = C(...R.deepcopy(params[0]));
      const out = [null];
      for (let i = 1; i < ops.length; i++) {
        if (!has(obj, ops[i])) throw uerr(`类 ${ops[0]} 里没有方法 ${ops[i]}。`);
        out.push(norm(R.lm(obj, ops[i])(obj, ...R.deepcopy(params[i]))));
      }
      return out;
    }
    const f = target(ns, spec);
    const args = conv_args(raw, spec.conv);
    const r = f(...args);
    const ret = spec.ret || '';
    if (ret.startsWith('A')) {
      const k = +(ret.slice(1) || 0);
      if (r !== null && !R.eq(norm(r), norm(args[k]))) throw uerr('题目要求原地修改、不需要 return。你返回了一个新列表，但原数组没变：用 nums[:] = ... 或者直接改 nums[i]。');
      return norm(args[k]);
    }
    if (ret === 'V') return r !== null ? ga(r, 'val') : null;
    if (ret === 'L') return ll_list(r);
    if (ret === 'T') return tree_list(r);
    return norm(r);
  };
  const helper = (name, f) => { f.$n = name; f.$b = true; return f; };
  const install_hooks = (ns, spec) => {
    if (!spec.drive) return;
    const h = R.newNS({
      mk_ll: helper('mk_ll', mk_ll), ll_list: helper('ll_list', ll_list), mk_tree: helper('mk_tree', mk_tree), tree_list: helper('tree_list', tree_list), find_node: helper('find_node', find_node),
      mk_cycle: helper('mk_cycle', mk_cycle), mk_graph: helper('mk_graph', mk_graph), graph_adj: helper('graph_adj', (n, ids) => graph_adj(n, ids instanceof PySet ? new Set([...ids.m.values()]) : null)),
      mk_rand_list: helper('mk_rand_list', mk_rand_list), rand_list_pairs: helper('rand_list_pairs', (h2, ids) => rand_list_pairs(h2, ids instanceof PySet ? new Set([...ids.m.values()]) : null)),
      target: targetPy, norm: helper('norm', v => norm(v)), copy: R.imp('copy'), spec: R.mkdict(['fn', spec.fn || null]), UserErr, ListNode, TreeNode, Node,
    });
    R.compileMod(spec.drive, '<drive>')(R, h);
    ns.__drive__ = h.drive;
  };
  const make_checker = spec => {
    if (!spec.check) return null;
    const h = R.newNS({ math: R.imp('math'), norm: helper('norm', v => norm(v)), json: R.imp('json'), Counter: R.imp('collections').d.Counter, mk_tree: helper('mk_tree', mk_tree), tree_list: helper('tree_list', tree_list), deque: R.imp('collections').d.deque });
    R.compileMod(spec.check, '<check>')(R, h);
    return h.check;
  };
  const OUTCAP = 6000;
  const judge_one = (ns, spec, raw, exp, checker, sec, oa, lines) => {
    R.takeOut(); R.outCap = OUTCAP;
    const t0 = R.now();
    let res;
    try {
      const got = withLimit(sec, () => call_case(ns, spec, raw));
      const ms = R.now() - t0;
      let ok, why = '';
      if (checker) { const ck = checker(R.deepcopy(raw), got, exp); ok = ck === true; why = typeof ck === 'string' ? ck : ''; }
      else ok = compare(spec.cmp || 'eq', got, exp);
      res = { ok, g: short(got), ms: Math.round(ms * 10) / 10 };
      if (why) res.why = why;
    } catch (e0) {
      const e = R.pe(e0);
      if (e.$c === T.TLE) res = { ok: false, tle: true, ms: Math.round((R.now() - t0) * 10) / 10 };
      else if (e.$c === T.StopTrace) throw e;
      else res = { ok: false, re: true, ...err_info(e, lines || [], oa) };
    }
    const o = R.takeOut();
    if (o) res.out = o.length <= 3000 ? o : o.slice(0, 3000) + '\n…（输出太长，已截断）';
    return res;
  };
  const prog = s => { if (R.onProg) R.onProg(s); };

  function do_judge(q) {
    const code = q.code, spec = q.p, oa = !!q.oa, lines = code.split('\n');
    let cc;
    try { cc = compileUser(code); } catch (e) { if (e instanceof PySyntaxErr) return synErr(e, lines); throw e; }
    const ns = freshNs(oa);
    R.takeOut(); R.outCap = OUTCAP;
    try {
      withLimit(q.tl_load || 3, () => runCode(cc, ns));
      install_hooks(ns, spec);
    } catch (e0) {
      const e = R.pe(e0);
      if (e.$c === T.TLE) return { status: 'TLE', err: '代码在定义阶段就卡住了（顶层有死循环？）' };
      return { ...err_info(e, lines, oa), status: 'RE', where: 'load' };
    }
    R.takeOut();
    const checker = make_checker(spec);
    const results = [], tests = (q.tests || []).map(t => ({ a: py(t.a), e: 'e' in t ? py(t.e) : undefined, has: 'e' in t }));
    let ref_ns = null;
    if (q.ref && (tests.some(t => !t.has) || (q.big && q.big.length))) {
      ref_ns = freshNs(false);
      R.compileMod(q.ref, '<ref>')(R, ref_ns);
      R.G = ns;
      install_hooks(ref_ns, spec);
    }
    const sec = q.tl || 3;
    for (let i = 0; i < tests.length; i++) {
      prog('T' + i);
      const t = tests[i];
      let exp = t.e;
      if (!t.has && ref_ns !== null) exp = withLimit(30, () => call_case(ref_ns, spec, t.a));
      const r = judge_one(ns, spec, t.a, exp === undefined ? null : exp, checker, sec, oa, lines);
      r.i = i; r.e = short(exp === undefined ? null : exp);
      results.push(r);
      if (r.tle) break;
    }
    const allok = results.length === tests.length && results.every(r => r.ok);
    if (allok && q.big && q.big.length) {
      for (let bi = 0; bi < q.big.length; bi++) {
        prog('B' + bi);
        const gns = R.newNS({ random: R.imp('random').d.Random(1000 + bi), math: R.imp('math') });
        withLimit(30, () => R.compileMod(q.big[bi], '<big>')(R, gns));
        const raw = gns.ARGS;
        prog('R' + bi);
        const t0 = R.now();
        const exp = withLimit(30, () => call_case(ref_ns, spec, R.deepcopy(raw)));
        const ref_ms = R.now() - t0;
        const lim = Math.max(q.big_min || 1000, 10 * ref_ms);
        prog('U' + bi);
        const r = judge_one(ns, spec, raw, exp, checker, Math.max(lim / 1000 * 1.5, 3), oa, lines);
        r.i = tests.length + bi; r.big = true; r.ref_ms = Math.round(ref_ms * 10) / 10; r.lim = Math.round(lim);
        r.e = short(exp, 160);
        if (r.g && r.g.length > 160) r.g = r.g.slice(0, 160) + ' …';
        if (r.ok && r.ms > lim) { r.ok = false; r.tle = true; }
        r.a = gns.DESC !== undefined ? gns.DESC : '大数据';
        results.push(r);
        if (!r.ok) break;
      }
    }
    const first = results.find(r => !r.ok);
    const st = !first ? 'AC' : first.tle ? 'TLE' : first.re ? 'RE' : 'WA';
    return { status: st, results, passed: results.filter(r => r.ok).length, total: tests.length + (q.big ? q.big.length : 0), ran: results.length };
  }

  function do_expect(q) {
    const spec = q.p, ns = freshNs(false);
    R.compileMod(q.ref, '<ref>')(R, ns);
    install_hooks(ns, spec);
    const out = [];
    for (const t of q.tests) {
      try { out.push({ ok: true, e: toJs(withLimit(q.tl || 5, () => call_case(ns, spec, py(t.a)))) }); }
      catch (e0) { const e = R.pe(e0); out.push({ ok: false, err: `${e.$c.$n}: ${R.str(e)}` }); }
    }
    return { status: 'OK', out };
  }
  const toJs = v => {
    if (v === null || typeof v === 'boolean' || typeof v === 'string' || typeof v === 'number') return v;
    if (typeof v === 'bigint') return Number(v);
    if (v instanceof PyFloat) return Number.isFinite(v.v) ? v.v : { __r: R.floatRepr(v.v) };
    if (Array.isArray(v)) return v.map(toJs);
    if (v instanceof PyTuple) return v.a.map(toJs);
    if (v instanceof PyDict) { const o = {}; for (const [k, x] of v.items()) o[typeof k === 'string' ? k : R.str(k)] = toJs(x); return o; }
    return R.repr(v);
  };

  function do_run(q) {
    const code = q.code, lines = code.split('\n');
    let cc;
    try { cc = compileUser(code); } catch (e) { if (e instanceof PySyntaxErr) return synErr(e, lines); throw e; }
    const ns = freshNs(!!q.oa);
    R.takeOut(); R.outCap = 9000;
    const t0 = R.now();
    let r;
    try { withLimit(q.tl || 5, () => runCode(cc, ns)); r = { status: 'OK' }; }
    catch (e0) {
      const e = R.pe(e0);
      if (e.$c === T.TLE) r = { status: 'TLE', err: '运行超时（死循环？）' };
      else if (e.$c === T.SystemExit) r = { status: 'OK' };
      else r = { ...err_info(e, lines), status: 'RE' };
    }
    r.out = R.takeOut().slice(0, 8000);
    r.ms = Math.round((R.now() - t0) * 10) / 10;
    return r;
  }

  /* ---------- 单步追踪 ---------- */
  const skipVal = v => {
    if (typeof v === 'function') return true;
    if (v instanceof R.PyModule) return true;
    if (v && v.$alias) return true;
    return false;
  };
  function do_trace(q) {
    const code = q.code, spec = q.p, mx = q.max || 500, lines = code.split('\n');
    let cc;
    try { cc = compileUser(code, true); } catch (e) { if (e instanceof PySyntaxErr) { const r = synErr(e, lines); delete r.col; return r; } throw e; }
    const ns = freshNs(false);
    const base = new Set(Object.keys(ns));
    const steps = [];
    let fidc = 0, depth = 0, on = false;
    const last = new Map();
    const snap = (F) => {
      const d = {};
      if (F.mod) {
        for (const k of Object.keys(ns)) { if (k.startsWith('__') || base.has(k)) continue; const v = ns[k]; if (skipVal(v)) continue; d[k] = J(v); }
        return d;
      }
      const loc = F.loc();
      for (const k of Object.keys(loc)) {
        const v = loc[k];
        if (v === undefined || k.startsWith('__') || k === 'self' || skipVal(v)) continue;
        d[k] = J(v);
      }
      const s = loc.self;
      if (s instanceof Inst) { let n = 0; for (const k of Object.keys(s)) { if (n >= 10) break; n++; const v = s[k]; if (skipVal(v)) continue; d['self.' + k] = J(v); } }
      return d;
    };
    const rec = (F, ev, ret) => {
      if (steps.length >= mx) throw E('StopTrace');
      const cur = snap(F), prev = last.get(F.id) || {};
      const dv = {};
      for (const k of Object.keys(cur)) if (!(k in prev) || JSON.stringify(prev[k]) !== JSON.stringify(cur[k])) dv[k] = cur[k];
      const gone = Object.keys(prev).filter(k => !(k in cur));
      last.set(F.id, cur);
      const st = { ln: F.ln, ev, f: F.id, fn: F.name, dep: depth, v: dv, o: R.outLen };
      if (gone.length) st.x = gone;
      if (ev === 'return') st.ret = J(ret);
      steps.push(st);
    };
    const DUMMY = { id: -1, off: true };
    R.T = {
      mod(G) { if (!on) return DUMMY; depth++; return { id: fidc++, name: '<module>', mod: true, ln: 1 }; },
      call(info, loc) { if (!on) return DUMMY; depth++; const F = { id: fidc++, name: info.n, loc, ln: info.ln }; rec(F, 'call'); return F; },
      line(F, ln) { if (F.off) return; F.ln = ln; rec(F, 'line'); },
      ret(F, v) { if (F.off) return v; rec(F, 'return', v); depth--; return v; },
      exc(F) { if (F.off) return; try { rec(F, 'return', null); } catch (e) {} depth--; },
    };
    R.takeOut(); R.outCap = 6500;
    let status = 'OK', err = null, result;
    try {
      if (spec) {
        withLimit(5, () => runCode(cc, ns));
        install_hooks(ns, spec);
        on = true;
        result = withLimit(10, () => call_case(ns, spec, py(q.args || [])));
        on = false;
      } else {
        on = true;
        withLimit(10, () => runCode(cc, ns));
        on = false;
      }
    } catch (e0) {
      on = false;
      const e = R.pe(e0);
      if (e.$c === T.StopTrace) status = 'LIMIT';
      else if (e.$c === T.TLE) { status = 'RE'; err = { err: 'TLE: 运行超时（死循环？）', line: null, hint: '' }; }
      else { status = 'RE'; err = err_info(e, lines); }
    } finally { R.T = null; }
    const r = { status, steps, out: R.takeOut().slice(0, 6000) };
    if (err) Object.assign(r, err);
    if (status === 'OK' && spec) r.ret = short(result);
    return r;
  }

  const sanit = v => {
    if (typeof v === 'number' && !Number.isFinite(v)) return { __r: v !== v ? 'nan' : v > 0 ? 'inf' : '-inf' };
    if (Array.isArray(v)) return v.map(sanit);
    if (v && typeof v === 'object') { const o = {}; for (const k of Object.keys(v)) o[k] = sanit(v[k]); return o; }
    return v;
  };
  R.handle = req => {
    let r;
    try {
      const q = typeof req === 'string' ? JSON.parse(req) : req;
      R.d = 0; R.dl = 1000; R.deadline = Infinity; R.T = null;
      const m = q.mode;
      if (m === 'judge') r = do_judge(q);
      else if (m === 'run') r = do_run(q);
      else if (m === 'trace') r = do_trace(q);
      else if (m === 'expect') r = do_expect(q);
      else if (m === 'ping') r = { status: 'OK', v: '3.12 (minipy)' };
      else r = { status: 'IE', err: 'unknown mode' };
    } catch (e0) {
      const e = e0 instanceof Inst ? e0 : null;
      r = { status: 'IE', err: e ? `${e.$c.$n}: ${R.str(e)}` : String(e0 && e0.message || e0), tb: e0 && e0.stack ? String(e0.stack).slice(-1500) : '' };
    }
    R.T = null; R.d = 0;
    try { return JSON.stringify(sanit(r)); } catch (e) { return JSON.stringify({ status: 'IE', err: 'json: ' + e.message }); }
  };
}

;
/* ===== minipy · 组装 ===== */
function makePy() {
  const R = pyCore();
  pyFmt(R);
  R.compileMod = (src, file, trace) => {
    const js = pyCompile(src, file, trace);
    try { return new Function('$R', '$G', js); }
    catch (e) { const x = new Error('codegen: ' + e.message); x.js = js; throw x; }
  };
  const nsOf = g => {
    if (g === undefined || g === null) return R.G || R.newNS();
    if (g instanceof R.PyDict) { const ns = R.newNS(); for (const [k, v] of g.items()) ns[k] = v; return ns; }
    throw R.E('TypeError', 'globals must be a dict');
  };
  R.evalExpr = (src, g) => {
    if (typeof src !== 'string') throw R.E('TypeError', 'eval() arg 1 must be a string, bytes or code object');
    let fn; try { fn = new Function('$R', '$G', pyCompileEval(src, '<string>')); } catch (e) { throw R.pe(e); }
    return fn(R, nsOf(g));
  };
  R.execStr = (src, g) => {
    if (typeof src !== 'string') throw R.E('TypeError', 'exec() arg 1 must be a string, bytes or code object');
    let fn; try { fn = R.compileMod(src, '<string>'); } catch (e) { throw R.pe(e); }
    const ns = nsOf(g); fn(R, ns);
    if (g instanceof R.PyDict) for (const k of Object.keys(ns)) if (k !== '__name__') g.set(k, ns[k]);
    return null;
  };
  R.newNS = extra => { const g = Object.create(R.BO); g.__name__ = '__main__'; if (extra) Object.assign(g, extra); return g; };
  pyLib(R);
  pyHarness(R);
  return R;
}
