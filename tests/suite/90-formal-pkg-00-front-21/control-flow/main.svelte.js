import { log } from './log.js';
let n = $state(0), seen = $state([]);
const add = (x) => { seen.push(x); };
export function loops() {
	outer: for (let i = 0; i < 4; i++) { for (let j = 0; ; j++) { if (j > i) continue outer; if (i === 3) break outer; add(i * 10 + j); } }
	while (n < 3) { n++; if (n === 2) continue; add('w' + n); }
	do { n--; add('d' + n); } while (n > 1);
	for (const k in { a: 1, b: 2 }) add(k);
	for (const [k, v = 'v'] of [['x', 1], ['y']]) add(k + v);
	block: { add('in'); if (n) break block; add('out'); }
	log(seen, n);
}
export function closures() { const fs = []; for (let i = 0; i < 3; i++) { fs.push(() => i++); fs[i](); i--; i++; } log(fs.map((f) => f())); var v = 1; { let v = 2; add(v); } log(v); }
export function choose(x) { switch (x) { case 1: add('one'); case n: add('n'); break; default: add('default'); case 'z': add('z'); } log(seen.slice(-2)); }
export function tries() {
	const f = (x) => { try { if (x) throw new Error('x'); return 'try'; } catch ({ message }) { return 'catch ' + message; } finally { add('finally'); if (x === 2) return 'finally'; } };
	log(f(0), f(1), f(2));
	for (const i of [1, 2]) { try { continue; } finally { log('after', i); } }
	throw new TypeError('out');
}
