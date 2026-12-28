import { log } from './log.js';
const at = (x) => { log('key', x); return x; };
class A {
	[at('one')] = (log('init one'), 1);
	static [at('two')] = this.name;
	[at('three')]() { return this.one; }
	#p = 1;
	static #q = 5;
	get p() { return this.#p; }
	set p(v) { this.#p = v * 2; }
	static q() { return A.#q; }
	constructor(...args) { log('A', args, new.target.name); }
	who() { return 'A' + this.tag(); }
	tag() { return '!'; }
}
const B = class extends A { tag() { return '?'; } who() { return [super.who(), super.tag()]; } arrow = () => super.who(); };
class C extends A { constructor() { const f = () => super('c'); f(); return { own: this.one }; } }
const a = new A(1, 2), b = new B(3);
a.p = 4; a.p += 1;
log(a.three(), A.two, a.p, A.q(), b.who(), b.arrow(), B.name, new C(), typeof A, a.constructor === A);
const base = { hi() { return 'hi ' + this.n; } };
const o = { __proto__: base, n: 1, hi() { return super.hi() + '!'; }, get twice() { return this.n * 2; }, set twice(v) { this.n = v; }, ['x' + 1]: 2, ...{ y: 3 } };
o.twice = 5;
log(o.hi(), o.twice, o);
function Old(x) { this.x = x; }
Old.prototype.get = function () { return this.x; };
log(new Old(3).get(), new Old(3) instanceof Old);
export function errors() { try { a.none(); } catch (e) { log(e, e instanceof TypeError); } try { A(); } catch (e) { log(e); } class D extends A { constructor() { log(typeof this); } } new D(); }
