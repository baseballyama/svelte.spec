import { log } from './log.js';
class Base {
	n = $state(1);
	#secret = $state({ v: 0 });
	raw = $state.raw([1]);
	double = $derived(this.n * 2);
	#sum = $derived.by(() => this.double + this.#secret.v);
	'a key' = $state('k');
	static count = 0;
	static { this.count += 1; }
	plain = this.n + 1;
	late;
	#own;
	constructor(start) {
		this.late = $state(start);
		this.#own = $state.raw(start);
		this.half = $derived(this.late / 2);
		Base.count++;
	}
	get sum() { return this.#sum; }
	set sum(v) { this.#sum = v; }
	bump() { this.#secret.v++; this.#own += 1; this.late++; return this.#add(1) + this.#own; }
	#add(k) { return this.n += k; }
	static is(o) { return #secret in o; }
}
class Sub extends Base {
	extra = $state(this.n + 10);
	constructor() { super(4); this.n = 7; }
	get sum() { return 'sub ' + super.sum; }
	set sum(v) { super.sum = v; }
	bump() { return [super.bump(), this.extra]; }
}
const b = new Base(2), s = new Sub();
$effect.root(() => { $effect(() => { log('effect', b.n, b.sum, b.late, b.half, b['a key']); }); });
log(Object.keys(b), Object.keys(s), Base.count, 'n' in b, Base.is(b), Base.is({}), b.plain, s instanceof Base, Sub.name);
export function bump() { log(b.bump(), s.bump()); }
export function show() { log(b.sum, s.sum, b.half, b.raw, s.half, s.double); }
export function set() { b.n = 100; b['a key'] = 'z'; b.sum = 'over'; log(b.sum); s.sum = 'x'; log(s.sum); }
