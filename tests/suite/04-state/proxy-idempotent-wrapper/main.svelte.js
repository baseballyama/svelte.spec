export function run() {
	const inner = $state({ a: 1 });
	const outer = new Proxy(inner, {});
	const s = $state(outer);
	const box = $state({ v: null });
	box.v = outer;
	const plain = new Proxy({ a: 1 }, {});
	const t = $state(plain);
	return [s === outer, box.v === outer, t === plain];
}
