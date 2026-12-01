import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.params.read"],
	description: "Every reading member of SvelteURLSearchParams re-runs on append, delete, set and sort",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const params = new m.SvelteURLSearchParams('b=1');
		const readers = {
			get: () => params.get('a'),
			getAll: () => params.getAll('a').join('|'),
			has: () => params.has('a'),
			keys: () => [...params.keys()].join('|'),
			values: () => [...params.values()].join('|'),
			entries: () => [...params.entries()].join('|'),
			forEach: () => {
				const out = [];
				params.forEach((v, k) => out.push(k + v));
				return out.join('|');
			},
			toString: () => params.toString(),
			size: () => params.size,
			iterate: () => [...params].join('|')
		};
		const counts = Object.fromEntries(Object.keys(readers).map((k) => [k, 0]));
		const stops = Object.entries(readers).map(([k, fn]) =>
			m.watch([], () => {
				counts[k]++;
				return fn();
			})
		);
		flushSync();
		const step = (fn, expected) => {
			fn();
			flushSync();
			for (const k of Object.keys(readers)) assert.equal(counts[k], expected, k);
		};
		step(() => params.append('a', '1'), 2);
		step(() => params.set('a', '2'), 3);
		step(() => params.sort(), 4);
		step(() => params.delete('a'), 5);
		assert.equal(params.toString(), 'b=1');
		stops.forEach((s) => s());
	}
});
