import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.set.iterate"],
	description: "values(), keys(), entries(), forEach and iteration re-run on add, delete and clear",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const set = new m.SvelteSet([1]);
		const log = [];
		const stops = [
			m.watch(log, () => 'values ' + [...set.values()]),
			m.watch(log, () => 'keys ' + [...set.keys()]),
			m.watch(log, () => 'entries ' + [...set.entries()].join(';')),
			m.watch(log, () => {
				const out = [];
				set.forEach((v) => out.push(v));
				return 'forEach ' + out;
			}),
			m.watch(log, () => 'iterate ' + [...set])
		];
		flushSync();
		assert.deepEqual(log.splice(0).sort(), ['entries 1,1', 'forEach 1', 'iterate 1', 'keys 1', 'values 1']);
		set.add(2);
		flushSync();
		assert.deepEqual(log.splice(0).sort(), ['entries 1,1;2,2', 'forEach 1,2', 'iterate 1,2', 'keys 1,2', 'values 1,2']);
		set.delete(1);
		flushSync();
		assert.deepEqual(log.splice(0).sort(), ['entries 2,2', 'forEach 2', 'iterate 2', 'keys 2', 'values 2']);
		set.clear();
		flushSync();
		assert.deepEqual(log.splice(0).sort(), ['entries ', 'forEach ', 'iterate ', 'keys ', 'values ']);
		stops.forEach((s) => s());
	}
});
