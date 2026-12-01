import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.map.values"],
	description: "values(), entries(), forEach and iteration re-run on add, delete, clear and value changes",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const map = new m.SvelteMap([['a', 1]]);
		const log = [];
		const stops = [
			m.watch(log, () => 'values ' + [...map.values()].join(',')),
			m.watch(log, () => 'entries ' + [...map.entries()].join(';')),
			m.watch(log, () => {
				const out = [];
				map.forEach((v, k) => out.push(k + v));
				return 'forEach ' + out.join(',');
			}),
			m.watch(log, () => 'iterate ' + [...map].join(';'))
		];
		flushSync();
		assert.deepEqual(log.splice(0).sort(), ['values 1', 'entries a,1', 'forEach a1', 'iterate a,1'].sort());
		map.set('a', 2);
		flushSync();
		assert.deepEqual(log.splice(0).sort(), ['values 2', 'entries a,2', 'forEach a2', 'iterate a,2'].sort());
		map.set('b', 3);
		flushSync();
		assert.deepEqual(log.splice(0).sort(), ['values 2,3', 'entries a,2;b,3', 'forEach a2,b3', 'iterate a,2;b,3'].sort());
		map.set('b', 4);
		flushSync();
		assert.deepEqual(log.splice(0).sort(), ['values 2,4', 'entries a,2;b,4', 'forEach a2,b4', 'iterate a,2;b,4'].sort());
		map.delete('a');
		flushSync();
		assert.deepEqual(log.splice(0).sort(), ['values 4', 'entries b,4', 'forEach b4', 'iterate b,4'].sort());
		map.clear();
		flushSync();
		assert.deepEqual(log.splice(0).sort(), ['entries ', 'forEach ', 'iterate ', 'values ']);
		stops.forEach((s) => s());
	}
});
