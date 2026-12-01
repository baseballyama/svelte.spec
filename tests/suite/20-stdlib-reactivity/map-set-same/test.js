import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.map.set-same"],
	description: "set(k, v) with a value IsStrictlyEqual to the current one re-runs nothing; -0 over +0 is stored silently",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const obj = {};
		const map = new m.SvelteMap([['a', obj], ['z', 0]]);
		const log = [];
		const stops = [
			m.watch(log, () => map.get('a') === obj),
			m.watch(log, () => map.has('a')),
			m.watch(log, () => map.size),
			m.watch(log, () => [...map.values()].length),
			m.watch(log, () => [...map.entries()].length),
			m.watch(log, () => Object.is(map.get('z'), -0))
		];
		flushSync();
		assert.deepEqual(log.splice(0), [true, true, 2, 2, 2, false]);
		map.set('a', obj);
		map.set('z', -0);
		flushSync();
		assert.deepEqual(log.splice(0), []);
		assert.ok(Object.is(map.get('z'), -0));
		stops.forEach((s) => s());
	}
});
