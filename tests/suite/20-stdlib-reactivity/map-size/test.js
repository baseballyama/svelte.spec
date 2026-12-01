import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.map.size"],
	description: "size re-runs when the number of entries changes, not when a value changes",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const map = new m.SvelteMap([['a', 1]]);
		const log = [];
		const stop = m.watch(log, () => map.size);
		flushSync();
		assert.deepEqual(log.splice(0), [1]);
		map.get('a');
		map.set('a', 2);
		flushSync();
		assert.deepEqual(log.splice(0), []);
		map.set('b', 1);
		flushSync();
		assert.deepEqual(log.splice(0), [2]);
		map.delete('b');
		flushSync();
		assert.deepEqual(log.splice(0), [1]);
		map.clear();
		flushSync();
		assert.deepEqual(log.splice(0), [0]);
		stop();
	}
});
