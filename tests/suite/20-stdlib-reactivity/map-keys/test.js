import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.map.keys"],
	description: "keys() re-runs when a key is added or deleted and when a non-empty map is cleared",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const map = new m.SvelteMap([['a', 1]]);
		const log = [];
		const stop = m.watch(log, () => [...map.keys()].join(','));
		flushSync();
		assert.deepEqual(log.splice(0), ['a']);
		map.set('b', 2);
		flushSync();
		assert.deepEqual(log.splice(0), ['a,b']);
		map.delete('a');
		flushSync();
		assert.deepEqual(log.splice(0), ['b']);
		map.clear();
		flushSync();
		assert.deepEqual(log.splice(0), ['']);
		stop();
	}
});
