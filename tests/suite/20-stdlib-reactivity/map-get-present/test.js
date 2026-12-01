import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.map.get-present"],
	description: "get(k) and has(k) of a present key re-run on a change of its value, on delete and on clear",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const map = new m.SvelteMap([['a', 1], ['b', 2]]);
		const log = [];
		const stop = m.watch(log, () => `get ${map.get('a')}`);
		const stop2 = m.watch(log, () => `has ${map.has('b')}`);
		flushSync();
		assert.deepEqual(log.splice(0), ['get 1', 'has true']);
		map.set('a', 10);
		flushSync();
		assert.deepEqual(log.splice(0), ['get 10']);
		map.delete('b');
		flushSync();
		assert.deepEqual(log.splice(0), ['has false']);
		map.clear();
		flushSync();
		assert.deepEqual(log.splice(0), ['get undefined', 'has false']);
		stop();
		stop2();
	}
});
