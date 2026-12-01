import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.map.get-absent"],
	description: "get(k) and has(k) of an absent key re-run when a key is added",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const map = new m.SvelteMap();
		const log = [];
		const stop = m.watch(log, () => `get ${map.get('a')}`);
		const stop2 = m.watch(log, () => `has ${map.has('a')}`);
		flushSync();
		assert.deepEqual(log.splice(0), ['get undefined', 'has false']);
		map.set('a', 1);
		flushSync();
		assert.deepEqual(log.splice(0), ['get 1', 'has true']);
		stop();
		stop2();
	}
});
