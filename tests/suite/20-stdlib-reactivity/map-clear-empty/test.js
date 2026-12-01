import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.map.clear-empty"],
	description: "clear() of an empty map re-runs nothing",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const map = new m.SvelteMap();
		const log = [];
		const stop = m.watch(log, () => `${map.has('a')} ${map.size} ${[...map.keys()].length}`);
		flushSync();
		assert.deepEqual(log.splice(0), ['false 0 0']);
		map.clear();
		flushSync();
		assert.deepEqual(log.splice(0), []);
		stop();
	}
});
