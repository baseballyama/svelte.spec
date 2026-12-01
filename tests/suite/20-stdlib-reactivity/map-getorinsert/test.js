import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.map.getorinsert","lib.reactivity.map.getorinsert-tracks"],
	description: "getOrInsert inserts an absent key, notifying like set, leaves a present key unchanged, and reads the key like get",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const map = new m.SvelteMap([['a', 1]]);
		const log = [];
		const stop = m.watch(log, () => `keys ${[...map.keys()]}`);
		const stop2 = m.watch(log, () => `a ${map.getOrInsert('a', 99)}`);
		flushSync();
		assert.deepEqual(log.splice(0), ['keys a', 'a 1']);
		assert.equal(map.getOrInsert('b', 2), 2);
		assert.equal(map.getOrInsert('b', 3), 2);
		flushSync();
		assert.deepEqual(log.splice(0), ['keys a,b']);
		map.set('a', 5);
		flushSync();
		// whether 'keys' re-runs here is implementation-defined (step 8.b of SvelteMap.prototype.set)
		assert.deepEqual(log.splice(0).filter((l) => l.startsWith('a')), ['a 5']);
		stop();
		stop2();
	}
});
