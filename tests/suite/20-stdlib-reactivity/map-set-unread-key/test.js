import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.map.keys', 'lib.reactivity.map.get-present'],
	description: 'Changing the value of a key that was inserted with set but never read individually, while a reaction depends on keys(), stores the new value, and a reaction that reads the key afterwards observes later changes',
	kind: 'runtime',

	test({ module: m, assert, flushSync }) {
		const map = new m.SvelteMap();
		const log = [];
		const stop = m.watch(log, () => `keys ${[...map.keys()]}`);
		flushSync();
		assert.deepEqual(log.splice(0), ['keys ']);
		map.set('a', 1);
		flushSync();
		assert.deepEqual(log.splice(0), ['keys a']);
		map.set('a', 2);
		flushSync();
		// whether 'keys' re-runs here is implementation-defined (step 8.b of SvelteMap.prototype.set)
		assert.deepEqual(log.splice(0).filter((l) => l !== 'keys a'), []);
		assert.equal(map.get('a'), 2);
		const stop2 = m.watch(log, () => `get ${map.get('a')}`);
		flushSync();
		assert.deepEqual(log.splice(0), ['get 2']);
		map.set('a', 3);
		flushSync();
		assert.deepEqual(log.splice(0).filter((l) => l !== 'keys a'), ['get 3']);
		stop();
		stop2();
	}
});
