import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.map.getorinsertcomputed","lib.reactivity.map.getorinsert-tracks"],
	description: "getOrInsertComputed calls the callback with the key only for an absent key (the throw in a derived is tested by map-unsafe-mutation)",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const map = new m.SvelteMap([['a', 1]]);
		const calls = [];
		const f = (k) => {
			calls.push(k);
			return k + '!';
		};
		assert.equal(map.getOrInsertComputed('a', f), 1);
		assert.equal(map.getOrInsertComputed('b', f), 'b!');
		assert.equal(map.getOrInsertComputed('b', f), 'b!');
		assert.deepEqual(calls, ['b']);
		const log = [];
		const stop = m.watch(log, () => map.getOrInsertComputed('b', f));
		flushSync();
		map.set('b', 'B');
		flushSync();
		assert.deepEqual(log, ['b!', 'B']);
		stop();
	}
});
