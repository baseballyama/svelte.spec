import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.map.get-present', 'lib.reactivity.map.values', 'lib.reactivity.builtins.untracked'],
	description: 'Reading the whole map (values, entries, forEach, iteration) outside a reaction, when some keys have never been read individually, does not disconnect a reaction that read get(k): it still re-runs when the value of k changes',
	kind: 'runtime',

	test({ module: m, assert, flushSync }) {
		for (const read of [
			(map) => [...map.values()],
			(map) => [...map.entries()],
			(map) => map.forEach(() => {}),
			(map) => [...map]
		]) {
			const map = new m.SvelteMap([['a', 1], ['b', 2], ['c', 3]]);
			const log = [];
			const stop = m.watch(log, () => map.get('a'));
			flushSync();
			read(map);
			map.set('a', 10);
			flushSync();
			read(map);
			map.set('a', 20);
			flushSync();
			assert.deepEqual(log, [1, 10, 20]);
			stop();
		}
	}
});
