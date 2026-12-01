import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.map.get-present-isolated"],
	description: "get(k) of a present key does not re-run when other keys are added, changed or deleted",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const map = new m.SvelteMap([['a', 1], ['b', 2]]);
		const log = [];
		const stop = m.watch(log, () => `a ${map.get('a')} ${map.has('a')}`);
		const stop2 = m.watch(log, () => `b ${map.get('b')}`);
		flushSync();
		assert.deepEqual(log.splice(0), ['a 1 true', 'b 2']);
		map.set('c', 3);
		map.set('b', 20);
		map.delete('c');
		flushSync();
		assert.deepEqual(log.splice(0), ['b 20']);
		stop();
		stop2();
	}
});
