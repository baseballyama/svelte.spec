import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.owned.effect"],
	description: "An effect that creates a SvelteMap, reads it and writes it in the same run is not scheduled again",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const log = [];
		const stop = m.watch(log, () => {
			const map = new m.SvelteMap([['a', 1]]);
			const before = `${map.get('a')} ${map.size} ${[...map.values()]}`;
			map.set('a', 2);
			map.set('b', 3);
			return before;
		});
		flushSync();
		flushSync();
		assert.deepEqual(log, ['1 1 1']);
		stop();
	}
});
