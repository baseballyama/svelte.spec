import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.owned.effect"],
	description: "An effect that creates a SvelteSet, reads it and writes it in the same run is not scheduled again",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const log = [];
		const stop = m.watch(log, () => {
			const set = new m.SvelteSet([1]);
			const before = `${set.has(1)} ${set.has(2)} ${set.size} ${[...set]}`;
			set.add(2);
			set.delete(1);
			return before;
		});
		flushSync();
		flushSync();
		assert.deepEqual(log, ['true false 1 1']);
		stop();
	}
});
