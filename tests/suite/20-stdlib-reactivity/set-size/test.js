import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.set.size"],
	description: "size re-runs when the number of elements changes",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const set = new m.SvelteSet([1]);
		const log = [];
		const stop = m.watch(log, () => set.size);
		flushSync();
		set.add(1);
		flushSync();
		set.add(2);
		flushSync();
		set.delete(1);
		flushSync();
		set.clear();
		flushSync();
		assert.deepEqual(log, [1, 2, 1, 0]);
		stop();
	}
});
