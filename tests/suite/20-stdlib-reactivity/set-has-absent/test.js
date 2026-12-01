import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.set.has-absent"],
	description: "has(v) of a non-element re-runs when an element is added",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const set = new m.SvelteSet();
		const log = [];
		const stop = m.watch(log, () => set.has(1));
		flushSync();
		set.add(1);
		flushSync();
		assert.deepEqual(log, [false, true]);
		stop();
	}
});
