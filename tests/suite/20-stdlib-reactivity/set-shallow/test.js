import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.builtins.shallow"],
	description: "Objects stored in a SvelteSet are not made reactive",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const value = { count: 0 };
		const set = new m.SvelteSet([value]);
		assert.ok(set.has(value));
		const log = [];
		const stop = m.watch(log, () => [...set][0].count);
		flushSync();
		value.count = 1;
		flushSync();
		assert.deepEqual(log, [0]);
		stop();
	}
});
