import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.set.add-present"],
	description: "add of an existing element re-runs nothing and returns the set",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const set = new m.SvelteSet([1]);
		const log = [];
		const stop = m.watch(log, () => `${set.has(1)} ${set.has(2)} ${set.size} ${[...set]}`);
		flushSync();
		assert.equal(set.add(1), set);
		flushSync();
		assert.deepEqual(log, ['true false 1 1']);
		stop();
	}
});
