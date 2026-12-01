import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.set.delete-absent"],
	description: "delete of a non-element returns false and clear of an empty set re-runs nothing",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const set = new m.SvelteSet([1]);
		const log = [];
		const stop = m.watch(log, () => `${set.has(2)} ${set.size} ${[...set]}`);
		flushSync();
		assert.equal(set.delete(2), false);
		flushSync();
		assert.equal(log.length, 1);
		stop();
		const empty = new m.SvelteSet();
		const stop2 = m.watch(log, () => `${empty.has(1)} ${empty.size} ${[...empty]}`);
		flushSync();
		empty.clear();
		flushSync();
		assert.equal(log.length, 2);
		stop2();
	}
});
