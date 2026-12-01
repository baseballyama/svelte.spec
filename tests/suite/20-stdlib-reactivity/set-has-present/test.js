import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.set.has-present"],
	description: "has(v) of an element re-runs when v is deleted or the set is cleared, not when other elements change",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const set = new m.SvelteSet([1, 2]);
		const log = [];
		const stop = m.watch(log, () => set.has(1));
		flushSync();
		set.add(3);
		set.delete(2);
		flushSync();
		assert.deepEqual(log.splice(0), [true]);
		set.delete(1);
		flushSync();
		assert.deepEqual(log.splice(0), [false]);
		stop();
		set.add(1);
		const stop2 = m.watch(log, () => set.has(1));
		flushSync();
		set.clear();
		flushSync();
		assert.deepEqual(log.splice(0), [true, false]);
		stop2();
	}
});
