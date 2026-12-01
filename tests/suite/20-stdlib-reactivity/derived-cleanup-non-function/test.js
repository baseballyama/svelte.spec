import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.derived.cleanup"],
	description: "A non-function return value of a callback with set is discarded",
	kind: "runtime",

	test({ module: m, assert }) {
		const a = m.writable(1);
		const d = m.derived(a, (v, set) => {
			set(v);
			return { not: 'a function' };
		});
		const log = [];
		const u = d.subscribe((v) => log.push(v));
		a.set(2);
		u();
		assert.deepEqual(log, [1, 2]);
	}
});
