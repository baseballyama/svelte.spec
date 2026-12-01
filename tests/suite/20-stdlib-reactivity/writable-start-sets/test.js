import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.writable.start-set"],
	description: "A value set synchronously by start is the value passed to the first run, which is called once",
	kind: "runtime",

	test({ module: m, assert }) {
		const s = m.writable(0, (set) => {
			set(1);
			set(2);
		});
		const log = [];
		const u = s.subscribe((v) => log.push(v));
		assert.deepEqual(log, [2]);
		u();
	}
});
