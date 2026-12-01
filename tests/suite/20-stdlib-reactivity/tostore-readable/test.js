import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.tostore.readable","lib.store.tostore.initial"],
	description: "toStore(get) creates a store with only subscribe whose first value is the current value of get",
	kind: "runtime",

	test({ module: m, assert }) {
		const c = m.counter(1);
		const s = m.toStore(c.get);
		assert.deepEqual(Object.keys(s), ['subscribe']);
		c.set(2);
		const log = [];
		const u = s.subscribe((v) => log.push(v));
		assert.deepEqual(log, [2]);
		u();
	}
});
