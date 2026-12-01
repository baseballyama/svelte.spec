import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.tostore.writable"],
	description: "toStore(get, set) has set, which calls the set argument, and update, which passes the result of get",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const c = m.counter(1);
		const calls = [];
		const s = m.toStore(c.get, (v) => {
			calls.push(v);
			c.set(v);
		});
		assert.deepEqual(Object.keys(s).sort(), ['set', 'subscribe', 'update']);
		s.set(5);
		s.update((v) => v * 2);
		assert.deepEqual(calls, [5, 10]);
		assert.equal(c.get(), 10);
		assert.equal(m.get(s), 10);
	}
});
