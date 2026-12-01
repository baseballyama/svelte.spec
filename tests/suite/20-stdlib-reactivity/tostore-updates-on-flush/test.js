import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.tostore.update"],
	description: "A subscribed toStore store is notified when the value of get changes, when effects are flushed",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const c = m.counter(0);
		const s = m.toStore(c.get);
		const log = [];
		const u = s.subscribe((v) => log.push(v));
		c.set(1);
		assert.deepEqual(log, [0]);
		flushSync();
		assert.deepEqual(log, [0, 1]);
		c.set(2);
		c.set(3);
		flushSync();
		assert.deepEqual(log, [0, 1, 3]);
		u();
		c.set(4);
		flushSync();
		assert.deepEqual(log, [0, 1, 3]);
	}
});
