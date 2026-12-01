import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.writable.shape","lib.store.writable.initial"],
	description: "writable returns an object with set, update and subscribe; subscribe calls run synchronously with the current value",
	kind: "runtime",

	test({ module: m, assert }) {
		const s = m.writable(1);
		assert.deepEqual(Object.keys(s).sort(), ['set', 'subscribe', 'update']);
		const log = [];
		const u = s.subscribe((v) => log.push(v));
		assert.deepEqual(log, [1]);
		assert.equal(typeof u, 'function');
		u();
		const e = m.writable();
		e.subscribe((v) => log.push(v))();
		assert.deepEqual(log, [1, undefined]);
	}
});
