import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.writable.update"],
	description: "update(fn) sets the result of calling fn with the current value",
	kind: "runtime",

	test({ module: m, assert }) {
		const s = m.writable(2);
		const log = [];
		const u = s.subscribe((v) => log.push(v));
		const args = [];
		s.update((...a) => {
			args.push(a);
			return a[0] * 10;
		});
		assert.deepEqual(args, [[2]]);
		assert.deepEqual(log, [2, 20]);
		u();
	}
});
