import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.writable.unsubscribe-idempotent"],
	description: "Calling an unsubscriber twice has no further effect and does not call stop again",
	kind: "runtime",

	test({ module: m, assert }) {
		let stops = 0;
		const s = m.writable(0, () => () => stops++);
		const u1 = s.subscribe(() => {});
		const u2 = s.subscribe(() => {});
		u1();
		u1();
		assert.equal(stops, 0);
		u2();
		u2();
		assert.equal(stops, 1);
	}
});
