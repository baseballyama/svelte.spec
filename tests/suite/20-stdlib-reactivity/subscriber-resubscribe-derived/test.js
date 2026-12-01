import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.subscriber.resubscribe-derived"],
	description: "A derived that subscribes is re-evaluated when read in a new subscription after the previous one stopped",
	kind: "runtime",

	async test({ module: m, assert, flushSync }) {
		let external = 1;
		const subscribe = m.createSubscriber(() => {});
		const d = m.inDerived(() => {
			subscribe();
			return external;
		});
		const log = [];
		const s1 = m.watch(log, () => d());
		flushSync();
		s1();
		await new Promise((r) => setTimeout(r, 0));
		external = 2;
		const s2 = m.watch(log, () => d());
		flushSync();
		assert.deepEqual(log, [1, 2]);
		s2();
	}
});
