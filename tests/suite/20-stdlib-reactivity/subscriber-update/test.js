import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.subscriber.update"],
	description: "Calling update re-runs every reaction that called subscribe, including deriveds read by effects",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		let update;
		let external = 1;
		const subscribe = m.createSubscriber((u) => {
			update = u;
		});
		const read = () => {
			subscribe();
			return external;
		};
		const d = m.inDerived(() => read() * 10);
		const log = [];
		const s1 = m.watch(log, () => `a${read()}`);
		const s2 = m.watch(log, () => `b${d()}`);
		flushSync();
		assert.deepEqual(log.splice(0), ['a1', 'b10']);
		external = 2;
		update();
		flushSync();
		assert.deepEqual(log.splice(0), ['a2', 'b20']);
		s1();
		s2();
	}
});
