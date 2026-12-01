import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.subscriber.start","lib.reactivity.subscriber.shared"],
	description: "The first subscribe in a reaction calls start once, synchronously, with one function argument; later subscribers share it",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const calls = [];
		const subscribe = m.createSubscriber((...args) => {
			calls.push(args);
		});
		const log = [];
		const stop = m.watch(log, () => {
			subscribe();
			const n = calls.length;
			subscribe();
			return n;
		});
		flushSync();
		assert.deepEqual(log, [1]);
		assert.equal(calls.length, 1);
		assert.equal(calls[0].length, 1);
		assert.equal(typeof calls[0][0], 'function');
		const stop2 = m.watch(log, () => {
			subscribe();
			return 'second';
		});
		flushSync();
		assert.equal(calls.length, 1);
		stop();
		stop2();
	}
});
