import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.subscriber.start-untracked"],
	description: "Reads made by start do not become dependencies of the subscribing reaction",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const c = m.counter(0);
		const subscribe = m.createSubscriber(() => {
			c.get();
		});
		let runs = 0;
		const stop = m.watch([], () => {
			subscribe();
			runs++;
		});
		flushSync();
		c.set(1);
		flushSync();
		assert.equal(runs, 1);
		stop();
	}
});
