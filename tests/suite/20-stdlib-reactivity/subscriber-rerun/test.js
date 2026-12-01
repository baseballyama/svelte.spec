import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.subscriber.rerun"],
	description: "A reaction that re-runs and subscribes again keeps the subscription without stopping or restarting it",
	kind: "runtime",

	async test({ module: m, assert, flushSync }) {
		const log = [];
		const subscribe = m.createSubscriber(() => {
			log.push('start');
			return () => log.push('stop');
		});
		const c = m.counter(0);
		const s = m.watch([], () => {
			subscribe();
			return c.get();
		});
		flushSync();
		c.set(1);
		flushSync();
		c.set(2);
		flushSync();
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(log, ['start']);
		s();
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(log, ['start', 'stop']);
	}
});
