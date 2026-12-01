import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.subscriber.stop"],
	description: "A reaction that re-runs without calling subscribe releases its subscription",
	kind: "runtime",

	async test({ module: m, assert, flushSync }) {
		const log = [];
		const subscribe = m.createSubscriber(() => {
			log.push('start');
			return () => log.push('stop');
		});
		const on = m.counter(true);
		const s = m.watch([], () => {
			if (on.get()) subscribe();
		});
		flushSync();
		on.set(false);
		flushSync();
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(log, ['start', 'stop']);
		s();
	}
});
