import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.subscriber.stop"],
	description: "The stop function runs once after the last subscribing reaction is destroyed, asynchronously; a new subscription starts again",
	kind: "runtime",

	async test({ module: m, assert, flushSync }) {
		const log = [];
		const subscribe = m.createSubscriber(() => {
			log.push('start');
			return () => log.push('stop');
		});
		const s1 = m.watch([], () => subscribe());
		const s2 = m.watch([], () => subscribe());
		flushSync();
		assert.deepEqual(log, ['start']);
		s1();
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(log, ['start']);
		s2();
		assert.deepEqual(log, ['start']);
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(log, ['start', 'stop']);
		const s3 = m.watch([], () => subscribe());
		flushSync();
		assert.deepEqual(log, ['start', 'stop', 'start']);
		s3();
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(log, ['start', 'stop', 'start', 'stop']);
	}
});
