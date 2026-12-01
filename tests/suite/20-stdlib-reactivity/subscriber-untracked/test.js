import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.subscriber.untracked"],
	description: "Calling subscribe outside a reaction or inside untrack does not call start and records no dependency",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		let starts = 0;
		let update;
		const subscribe = m.createSubscriber((u) => {
			starts++;
			update = u;
		});
		assert.equal(subscribe(), undefined);
		assert.equal(starts, 0);
		const log = [];
		const stop = m.watch(log, () => {
			m.untrack(() => subscribe());
			return 'run';
		});
		flushSync();
		assert.equal(starts, 0);
		assert.equal(update, undefined);
		assert.deepEqual(log, ['run']);
		stop();
	}
});
