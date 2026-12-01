import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.replay.disconnected'],
	description: "A recorded load event is not dispatched again when the element is no longer connected at the time of the replay (the img is removed synchronously right after hydration). Hydrate only: the replay concerns server-rendered HTML.",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['hydrate'],
	async test({ target, assert, logs }) {
		target.querySelector('img')?.remove();
		await Promise.resolve();
		await Promise.resolve();
		assert.deepEqual(logs, []);
	}
});
