import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.replay.dispatch', 'event.replay.server'],
	description: "A load event received by a server-rendered img with an onload attribute before hydration is dispatched again after hydration. The browser is emulated generically (inline handler attributes and scripts are activated, then the event is fired), so the test does not depend on how the implementation records the event. Hydrate only: the replay concerns server-rendered HTML.",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['hydrate'],
	async test({ target, assert, logs }) {
		await Promise.resolve();
		await Promise.resolve();
		assert.deepEqual(logs, [['loaded', 'load']]);
	}
});
