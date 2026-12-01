import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.replay.dispatch'],
	description: "A load event received before hydration by an img whose handler comes from a spread attribute is dispatched again after hydration. Hydrate only: the replay concerns server-rendered HTML.",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['hydrate'],
	async test({ target, assert, logs }) {
		await Promise.resolve();
		await Promise.resolve();
		assert.deepEqual(logs, [['spread onload', 'load']]);
	}
});
