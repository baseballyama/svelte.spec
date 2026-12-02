import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.replay.most-recent', 'event.replay.dispatch'],
	description: 'An img with an onload attribute that received two load events before hydration has its handler called once after hydration. Hydrate only: the replay concerns server-rendered HTML.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['hydrate'],
	async test({ assert, logs }) {
		await Promise.resolve();
		await Promise.resolve();
		await new Promise((r) => setTimeout(r));
		assert.deepEqual(logs, [['loaded', 'load']]);
	}
});
