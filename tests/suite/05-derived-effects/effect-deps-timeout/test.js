import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.deps.sync"],
	description: "Values read in a callback that the effect schedules are not dependencies",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ assert, target, logs, flushSync }) {
		await new Promise((r) => setTimeout(r, 0));
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['run', 0]]);
	}
});
