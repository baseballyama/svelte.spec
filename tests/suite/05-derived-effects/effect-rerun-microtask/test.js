import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.timing.microtask"],
	description: "An effect is not re-run synchronously when a dependency is written; it re-runs without an explicit flush before the next macrotask",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ assert, target, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [['effect', 0], 'written']);
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(logs, [['effect', 0], 'written', ['effect', 1]]);
	}
});
