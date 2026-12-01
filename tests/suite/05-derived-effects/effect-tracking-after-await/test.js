import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.tracking"],
	description: "$effect.tracking() is false in the part of an async effect that runs after an await",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ assert, logs }) {
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(logs, [['before', true], ['after', false]]);
	}
});
