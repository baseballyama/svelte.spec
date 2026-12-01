import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.tojson"],
	description: "A class instance with toJSON is replaced by the snapshot of toJSON()",
	kind: 'runtime',

	test({ module, assert }) {
		assert.deepEqual(module.run(), { point: { kind: 'point', x: 1 } });
	},

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), { point: { kind: 'point', x: 1 } });
	}
});
