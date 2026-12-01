import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.warning-prod"],
	description: "No state_snapshot_uncloneable warning in production mode",
	kind: 'runtime',
	runtimeWarnings: { client: [], server: [] },

	test({ module, assert }) {
		assert.equal(module.run(), 'function');
	},

	testServer({ module, assert }) {
		assert.equal(module.run(), 'function');
	}
});
