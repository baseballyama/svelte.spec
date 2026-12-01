import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.warning"],
	description: "One state_snapshot_uncloneable warning per snapshot in development mode, on the client and on the server",
	kind: 'runtime',
	compileOptions: { dev: true },
	runtimeWarnings: { client: ['state_snapshot_uncloneable', 'state_snapshot_uncloneable'], server: ['state_snapshot_uncloneable', 'state_snapshot_uncloneable'] },

	test({ module, assert }) {
		assert.deepEqual(module.run(), [1, true]);
	},

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), [1, true]);
	}
});
