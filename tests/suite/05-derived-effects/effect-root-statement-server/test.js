import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.server","effect.root"],
	description: "An $effect.root expression statement calls its function on the client and not on the server",
	kind: 'runtime',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['root']);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
