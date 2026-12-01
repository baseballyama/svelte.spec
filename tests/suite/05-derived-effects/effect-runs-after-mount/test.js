import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.timing.mount","effect.server"],
	description: "A top-level $effect runs after the component has been mounted, and never during server rendering",
	kind: 'runtime',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['init', ['effect', '1', true]]);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['init']);
	}
});
