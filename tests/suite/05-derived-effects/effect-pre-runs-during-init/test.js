import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.pre.init"],
	description: "A top-level $effect.pre runs synchronously when it is declared during component initialization",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, logs }) {
		assert.deepEqual(logs, ['before', ['pre', 0], 'after']);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['before', 'after']);
	}
});
