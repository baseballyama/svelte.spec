import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern.default-once', 'each.context-pattern'],
	description: 'The default value of a nested object pattern in an each block context is evaluated once for the item',
	kind: 'runtime',
	html: '<p>12</p>',

	test({ assert, logs }) {
		assert.deepEqual(logs, ['default']);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['default']);
	}
});
