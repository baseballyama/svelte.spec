import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.server'],
	description: 'beforeUpdate and afterUpdate callbacks are not called during server rendering',
	kind: 'ssr',
	html: '<p>x</p>',
	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
