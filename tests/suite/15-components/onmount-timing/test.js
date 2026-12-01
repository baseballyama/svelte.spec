import { defineTest } from '#harness';

export default defineTest({
	spec: ['lifecycle.onmount.timing', 'lifecycle.onmount.order', 'lifecycle.onmount.server'],
	description: 'onMount callbacks run after the component DOM is in the document, children before parents; they do not run during server rendering',
	kind: 'runtime',
	html: '<p>a</p><p>b</p>',

	test({ assert, logs }) {
		assert.deepEqual(logs, ['a script', 'b script', ['a mount', true, true], ['b mount', true, true], 'parent mount']);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['a script', 'b script']);
	}
});
