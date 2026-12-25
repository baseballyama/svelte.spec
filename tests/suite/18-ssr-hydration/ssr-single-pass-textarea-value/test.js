import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.single-pass'],
	description: 'Server rendering evaluates the value attribute of a textarea, which gives its content, after the other attributes of the element',
	kind: 'ssr',
	html: '<i>before</i><textarea title="a" lang="b">v</textarea><i>after</i>',
	testServer({ logs, assert }) {
		assert.deepEqual(logs, ['before', 'a', 'b', 'v', 'after']);
	}
});
