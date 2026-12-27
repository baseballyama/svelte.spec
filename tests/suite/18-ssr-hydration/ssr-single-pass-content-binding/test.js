import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.single-pass'],
	description: 'Server rendering evaluates a binding that gives the content of its element after the attributes and spread attributes of the element',
	kind: 'ssr',
	html: '<textarea title="a" lang="b">v</textarea> <div contenteditable="true" title="c">h</div>',
	testServer({ logs, assert }) {
		assert.deepEqual(logs, ['a', 's', 'b', 'v', 'c', 'h']);
	}
});
