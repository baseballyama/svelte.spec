import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.single-pass'],
	description: 'In development mode, server rendering evaluates the this expression of svelte:element after the nodes that precede the element, as in production mode',
	kind: 'ssr',
	compileOptions: { dev: true },
	html: '<i>before</i><b>content</b>',
	testServer({ logs, assert }) {
		assert.deepEqual(logs, ['before', 'tag', 'content']);
	}
});
