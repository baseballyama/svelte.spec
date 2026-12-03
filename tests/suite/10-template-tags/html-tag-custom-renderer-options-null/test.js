import { defineTest } from '#harness';

export default defineTest({
	spec: ['html-tag.custom-renderer'],
	description: 'An HTML tag is accepted in a component that opts out of the custom renderer module of the compile options with customRenderer={null}',
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: 'my-renderer' } }
});
