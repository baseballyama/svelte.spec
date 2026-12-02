import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.output.head-empty', 'ssr.output.body'],
	description: 'A component with svelte:head content and injected CSS that is not rendered (inside a false if block and an empty each block) contributes nothing: the head has no element and no text, and the body only the rendered content',
	kind: 'ssr',
	html: '<span>root</span>',
	testServer({ head, assert }) {
		assert.equal(head.replace(/<!--.*?-->/gs, '').trim(), '');
	}
});
