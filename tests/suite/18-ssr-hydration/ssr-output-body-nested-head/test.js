import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.output.body', 'ssr.output.order'],
	description: 'The svelte:head content of child components rendered inside if and each blocks goes to the head, in rendering order after that of the root, and never to the body',
	kind: 'ssr',
	html: '<ul><li>1</li><li>2</li></ul>',
	head: '<link rel="x" href="/root"><meta name="item" content="1"><meta name="item" content="2">',
	testServer({ html, assert }) {
		assert.ok(!html.includes('<meta'));
		assert.ok(!html.includes('<link'));
	}
});
