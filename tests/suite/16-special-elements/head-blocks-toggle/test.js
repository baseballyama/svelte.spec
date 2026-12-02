import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.client.reactive', 'svelte-head.client.order', 'svelte-head.title.client'],
	description: 'An if block and an html tag in svelte:head switch content in place; a title element in a branch sets document.title when the branch appears',
	kind: 'runtime',
	head: '<meta name="spec-else"><meta name="spec-html" content="b"><style>body { color: green; }</style>',
	test({ target, document, flushSync, assert }) {
		const names = () =>
			[...document.head.querySelectorAll('meta[name^="spec-"], style')].map((m) =>
				m.localName === 'style' ? 'style' : m.name + (m.content ? '=' + m.content : '')
			);
		assert.equal(document.title, '');
		assert.deepEqual(names(), ['spec-else', 'spec-html=b', 'style']);
		target.querySelector('button').click();
		flushSync();
		assert.equal(document.title, 'woo');
		assert.deepEqual(names(), ['spec-html=a', 'style']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(names(), ['spec-else', 'spec-html=b', 'style']);
	}
});
