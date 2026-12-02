import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.server.order', 'svelte-head.client.order', 'svelte-head.hydrate'],
	description: 'Html tags and components inside svelte:head are placed in order, before the head content of components rendered after it; hydration claims them without duplicating them',
	kind: 'runtime',
	html: '<button>update</button>',
	head: '<meta name="spec-main-html"><meta name="spec-main"><meta name="spec-head-nested-html"><meta name="spec-head-nested"><meta name="spec-nested-html"><meta name="spec-nested" content="foo">',
	test({ target, document, flushSync, assert }) {
		const names = () => [...document.head.querySelectorAll('meta[name^="spec-"]')].map((m) => m.name);
		const expected = ['spec-main-html', 'spec-main', 'spec-head-nested-html', 'spec-head-nested', 'spec-nested-html', 'spec-nested'];
		assert.deepEqual(names(), expected);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(names(), expected);
		assert.equal(document.head.querySelector('meta[name="spec-nested"]').content, 'bar');
	}
});
