import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.client.order', 'svelte-head.server.order'],
	description: 'Head content of several components is ordered by instantiation and stays in place on update',
	kind: 'runtime',
	head: '<meta name="spec-a"><meta name="spec-b">',
	test({ target, document, flushSync, assert }) {
		const names = () => [...document.head.querySelectorAll('meta')].map((m) => m.name);
		assert.deepEqual(names(), ['spec-a', 'spec-b']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(names(), ['spec-a', 'spec-a-extra', 'spec-b']);
	}
});
