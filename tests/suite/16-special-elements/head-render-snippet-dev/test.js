import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.hydrate', 'svelte-head.client.insert', 'svelte-head.server'],
	description: 'In development mode, a render tag directly in svelte:head renders the snippet into the head, and hydration claims the server-rendered nodes',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<p>x</p>',
	head: '<meta name="spec-snippet">',
	test({ document, assert }) {
		assert.equal(document.head.querySelectorAll('meta[name="spec-snippet"]').length, 1);
	}
});
