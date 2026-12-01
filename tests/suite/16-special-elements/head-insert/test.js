import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.client.insert', 'svelte-head.server', 'svelte-head.hydrate'],
	description: 'svelte:head content goes into document.head (head of the server result), not into the target',
	kind: 'runtime',
	html: '<p>body</p>',
	head: '<meta name="spec-test" content="a">',
	test({ document, assert }) {
		const metas = document.head.querySelectorAll('meta[name="spec-test"]');
		assert.equal(metas.length, 1);
		assert.equal(document.head.lastElementChild, metas[0]);
	}
});
