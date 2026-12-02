import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.render', 'svelte-boundary.failed'],
	description: 'An exception thrown while the content of a boundary is hydrated (or mounted) is handled by the boundary; the nodes after the boundary are kept',
	kind: 'runtime',
	ssrHtml: '<p>before</p><span>server</span><p>content</p><p>after</p>',
	html: '<p>failed: oops</p><p>after</p>',
	async test({ target, tick, assert }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>failed: oops</p><p>after</p>');
	}
});
