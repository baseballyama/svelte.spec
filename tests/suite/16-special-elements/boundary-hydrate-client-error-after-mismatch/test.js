import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.render', 'svelte-boundary.failed'],
	description: 'When an if block in the content of a boundary does not match the server output and the branch created on the client throws, the boundary removes all of its content, including server-rendered nodes after the block',
	kind: 'runtime',
	ssrHtml: '<p>content</p><p>after</p>',
	html: '<p>failed: oops</p><p>after</p>',
	async test({ target, tick, assert }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>failed: oops</p><p>after</p>');
	}
});
