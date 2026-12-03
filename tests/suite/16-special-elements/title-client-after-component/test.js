import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.title.client-several', 'svelte-head.title.server'],
	description:
		'A title element that follows, in svelte:head, a component whose own svelte:head has a title: the later one wins on the server and, after mounting or hydration, on the client (as sveltejs/svelte server-side-rendering/head-title-after-component)',
	kind: 'runtime',
	html: '<p>body</p>',
	head: '<title>B</title>',
	test({ document, assert }) {
		assert.equal(document.title, 'B');
	}
});
