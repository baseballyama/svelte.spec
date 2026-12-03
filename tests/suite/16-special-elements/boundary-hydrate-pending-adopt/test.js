import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.hydrate.pending'],
	description: 'Hydration adopts the server-rendered pending snippet (the same node stays in the document while the content is pending), then replaces it with the content',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { experimental: { async: true } },
	props: { resolve: {} },
	html: '<p class="loading">loading</p>',
	async test({ target, instance, props, flushSync, tick, assert }) {
		const [p] = target.querySelectorAll('p');
		assert.ok(instance.server_node, 'the server output contains the pending snippet');
		assert.equal(p, instance.server_node);
		assert.equal(target.querySelectorAll('p').length, 1);
		props.resolve.current('done');
		await tick();
		await tick();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>done</p>');
	}
});
