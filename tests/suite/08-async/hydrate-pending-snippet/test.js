import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.hydrate.pending'],
	description: 'Hydrating a boundary whose pending snippet was server-rendered shows the pending snippet, then replaces it with the content once it resolves',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		assert.htmlEqual(target.innerHTML, '<h1>before</h1><p>loading</p><p>outside</p>');
		await tick();
		assert.htmlEqual(target.innerHTML, '<h1>before</h1><p>content</p><p>outside</p>');
	}
});
