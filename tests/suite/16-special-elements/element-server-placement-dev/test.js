import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.server.placement-dev'],
	description: 'Dev-mode server rendering checks the nesting of the rendered tags of svelte:element elements, as parent and as child',
	kind: 'ssr',
	compileOptions: { dev: true },
	testServer: ({ head, assert }) => {
		assert.match(head, /<script[^>]*>[^<]*node_invalid_placement_ssr/);
	}
});
