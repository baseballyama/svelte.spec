import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.server.placement-dev'],
	description: 'Dev-mode server rendering checks the nesting of the rendered tags of svelte:element elements, as parent and as child',
	kind: 'ssr',
	compileOptions: { dev: true },
	testServer: ({ head, assert, level }) => {
		// The head script carries a diagnostic code; it is not checked below the diagnostic level.
		if (level === 'language') return;
		assert.match(head, /<script[^>]*>[\s\S]*?node_invalid_placement_ssr[\s\S]*?<\/script>/);
	}
});
