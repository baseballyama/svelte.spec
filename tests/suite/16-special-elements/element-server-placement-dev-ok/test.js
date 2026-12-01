import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.server.placement-dev'],
	description: 'Dev-mode server rendering reports nothing for a valid nesting of svelte:element tags',
	kind: 'ssr',
	compileOptions: { dev: true },
	html: '<div><p>x</p></div>',
	testServer: ({ head, assert }) => {
		assert.doesNotMatch(head, /node_invalid_placement_ssr/);
	}
});
