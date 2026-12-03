import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.placement.ssr-dev'],
	description: 'Dev-mode server rendering reports an element that is invalid against an ancestor further up than its parent (a form inside a form, across a component)',
	kind: 'ssr',
	level: 'diagnostic',
	compileOptions: { dev: true },
	testServer: ({ head, assert }) => {
		assert.match(head, /<script[\s\S]*?node_invalid_placement_ssr[\s\S]*?<\/script>/);
	}
});
