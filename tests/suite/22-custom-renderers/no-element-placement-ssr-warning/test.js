import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.static.no-placement'],
	description: 'In a component that uses a custom renderer, an element that would be invalidly placed through a block does not produce node_invalid_placement_ssr',
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: []
});
