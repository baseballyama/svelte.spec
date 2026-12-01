import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.static.no-placement', 'renderer.restrict.dom-components'],
	description: 'Near miss: in a DOM component compiled with the feature enabled, an element invalidly placed through a block produces node_invalid_placement_ssr',
	kind: 'compile-warning',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: ['node_invalid_placement_ssr']
});
