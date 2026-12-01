import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.ssr-dev"],
	description: "Production server rendering does not report invalid nesting",
	kind: "ssr",
	testServer: ({ head, assert }) => {
		assert.doesNotMatch(head, /node_invalid_placement_ssr/);
	}
});
