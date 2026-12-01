import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.ssr-dev"],
	description: "Dev-mode server rendering reports invalid nesting across components with a script element in the head output",
	kind: "ssr",
	compileOptions: {"dev":true},
	testServer: ({ head, assert }) => {
		assert.match(head, /<script[^>]*>[^<]*node_invalid_placement_ssr/);
	}
});
