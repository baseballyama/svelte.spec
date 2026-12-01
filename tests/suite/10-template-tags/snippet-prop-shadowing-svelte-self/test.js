import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.shadowing", "snippet.props.shadowing-dynamic"],
	description: "snippet_shadowing_prop does not apply to svelte:self",
	kind: "compile",
	compileOptions: {"runes":false},
	warnings: []
});
