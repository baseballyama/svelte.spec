import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.shadowing", "snippet.props.shadowing-dynamic"],
	description: "snippet_shadowing_prop does not apply to svelte:component; the snippet prop replaces the attribute of the same name",
	kind: "compile",
	compileOptions: {"runes":true},
	warnings: ["svelte_component_deprecated"]
});
