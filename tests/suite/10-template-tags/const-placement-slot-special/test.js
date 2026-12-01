import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.placement"],
	description: "In legacy mode a const tag is accepted directly inside svelte:fragment with a slot attribute and inside svelte:element with a slot attribute",
	kind: "compile",
	compileOptions: {"runes":false},
	warnings: []
});
