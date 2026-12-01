import { defineTest } from '#harness';

export default defineTest({
	spec: ["conformance.profile.custom-elements.gated"],
	description: "Without the customElement compile option, <svelte:options customElement> is accepted with the warning options_missing_custom_element",
	kind: "compile-warning",
	compileOptions: {"runes":true},
	warnings: ["options_missing_custom_element"]
});
