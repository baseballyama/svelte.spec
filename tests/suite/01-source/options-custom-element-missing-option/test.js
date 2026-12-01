import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.missing-custom-element"],
	description: "customElement in <svelte:options> without the customElement compile option",
	kind: 'compile-warning',
	warnings: ["options_missing_custom_element"]
});
