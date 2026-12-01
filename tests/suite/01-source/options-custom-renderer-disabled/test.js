import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.custom-renderer-disabled"],
	description: "customRenderer requires the experimental.customRenderer compile option",
	kind: 'compile-error',
	error: { code: "svelte_options_customrenderer_disabled" }
});
