import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.custom-renderer-disabled"],
	description: "customRenderer in svelte:options requires the experimental.customRenderer option",
	kind: 'compile-error',
	compileOptions: {},
	error: { code: 'svelte_options_customrenderer_disabled' }
});
