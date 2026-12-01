import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.custom-renderer-disabled"],
	description: "customRenderer={null} in svelte:options also requires the experimental.customRenderer option",
	kind: 'compile-error',
	compileOptions: {},
	error: { code: 'svelte_options_customrenderer_disabled' }
});
