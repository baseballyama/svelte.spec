import { defineTest } from '#harness';

export default defineTest({
	spec: ["conformance.profile.custom-renderers.gated"],
	description: "Without experimental.customRenderer, customRenderer in <svelte:options> is rejected",
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: "svelte_options_customrenderer_disabled" }
});
