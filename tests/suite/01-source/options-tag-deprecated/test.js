import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.tag"],
	description: "The tag attribute of Svelte 4",
	kind: 'compile-error',
	error: { code: "svelte_options_deprecated_tag" }
});
