import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-element.expression-no-warning"],
	description: "this={expr} and this=\"{expr}\" do not warn",
	kind: 'compile',
	warnings: []
});
