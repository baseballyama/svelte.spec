import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.sequence-expression"],
	description: "The this attribute of svelte:element is not checked for an unparenthesized sequence expression",
	kind: "compile",
	warnings: []
});
