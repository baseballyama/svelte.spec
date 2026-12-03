import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.referenced-locally-props-fallback"],
	description: "A reference in the fallback of a $props() destructuring does not warn",
	kind: 'compile',
	warnings: []
});
