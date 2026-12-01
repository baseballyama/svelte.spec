import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.referenced-locally-closure"],
	description: "Reads inside functions, in the template, and in the argument of $derived do not warn",
	kind: 'compile',
	warnings: []
});
