import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.referenced-locally","state.warn.referenced-locally-closure"],
	description: "A reference in the argument of $derived does not warn, one in the argument of another $state does (port of validator/static-state-reference)",
	kind: 'compile-warning',
	warnings: ["state_referenced_locally"]
});
