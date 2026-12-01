import { defineTest } from '#harness';

export default defineTest({
	spec: ["props.warn.referenced-locally-inspect"],
	description: "A read of a prop in the callback expression of the .with form is not exempt from state_referenced_locally",
	kind: 'compile-warning',
	warnings: ["state_referenced_locally"]
});
