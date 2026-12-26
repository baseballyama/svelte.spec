import { defineTest } from '#harness';

export default defineTest({
	spec: ["props.rest.reassign","props.warn.referenced-locally"],
	description: "Assigning the rest binding by a destructuring assignment pattern at the top level is allowed and causes state_referenced_locally",
	kind: "compile-warning",
	warnings: ["state_referenced_locally"]
});
