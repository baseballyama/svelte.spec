import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.snippet-parameters.arrow"],
	description: "Default values of snippet parameters that assign or update a target in parentheses are accepted (expected failure: the reference throws an error without a code)",
	kind: "compile",
	warnings: []
});
