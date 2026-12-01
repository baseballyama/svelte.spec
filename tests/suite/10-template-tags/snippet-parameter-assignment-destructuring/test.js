import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.parameter-assignment"],
	description: "A destructuring assignment whose target is a snippet parameter is rejected",
	kind: "compile-error",
	error: {"code":"snippet_parameter_assignment"}
});
