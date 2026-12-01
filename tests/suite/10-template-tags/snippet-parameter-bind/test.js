import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.parameter-assignment"],
	description: "Binding to a snippet parameter is rejected",
	kind: "compile-error",
	error: {"code":"snippet_parameter_assignment"}
});
