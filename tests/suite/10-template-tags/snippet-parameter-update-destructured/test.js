import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.parameter-assignment"],
	description: "Updating a name bound by a destructured parameter is rejected",
	kind: "compile-error",
	error: {"code":"snippet_parameter_assignment"}
});
