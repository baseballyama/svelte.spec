import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.parameter-assignment"],
	description: "Assigning to a property of a parameter is allowed",
	kind: "compile",
	warnings: []
});
