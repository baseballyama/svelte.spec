import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.export.invalid"],
	description: "A snippet that is not at the top level of the root fragment cannot be exported",
	kind: "compile-error",
	error: {"code":"snippet_invalid_export"}
});
