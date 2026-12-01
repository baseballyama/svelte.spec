import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.export.invalid"],
	description: "An exported snippet that references a declaration tag of the root fragment is rejected",
	kind: "compile-error",
	error: {"code":"snippet_invalid_export"}
});
