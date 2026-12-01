import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.export.invalid"],
	description: "An exported snippet that renders a snippet referencing an instance binding is rejected",
	kind: "compile-error",
	error: {"code":"snippet_invalid_export"}
});
