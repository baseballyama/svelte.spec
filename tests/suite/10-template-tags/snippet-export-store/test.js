import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.export.invalid"],
	description: "A snippet that reads a store subscription cannot be exported, even if the store is declared in the module script",
	kind: "compile-error",
	error: {"code":"snippet_invalid_export"}
});
