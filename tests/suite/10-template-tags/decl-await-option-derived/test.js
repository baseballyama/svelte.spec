import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.await.option"],
	description: "Without experimental.async, an await in the $derived argument of a declaration tag is rejected",
	kind: "compile-error",
	compileOptions: {"runes":true},
	error: {"code":"experimental_async"}
});
