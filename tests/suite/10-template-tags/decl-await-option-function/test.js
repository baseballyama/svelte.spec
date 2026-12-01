import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.await.option"],
	description: "Without experimental.async, an await inside a function in the initializer of a declaration tag is accepted",
	kind: "compile",
	compileOptions: {"runes":true},
	warnings: []
});
