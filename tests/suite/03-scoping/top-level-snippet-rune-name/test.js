import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.top-level-snippet","store.sub.rune-name-undeclared"],
	description: "$state in the template is a rune reference although a top-level snippet has the name state",
	kind: "compile-error",
	error: {"code":"rune_missing_parentheses"}
});
