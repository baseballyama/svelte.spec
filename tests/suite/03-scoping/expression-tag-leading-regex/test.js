import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.expr.tag-start"],
	description: "An expression tag whose expression starts with a regular expression literal is read as a block closing tag",
	kind: 'compile-error',
	error: {code: "block_unexpected_close"}
});
