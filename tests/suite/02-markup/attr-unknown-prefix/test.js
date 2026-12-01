import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.syntax.directive-precedence","attr.warning.illegal-colon"],
	description: "A colon name with an unknown prefix is an attribute",
	kind: "compile-warning",
	warnings: ["attribute_illegal_colon"]
});
