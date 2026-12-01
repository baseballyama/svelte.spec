import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.duplicate"],
	description: "Near miss: a var declaration and a function declaration with the same name in one function body are not a duplicate",
	kind: 'compile',
});
