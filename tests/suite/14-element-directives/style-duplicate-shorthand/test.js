import { defineTest } from '#harness';

export default defineTest({
	spec: ["style.duplicate"],
	description: "Two style: directives with the same property name are attribute_duplicate, also when one is a shorthand directive",
	kind: 'compile-error',
	error: { code: 'attribute_duplicate' }
});
