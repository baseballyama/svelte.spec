import { defineTest } from '#harness';

export default defineTest({
	spec: ["style.duplicate"],
	description: "Two style: directives with the same property name are attribute_duplicate, whatever their modifiers",
	kind: 'compile-error',
	error: { code: 'attribute_duplicate' }
});
