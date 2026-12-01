import { defineTest } from '#harness';

export default defineTest({
	spec: ["class.value.invalid"],
	description: "A class: directive whose value mixes text and an expression is directive_invalid_value",
	kind: 'compile-error',
	error: { code: 'directive_invalid_value' }
});
