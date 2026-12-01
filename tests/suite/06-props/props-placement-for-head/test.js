import { defineTest } from '#harness';

export default defineTest({
	spec: ["props.early.placement"],
	description: "$props() in the head of a for statement is rejected (the for statement creates a scope)",
	kind: 'compile-error',
	error: { code: 'props_invalid_placement' }
});
