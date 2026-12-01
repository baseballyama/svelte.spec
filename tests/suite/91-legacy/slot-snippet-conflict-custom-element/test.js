import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.early.snippet-conflict'],
	description: 'In a custom element, a reference to $$slots together with a render tag is still a slot_snippet_conflict error',
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: 'slot_snippet_conflict' }
});
