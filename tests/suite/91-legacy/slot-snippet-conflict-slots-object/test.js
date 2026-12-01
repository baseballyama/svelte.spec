import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.early.snippet-conflict'],
	description: 'A component may not reference $$slots and contain render tags',
	kind: 'compile-error',
	error: { code: 'slot_snippet_conflict' }
});
