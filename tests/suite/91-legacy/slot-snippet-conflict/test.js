import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.early.snippet-conflict'],
	description: 'A component may not contain both slot elements and render tags',
	kind: 'compile-error',
	error: { code: 'slot_snippet_conflict' }
});
