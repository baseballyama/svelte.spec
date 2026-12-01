import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.slot-and-render-tag'],
	description: 'Near miss: slot elements and render tags in a component that is not a custom element component are rejected with slot_snippet_conflict',
	kind: 'compile-error',
	error: { code: 'slot_snippet_conflict' }
});
