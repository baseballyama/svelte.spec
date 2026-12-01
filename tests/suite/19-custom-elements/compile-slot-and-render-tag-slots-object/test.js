import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.slot-and-render-tag'],
	description: 'A custom element component that uses $$slots together with render tags is still rejected with slot_snippet_conflict',
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: 'slot_snippet_conflict' }
});
