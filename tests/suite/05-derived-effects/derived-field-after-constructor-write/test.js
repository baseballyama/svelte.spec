import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.class-field', 'derived.lazy'],
	description: 'A derived field whose dependency is a state field assigned in the constructor, after the field initializers ran, has the value computed from the assigned value when first read (svelte sample class-state-derived-2)',
	kind: 'runtime',
	html: '2'
});
