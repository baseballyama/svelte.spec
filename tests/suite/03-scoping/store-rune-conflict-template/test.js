import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.rune-conflict', 'store.sub.rune-name-declared'],
	description: 'The warning is also emitted for a call in the template, which calls the store value',
	kind: 'compile-warning',
	warnings: ['store_rune_conflict']
});
