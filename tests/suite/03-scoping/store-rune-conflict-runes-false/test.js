import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.rune-conflict', 'store.sub.runes-false'],
	description: 'Near miss: with runes: false, calling $state when a top-level state exists does not warn',
	kind: 'compile',
	compileOptions: { runes: false },
	warnings: []
});
