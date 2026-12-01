import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.accessors.deprecated'],
	description: 'The accessors attribute of svelte:options in runes mode is warned about with options_deprecated_accessors',
	kind: 'compile-warning',
	warnings: ['options_deprecated_accessors']
});
