import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.immutable.deprecated'],
	description: 'The immutable attribute of svelte:options in runes mode is warned about with options_deprecated_immutable',
	kind: 'compile-warning',
	warnings: ['options_deprecated_immutable']
});
