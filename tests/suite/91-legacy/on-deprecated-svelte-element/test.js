import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.deprecated'],
	description: 'event_directive_deprecated is emitted for each on: directive on a regular element or svelte:element in runes mode',
	kind: 'compile-warning',
	warnings: ['event_directive_deprecated', 'event_directive_deprecated']
});
