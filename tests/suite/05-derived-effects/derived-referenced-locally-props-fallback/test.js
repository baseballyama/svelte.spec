import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.referenced-locally'],
	description: 'A read of a derived in a fallback of a $props() declaration does not warn; the same read in the destructuring of another value warns',
	kind: 'compile-warning',
	warnings: ['state_referenced_locally']
});
