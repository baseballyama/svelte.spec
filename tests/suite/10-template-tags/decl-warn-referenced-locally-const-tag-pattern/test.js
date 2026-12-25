import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.warn.referenced-locally'],
	description: 'A read in the pattern of a const tag (a default value, a computed key) does not cause state_referenced_locally, unlike a read in its initializer',
	kind: 'compile',
	warnings: []
});
