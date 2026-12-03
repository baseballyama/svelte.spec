import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.duplicate"],
	description: "A top-level snippet with the name of an instance script binding is rejected (ported from validator/snippet-already-declared)",
	kind: 'compile-error',
	error: { code: 'declaration_duplicate' }
});
